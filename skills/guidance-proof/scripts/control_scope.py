"""Find structural return paths in a verified image. No input documents.

A least fixed point distinguishes return from stack unwinding. The
calculation forgets operand values, branch correlations, object states and
indirect-call address equality. A positive result is not an execution.
This is a diagnostic only. It never feeds back into the proof generator.
"""
from collections import defaultdict, deque
from pathlib import Path
import argparse
import gzip
import hashlib
import json


def checked(report):
    manifest = json.loads((report / "manifest.json").read_text())
    for name in ("G.json", "ir.jsonl.gz"):
        with (report / name).open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != manifest["outputs"][name]:
            raise ValueError(f"Changed report input {name}")
    goal = json.loads((report / "G.json").read_text())
    if goal["entry"]["symbol"] != manifest["summary"]["entry"]:
        raise ValueError("Inconsistent root symbol")
    return manifest, goal


class Exits:
    def __init__(self):
        self.dependents = defaultdict(list)
        self.pending = []
        self.ready = deque()
        self.derivations = {}
        self.blockers = {}
        self.indirect = {}
        self.entries = {}
        self.targets = {}

    def add(self, result, *inputs):
        """All inputs of a clause are required. Alternative clauses are disjunctive."""
        if not inputs:
            self.ready.append((result, inputs))
            return
        idx = len(self.pending)
        self.pending.append([result, inputs, len(inputs)])
        for term in inputs:
            self.dependents[term].append(idx)

    def edge(self, pc, successor, *requirements):
        # At a given PC, 2*pc is normal return, 2*pc+1 is exceptional escape.
        for status in (0, 1):
            self.add(2*pc + status, *requirements, 2*successor + status)

    def call(self, pc, callee, after, landing):
        self.edge(pc, after, 2*callee)
        if landing:
            self.edge(pc, landing-1, 2*callee+1)
        else:
            self.add(2*pc+1, 2*callee+1)

    def read(self, stream, count, required):
        slots = defaultdict(set)
        symbols = {}
        expected = 0
        for line in stream:
            row = json.loads(line)
            if "table" in row:
                slots[row["signature"]].add(row["target"])
            if "function" in row:
                owner = row["symbol"]
                self.entries[row["entry"]] = owner
                symbols[row["function"]] = row["entry"]
            if "pc" not in row:
                continue
            pc = row["pc"]
            if pc != expected:
                raise ValueError(f"Missing or repeated instruction {expected}")
            expected += 1
            ins = row["reduction"]
            op = ins["op"]
            fields = ins["fields"]
            x, y, z = fields[3:6]
            if op == "indirect":
                self.indirect[pc] = (x, y, z, row["location"], owner)
            elif op in ("invalid", "unreachable", "trap", "suspend"):
                self.blockers[pc] = dict(op=op, pc=pc, source=row["location"],
                                         why=ins["reason"] or op, owner=owner)
            elif op == "ret":
                self.add(2*pc)
            elif op == "resume":
                self.add(2*pc+1)
            elif op in ("call", "invoke"):
                self.call(pc, x, y, z)
                self.targets[pc] = x
            elif op in ("qt", "library"):
                flags = fields[9]
                if not flags & 2:
                    self.edge(pc, y)
                if not flags & 1:
                    if z:
                        self.edge(pc, z-1)
                    else:
                        self.add(2*pc+1)
            elif op in ("br", "switch"):
                successors = row["next"]
                if pc in required:
                    if op != "br" or len(successors) != 2:
                        raise ValueError("Decision and control operands disagree")
                    successors = [successors[0 if required[pc] else 1]]
                for target in successors:
                    self.edge(pc, target)
            elif op in ("assume", "copy", "fill", "move"):
                self.edge(pc, x)
            else:
                if row["next"] or pc+1 >= count:
                    raise ValueError(f"Unclassified transfer at {pc}: {op}")
                self.edge(pc, pc+1)
        if count != expected:
            raise ValueError("Incomplete instruction stream")
        for pc, (signature, after, landing, loc, owner) in self.indirect.items():
            candidates = sorted(symbols[fn] for fn in slots[signature])
            if not candidates:
                self.blockers[pc] = dict(pc=pc, op="indirect", source=loc, owner=owner,
                                         why="No registered target with matching signature")
            for callee in candidates:
                self.call(pc, callee, after, landing)

    def solve(self):
        while self.ready:
            term, dependencies = self.ready.popleft()
            if term in self.derivations:
                continue
            self.derivations[term] = dependencies
            for i in self.dependents.pop(term, []):
                row = self.pending[i]
                row[2] -= 1
                if not row[2]:
                    self.ready.append((row[0], row[1]))
        self.unresolved = defaultdict(list)
        for term, inputs, _ in self.pending:
            if term not in self.derivations:
                self.unresolved[term].append(inputs)

    def scope(self, pc, entry):
        seen = set()
        todo = [entry*2]
        while todo:
            term = todo.pop()
            if term in seen:
                continue
            seen.add(term)
            if term in self.derivations:
                todo.extend(self.derivations[term])
            else:
                for inputs in self.unresolved.get(term, ()):
                    todo.extend(i for i in inputs if i not in self.derivations)
        sites = {k//2 for k in seen}
        return dict(pc=pc, body=entry, symbol=self.entries[entry],
                    possible=2*entry in self.derivations, states=len(seen),
                    indirect=sorted(sites & self.indirect.keys()),
                    targets=[self.blockers[x] for x in sorted(sites & self.blockers.keys())],
                    steps=[dict(id=k, pc=k//2, unwind=bool(k%2), requires=self.derivations[k])
                           for k in sorted(seen) if k in self.derivations])


def possible_acceptance(goal):
    # Follow the same short-circuit structure used by the generated
    # decision expression. A nonconstant last operand is still unknown.
    leaves = [r for r in goal["substitutions"]
              if r["site"]["op"] == "ret" or int(r.get("constant", {}).get("int", 0))]
    if len(leaves) != 1:
        raise ValueError("No unique route past all constant refusals")
    leaf, = leaves
    return dict(leaf["path"]), leaf["site"]["pc"], "constant" not in leaf


def analyze(report, accepting=False):
    manifest, goal = checked(report)
    required, last, unknown = possible_acceptance(goal) if accepting else ({}, None, None)
    index = Exits()
    with gzip.open(report / "ir.jsonl.gz") as stream:
        index.read(stream, manifest["summary"]["instructions"], required)
    index.solve()
    phases = {"driver": index.scope(None, goal["entry"]["entry"])}
    for name, pc in goal["handoff"].items():
        if type(pc) is int:
            phases[name] = index.scope(pc, index.targets[pc])
    if accepting:
        for key in ("driver", "comparison"):
            phase = phases[key]
            visited = {step["pc"] for step in phase["steps"]}
            if phase["possible"] and not set(required).union({last}).issubset(visited):
                raise ValueError("Control path does not reach the final comparator operand")
    return dict(required=required, last=last, final_value_unknown=unknown,
                frontier=manifest["outputs"]["G.json"],
                interpreter=manifest["summary"]["control_return"], phases=phases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--accepting", action="store_true",
                        help="require the unique route around constant rejections")
    args = parser.parse_args()
    if args.report.resolve() in args.output.resolve().parents:
        parser.error("Keep the diagnostic separate from the sealed report")
    data = analyze(args.report, args.accepting)
    with args.output.open("x") as stream:
        json.dump(data, stream, indent=1)
        stream.write("\n")
    for name, result in data["phases"].items():
        print(name, "structural path" if result["possible"] else "no structural path",
              result["states"], "control states,", len(result["targets"]), "unresolved leaves")


if __name__ == "__main__":
    main()
