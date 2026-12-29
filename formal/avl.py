"""Lower the structural operations of RankTree's implicit-rank AVL.

Projection: a unique_ptr is a subtree, move consumes it, pull refreshes
the derived height, size, eligibility and memo. A node retains an arbitrary
identity and eligibility bit. Only the transfer patterns below are supported.
"""
if __package__:
    from .rank import checked, form, rank_methods
else:
    from rank import checked, form, rank_methods


def move(x):
    return ("move", x)


def ret(x):
    return ("ReturnStmt", x)


def local(name, value):
    return ("DeclStmt", ("let", name, value))


def pull(x):
    return ("pull", ("*", x))


def cycle(x):
    return ("balance", move(x))


def attach(l, t, r):
    return ("bridge", move(l), move(t), move(r))


def extract_avl():
    method = rank_methods()

    def body(name):
        return list(map(form, method(name)))

    for op, field in (("height", "height"), ("count", "size")):
        checked(body(op) == [ret(("ConditionalOperator", "t", "t." + field, 0))], op)
    checked(body("sum") == [ret(("ConditionalOperator", "t", "t.total",
                                ("CXXUnresolvedConstructExpr", ("InitListExpr",))))], "subtree sum")
    # RankProgram also checks pull, including memo invalidation.
    bal = body("balance")
    join = body("bridge")
    lateral = []
    for i, (outer, inner) in enumerate((("left", "right"), ("right", "left"))):
        rot = "rotate" + inner.title()
        inv = "rotate" + outer.title()
        checked(body(rot) == [
            local("p", move("t." + outer)), ("=", "t." + outer, move("p." + inner)), pull("t"),
            ("=", "p." + inner, move("t")), pull("p"), ret("p")], rot)
        obj = "t." + outer
        cond = (">", ("height", obj), ("+", ("height", "t." + inner), 1))
        double = (">", ("height", obj + "." + inner), ("height", obj + "." + outer))
        checked(bal[i] == ("IfStmt", cond, ("CompoundStmt",
                ("IfStmt", double, ("=", obj, (inv, move(obj)))), ret((rot, move("t"))))),
                "rotation path " + outer)
        target = outer + "." + inner
        sub = attach(target, "pivot", "right") if i == 0 else attach("left", "pivot", target)
        checked(join[i] == ("IfStmt", (">", ("height", outer), ("+", ("height", inner), 1)),
                ("CompoundStmt", ("=", target, sub), ret(cycle(outer)))), "spine descent")
        lateral.append((rot, inv))
    checked(bal[2:] == [pull("t"), ret("t")], "unchanged node")
    checked(join[2:] == [("=", "pivot.left", move("left")), ("=", "pivot.right", move("right")),
                        pull("pivot"), ret("pivot")], "bridge base")
    checked(body("detachLast") == [
        ("IfStmt", ("!", "t.right"), ("CompoundStmt", local("pivot", move("t")),
                                       ("=", "t", move("pivot.left")), ret("pivot"))),
        local("pivot", ("detachLast", "t.right")), ("=", "t", cycle("t")), ret("pivot")],
        "detach rightmost node")
    checked(body("join") == [("IfStmt", ("!", "a"), ret("b")), ("IfStmt", ("!", "b"), ret("a")),
        local("pivot", ("detachLast", "a")), ret(attach("a", "pivot", "b"))], "join")
    pair = "InitListExpr"
    checked(body("split") == [
        ("IfStmt", ("<=", "k", 0), ret((pair, None, move("t")))),
        ("IfStmt", (">=", "k", ("count", "t")), ret((pair, move("t"), None))),
        ("DeclStmt", ("let", "left", move("t.left")), ("let", "right", move("t.right"))),
        local("n", ("count", "left")),
        ("IfStmt", ("<=", "k", "n"), ("CompoundStmt", local("halves", ("split", move("left"), "k")),
            ret((pair, move("halves.first"), attach("halves.second", "t", "right"))))),
        local("halves", ("split", move("right"), ("-", ("-", "k", "n"), 1))),
        ret((pair, attach("left", "t", "halves.first"), move("halves.second")))], "rank split")
    checked(body("acceptsRanks") == [ret(("spliceable", ("count", "this.tree"), "at", "removed",
                                        "inserted", ("max",)))], "checked replacement size")
    checked(body("spliceRanks") == [
        ("IfStmt", ("!", ("this.acceptsRanks", "at", "removed", ("count", "incoming"))), ret("False")),
        local("left", ("split", move("this.tree"), "at")),
        local("right", ("split", move("left.second"), "removed")),
        ("IfStmt", "previous", ("=", ("*", "previous"), ("sum", "right.first"))),
        ("IfStmt", "neighbours", ("=", ("*", "neighbours"), ("InitListExpr", ("sum", "left.first"),
            ("sum", "right.second"), ("query", "right.second", 0, 1)))),
        ("=", "this.tree", ("join", ("join", move("left.first"), move("incoming")), move("right.second"))),
        ret("True")], "rank replacement and old neighbourhood")
    guard, decl, final = method("buildRange")
    var, = decl["inner"]
    lam, = var["inner"]
    checked(form(guard) == ("IfStmt", ("<", "length", 0), ret(("InitListExpr",))) and
            var["name"] == "build" and lam["kind"] == "LambdaExpr" and
            form(final) == ret(("build", "build", "length")), "build generator")
    half = ("/", "n", 2)
    checked(list(map(form, lam["inner"][-1]["inner"])) == [
        ("IfStmt", ("!", "n"), ret((pair,))), local("left", ("self", "self", half)),
        local("node", ("make_unique", ("next",))), ("=", "node.left", move("left")),
        ("=", "node.right", ("self", "self", ("-", ("-", "n", half), 1))),
        pull("node"), ret("node")], "in-order generation")
    return f"""Require Import Kernel FenceLookup RankProgram.
Definition rotateRight t :=
  match t with
  | Node (Node a x p b) y q c => Node a x p (Node b y q c)
  | _ => Leaf
  end.
Definition rotateLeft t :=
  match t with
  | Node a x p (Node b y q c) => Node (Node a x p b) y q c
  | _ => Leaf
  end.
Definition leftHeight t := match t with Leaf => 0 | Node l _ _ _ => levels l end.
Definition rightHeight t := match t with Leaf => 0 | Node _ _ _ r => levels r end.
Definition heavy a b := Nat.ltb (S b) a.
Definition balance l i p r :=
  if heavy (levels l) (levels r) then
    {lateral[0][0]} (Node (if Nat.ltb (leftHeight l) (rightHeight l)
                         then {lateral[0][1]} l else l) i p r)
  else if heavy (levels r) (levels l) then
    {lateral[1][0]} (Node l i p (if Nat.ltb (rightHeight r) (leftHeight r)
                         then {lateral[1][1]} r else r))
  else Node l i p r.
(* None is an unreachable empty-child or depth error. The success theorem
   must produce Some for every balanced input and sufficient depth. *)
Fixpoint bridgeAt fuel l i p r : option (Tree*nat) :=
  match fuel with
  | 0 => None
  | S n =>
    if heavy (levels l) (levels r) then
      match l with
      | Leaf => None
      | Node a x b c =>
        match bridgeAt n c i p r with
        | Some (t,k) => Some (balance a x b t,S k)
        | None => None end end
    else if heavy (levels r) (levels l) then
      match r with
      | Leaf => None
      | Node a x b c =>
        match bridgeAt n l i p a with
        | Some (t,k) => Some (balance t x b c,S k)
        | None => None end end
    else Some (Node l i p r,1)
  end.
Definition bridge l i p r := bridgeAt (S (Nat.max (levels l) (levels r))) l i p r.
Fixpoint detach t : option (Tree*nat*bool*nat) :=
  match t with
  | Leaf => None
  | Node l i p r =>
    match r with
    | Leaf => Some (l,i,p,1)
    | _ => match detach r with
      | Some (h,x,b,k) => Some (balance l i p h,x,b,S k)
      | None => None end
    end
  end.
Definition joinTrees a b :=
  match a,b with
  | Leaf,_ => Some (b,1)
  | _,Leaf => Some (a,1)
  | _,_ => match detach a with
    | Some (l,i,p,k) =>
      match bridge l i p b with Some (r,j) => Some (r,S (k+j)) | None => None end
    | None => None end
  end.
Fixpoint partitionAt t k : option (Tree*Tree*nat) :=
  if Nat.eqb k 0 then Some (Leaf,t,1)
  else if Nat.leb (nodes t) k then Some (t,Leaf,1)
  else match t with
  | Leaf => None
  | Node l i b r =>
    if Nat.leb k (nodes l) then
      match partitionAt l k with
      | None => None
      | Some (x,y,q) =>
        match bridge y i b r with Some (z,c) => Some (x,z,S (q+c)) | None => None end end
    else match partitionAt r (k-nodes l-1) with
      | None => None
      | Some (x,y,q) =>
        match bridge l i b x with Some (z,c) => Some (z,y,S (q+c)) | None => None end end
  end.
Fixpoint generate (f:nat->bool) fuel base n : option Tree :=
  match n,fuel with
  | 0,_ => Some Leaf
  | _,0 => None
  | _,S rest =>
    let a:=Nat.div2 n in let b:=n-a-1 in
    match generate f rest base a,generate f rest (S (base+a)) b with
    | Some l,Some r => Some (Node l (base+a) (f (base+a)) r)
    | _,_ => None end
  end.
Definition spliceTrees t at_ removed incoming :=
  match partitionAt t at_ with
  | None => None
  | Some (pre,tail,a) =>
    match partitionAt tail removed with
    | None => None
    | Some (deleted,post,b) =>
      match joinTrees pre incoming with
      | None => None
      | Some (prefix,c) =>
        match joinTrees prefix post with
        | None => None
        | Some (output,d) => Some (output,deleted,a+b+(c+d))
        end
      end
    end
  end.
Definition nativeSplice limit t start count incoming :=
  match start,count with
  | Some a,Some n =>
    if spliceable (nodes t) a n (nodes incoming) limit
    then spliceTrees t a n incoming else None
  | _,_ => None
  end.
"""
