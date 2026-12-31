"""Bind the string reader to the native grammar vocabulary, not to a
document or a captured callback trace. Refuse unknown alternatives rather
than silently dropping a new spelling from the formal entry point."""
import json
import re

if __package__:
    from .frames import methods
    from .viewport import checked, editor_declaration, unique, walk
else:
    from frames import methods
    from viewport import checked, editor_declaration, unique, walk


def literals(nodes):
    return [json.loads(n["value"].removeprefix("u")) for part in nodes
            for n in walk(part) if n.get("kind") == "StringLiteral"]


def vocabulary(nodes):
    def term(s):
        checked(s.isascii() and '"' not in s and '\n' not in s, s)
        return '(rawASCII "' + s + '")'

    def emit(name, data, pairs=False):
        ls = ['(' + term(a) + ',' + term(b) + ')' for a,b in data] if pairs else list(map(term,data))
        kind = '(Text*Text)' if pairs else 'Text'
        return 'Definition ' + name + ' : list ' + kind + ' :=\n  ' + '::'.join(ls) + '::[].\n'

    def enums(method, prefix):
        return {n["referencedDecl"]["name"][len(prefix):] for part in nodes[method]
                for n in walk(part) if n.get("kind") == "DeclRefExpr"
                and n["referencedDecl"]["kind"] == "EnumConstantDecl"
                and n["referencedDecl"]["name"].startswith(prefix)}

    checked(enums("open","MD_SPAN_")==set("EM STRONG U DEL CODE A IMG".split()),"inline families")
    checked(enums("enter","MD_BLOCK_")==set("QUOTE UL OL LI P H HR CODE HTML TABLE TR TH TD".split()),
            "block families")
    checked(literals(nodes["separator"])==["^:?-+:?$"], "table column grammar")
    patterns=literals(nodes["damaged"])
    names=unique(s for s in patterns if "<(/?)(" in s).split("<(/?)(",1)[1].split(")",1)[0]
    names=names.replace("h[1-6]", "|".join(f"h{i}" for i in range(1,7))).split("|")
    blocks=unique(s for s in patterns if s.startswith("^(?:") and s.endswith(")$"))[4:-2].split("|")
    checked(all(re.fullmatch(r"[a-z][a-z0-9]*",s) for s in names+blocks),"unmodelled HTML name")
    checked(set(blocks)<=set(names),"block tags")
    raw=literals(nodes["shieldBlocks"])
    pairs=[]
    for opening,boundary in zip(raw[::2],raw[1::2]):
        close=unique(re.findall(r"^\(([^)]+)\)",boundary))
        close=re.sub(r"\\([?\]])",r"\1",close.replace(r"\s*",""))
        checked(re.fullmatch(r"[a-z?/<>\]\-]+",close) is not None,close)
        pairs.append((opening,close))
    checked(len(raw)==2*len(pairs)+1 and raw[-1]=="<!","raw blocks")
    mapped=[]
    for branch in nodes["inlineHtml"]:
        while branch.get("kind")=="IfStmt":
            cond,body,*tail=branch["inner"]
            tags=literals([cond])
            calls=[x.get("name") for x in walk(body) if x["kind"]=="MemberExpr"]
            if tags and tags[0] in names+["img","br"] and tags[0]!="style":
                name=tags[0]
                known={"setFontWeight":"strong","setFontItalic":"em","setFontStrikeOut":"del",
                       "setFontUnderline":"u"}
                canonical=next((v for k,v in known.items() if k in calls),name)
                mapped.extend((tag,canonical) for tag in tags if tag!="href")
            if not tail: break
            branch=tail[0]
    checked({"strong","em","u","del","code","a","img","sub","sup"}<=set(dict(mapped).values()),
            "native text decorations")
    keys=sorted(set(re.findall(r'\bkey\s*==\s*"([a-z-]+)"',nodes["styleText"])))
    checked({"font-size","font-weight","font-family","color","background-color","vertical-align",
             "text-decoration","--guidance-english"}<=set(keys),"inline style properties")
    return ('From Corelib Require Import Lists.ListDef.\nRequire Import EditRender SourceLex.\n'
            'Open Scope md_scope.\n'+emit("pairedTags",names)+emit("blockTags",blocks)+
            emit("rawTokens",pairs,True)+emit("inlineFaces",mapped,True)+emit("styleKeys",keys))


def extract_vocabulary():
    from pathlib import Path
    src="document/markdownreader.cpp"
    m=methods(src,"Markdown::SourceLines",{"damaged":4,"shieldBlocks":2})
    m.update(methods(src,"Markdown::(anonymous namespace)::Reader",{"inlineHtml":1,"open":2,"enter":2}))
    node=editor_declaration("../document/sourceformat.cpp","SourceFormat::(anonymous namespace)::separator",
                            "FunctionDecl","separator",definition=True)
    m["separator"]=node["inner"][-1]["inner"]
    text=(Path(__file__).resolve().parents[1]/"src"/src).read_text()
    m["styleText"]=text.split("void inlineStyle(",1)[1].split("class Reader",1)[0]
    return vocabulary(m)


def extract_entities():
    """Import the actual sorted character references, including pairs of
    scalars and non-BMP text. Use byte constructors so a large code point
    does not generate a unary term with tens of thousands of successors."""
    from pathlib import Path
    root=Path(__file__).resolve().parents[1]/"src/document"
    records=(root/"htmlentities.h").read_text().split("Entity named[] = {",1)[1].split("};",1)[0]
    maximum=unique(re.findall(r"constexpr int entityLimit = (\d+);",
                              (root/"sourceformat.h").read_text()))
    groups={}
    previous=""
    for line in records.strip().splitlines():
        match=re.fullmatch(r'\s*\{u"([A-Za-z0-9]+)", \{(0x[0-9a-f]+(?:, 0x[0-9a-f]+)?)\}\},',line)
        checked(bool(match),line)
        name,values=match.groups()
        checked(previous<name and len(name)+2<=int(maximum),"entity order or size")
        previous=name
        points="".join(chr(int(x,16)) for x in values.split(", ")).encode("utf-16-le")
        units="".join(f"character x{points[i]:02x} x{points[i+1]:02x}::"
                      for i in range(0,len(points),2))
        spelling="".join(f"x{ord(c):02x}::" for c in name[1:])
        groups.setdefault(name[0],[]).append(f'(entityKey ({spelling}[]),{units}[])')
    out=['From Corelib Require Import Lists.ListDef Init.Byte.',
         'Require Import EditRender StringEditor SourceLex.',
         'Open Scope md_scope.',f'Definition referenceLimit := {maximum}.',
         'Definition entityKey (xs:list byte) := map (fun x=>packByte x 0) xs.',
         'Definition character (lo hi:byte) := packByte lo (packByte hi 0).']
    for c,rows in groups.items():
        out.append('Definition entities'+c+' : list (Text*Text) :=\n  '+'::\n  '.join(rows)+'::[].')
    out.append('Definition namedGroup c : list (Text*Text) :=\n'+
               ''.join(f' if Nat.eqb c {ord(ch)} then entities{ch} else\n' for ch in groups)+' [].')
    return "\n".join(out)+"\n"
