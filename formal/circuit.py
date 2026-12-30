"""Extract the native side of the write circuit from resolved Clang calls."""
from clang import cindex as cx

K=cx.CursorKind
PORTS={"begin","stage","stageMapped","commit","publishGaps","load","reload","restore","applyText"}
CONTROL={K.IF_STMT,K.CONDITIONAL_OPERATOR,K.FOR_STMT,K.CXX_FOR_RANGE_STMT,K.WHILE_STMT}

def spell(node):
    return "".join(t.spelling for t in node.get_tokens() if t.kind!=cx.TokenKind.COMMENT)

def port_name(target):
    if not target: return None
    owner,_,name=target.rpartition("::")
    if owner=="SourceEdit::Edit" and name in PORTS: return name
    return None

def link(node,port,ancestors):
    # Lexical declaration and callback paths do not depend on line numbers.
    # Keep the short-circuit predicate, receiver, and result use. Declaration
    # identities come from Clang. Tokens retain the exact argument expressions.
    parents=list(ancestors)
    parts=[]
    label=""
    for parent,index in parents:
        kind=parent.kind
        if kind==K.CALL_EXPR and parent.spelling=="operator=":
            label=spell(next(parent.get_children())).rsplit(".",1)[-1]
        if kind==K.LAMBDA_EXPR:
            parts.append("lambda:"+label)
        elif kind==K.VAR_DECL:
            label=parent.spelling
        elif kind in CONTROL:
            children=list(parent.get_children())
            if kind==K.IF_STMT and children[0].kind==K.VAR_DECL:
                if index<2: parts.append("condition")
                else: parts.append(("if:" if index==2 else "else:")+spell(children[0]))
                continue
            if index==0: parts.append("condition")
            elif kind in (K.IF_STMT,K.CONDITIONAL_OPERATOR):
                parts.append(("if:" if index==1 else "else:")+spell(children[0]))
            else: parts.append("loop")
        elif kind==K.RETURN_STMT: parts.append("return")
        elif kind==K.UNARY_OPERATOR:
            tokens=iter(parent.get_tokens())
            t=next(tokens,None)
            if t and t.spelling=="!": parts.append("not")
        elif kind==K.BINARY_OPERATOR:
            l,r=list(parent.get_children())[:2]
            operator=next((t.spelling for t in parent.get_tokens()
                if l.extent.end.offset<=t.location.offset<r.extent.start.offset
                and t.kind==cx.TokenKind.PUNCTUATION),None)
            if operator=="=": label=spell(l)
            if operator in ("&&","||") and index:
                parts.append(operator+spell(l))
    tokens=spell(node)
    receiver=tokens.split("."+port+"(",1)[0] if "."+port+"(" in tokens else ""
    args=[]
    for arg in node.get_arguments():
        v=spell(arg)
        if v.startswith("["): v="callback:"+v
        args.append(v)
    return dict(line=node.location.line,port=port,receiver=receiver,arguments=args,
                context=parts,result=label if port=="begin" else "")

def connections(f,identify):
    links=[]
    def descend(node,stack):
        if node.kind==K.CALL_EXPR and node.spelling in PORTS:
            target=node.referenced
            if target and (port:=port_name(identify(target))):
                links.append(link(node,port,stack))
        for i,child in enumerate(node.get_children()):
            descend(child,stack+[(node,i)])
    descend(f,[])
    return links
