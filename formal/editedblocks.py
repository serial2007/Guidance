"""Translate the bounded range loop. Qt exports are input data, never offsets."""
if __package__:
    from .frames import methods, expect, init, early, returned
    from .viewport import lower, checked, expr
else:
    from frames import methods, expect, init, early, returned
    from viewport import lower, checked, expr


def extract_blocks():
    editor=methods("editor/editor.h","Editor",{"freezeEditedBlocks":0,"freezePlan":4,"saveWrittenBody":0,"writeFrame":2})
    owners=methods("editor/editor.h","Logical::EditedBlocks",{"plan":4})
    return blocks(editor,owners)


def blocks(editor,owners):
    plan=owners["plan"]
    add=init(plan[3],"add")["inner"][-1]["inner"]
    checked(early(add[1],True)==("!",("edited","x","z","y","q")),"skip empty receipts")
    expect(init(add[3],"block"),("replacement","base","owners","doc","x","z","y","q"))
    test,resolve=add[4]["inner"]
    expect(test,("!",("block.operator bool",)))
    expect(resolve,("operator=","block",("resolve","base","owners","doc","x","y","q")))
    expect(init(add[6],"low"),("if",("plan.ranges.isEmpty",),"0",((("plan.ranges.last",),"raw"),"last")))
    raw=(("operator->","block"),"raw")
    checked(early(add[7],False)==("!",("ordered","low",(raw,"first"),(raw,"last"),"size")),"old bounds")
    expect(add[8],("plan.ranges.append",("operator*","block")))
    s=editor["freezeEditedBlocks"]
    expect(init(s[4],"plan"),("plan","base","this.bodyOwners","doc",("construct","int",("this.markdown.size",))))
    returned(s[6],("this.freezePlan",("operator*","plan"),("defaultValue","const QVector<QString>"),
                   "doc",("doc.revision",)))
    s=editor["freezePlan"]
    root=("operator->","snapshot")
    origin=(root,"origins")
    expect(s[1],("operator=",(origin,"text"),"this.markdown"))
    checked([(v["name"],expr(v["inner"][-1])) for v in s[4]["inner"]]==[("copied","0"),("emitted","0")],"initial cursors")
    loop=s[5]["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],("plan.blocks",))
    bounds,value,keep,space,save,append,advance,copy=loop[-1]["inner"]
    checked([(v["name"],expr(v["inner"][-1])) for v in bounds["inner"]]==
            [("start","block.raw.first"),("stop","block.raw.last")],"frozen endpoints")
    expect(init(value,"value"),("if",("values.isEmpty",),("this.exportEditedBlock","block"),
           ("values.at",(((root,"changes"),"size"),))))
    expect(init(keep,"keep"),("-","start","copied"))
    empty=("defaultValue","Frozen")
    checked(early(space,empty)==("!",("room","limit","emitted","keep",("value.size",))),"capacity")
    for test,name in [(save,"keep"),(s[8],"tail")]:
        expect(test["inner"][0],name)
        expect(test["inner"][1],("retained.append",("fields","emitted","copied",name)))
    expect(append,(((root,"changes"),"append"),("fields","start",("-","stop","start"),"value")))
    expect(advance,("+=","emitted",("+","keep",("construct","int",("value.size",)))))
    expect(copy,("=","copied","stop"))
    expect(init(s[6],"tail"),("-",("construct","int",("this.markdown.size",)),"copied"))
    reject=lower(early(s[7],empty),{("room","limit","emitted","tail","0"):"(room limit emitted tail 0)",
        ("!=","doc",("this.page.document",)):"newDoc",("!=","revision",("doc.revision",)):"newRevision",
        ("sameSnapshot",(origin,"text"),"this.markdown"):"stable"})
    expect(s[9],("operator=",(origin,"runs"),("construct","SourceFormat::OriginRuns","retained")))
    expect(s[10],("=",(root,"size"),("+","emitted","tail")))
    returned(s[11],"snapshot")
    save=editor["saveWrittenBody"]
    expect(save[4]["inner"][1]["inner"][0],("operator=","snapshot",("this.freezeEditedBlocks",)))
    expect(init(save[7],"published"),("publishFrozen","this.committed","snapshot","companion"))
    expect(init(editor["writeFrame"][-7],"source"),("writeOwner",((("grid.firstCursorPosition",),"block"),),
        ((("grid.lastCursorPosition",),"block"),),"this.page.pureMarkdown"))
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceCall SourceCallProgram BlockWriteProgram Origins.
Definition frozenEnd limit emitted tail newDoc newRevision stable := {reject}.
Definition OwnerValue := (nat*nat*Text)%type.
Fixpoint freezeLoop limit size copied emitted newDoc newRevision stable (bs:list OwnerValue)
  : option (list FrozenChange * list Retained * nat) :=
 match bs with
 | []=>let tail:=size-copied in
       if frozenEnd limit emitted tail newDoc newRevision stable then None
       else Some ([],keepRun copied emitted tail [],emitted+tail)
 | (start,stop,value)::rest=>
   let keep:=start-copied in
   if andb (BlockWriteProgram.ordered copied start stop size)
           (room limit emitted keep (length value)) then
    match freezeLoop limit size stop (emitted+(keep+length value)) newDoc newRevision stable rest with
    | None=>None
    | Some (ds,rs,total)=>Some ((Some start,Some (stop-start),value)::ds,
                             keepRun copied emitted keep rs,total)
    end
   else None
 end.
"""
