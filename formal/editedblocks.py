"""Translate the bounded range loop. Qt exports are input data, never offsets."""
if __package__:
    from .frames import methods, expect, init, early, returned
    from .viewport import lower, checked, expr
else:
    from frames import methods, expect, init, early, returned
    from viewport import lower, checked, expr


def exporter(s):
    pure, check, inserted, written, old, same, grid, canonical, prior, missing, retain, compact, use, done = s
    expect(init(pure,"pure"),"this.page.pureMarkdown")
    def replay(wire):
        return ("this.replaysOwner","block.first","block.last",wire)
    yes,no=init(check,"checked")["inner"][-1]["inner"]
    checked(early(yes,"wire")==replay("wire"),"verify exported owner")
    returned(no,("defaultValue","std::optional<QString>"))
    expect(inserted["inner"][0],"block.replacesParagraph")
    write,extra,take=inserted["inner"][1]["inner"]
    expect(init(write,"value"),("writeInsertedFrames","block.first","block.last","pure"))
    expect(extra["inner"][0],("<","block.now.last",("-",((("this.page.document",),"characterCount"),),"1")))
    expect(extra["inner"][1],("operator+=","value","10"))
    returned(take,("operator()","checked","value"))
    expect(init(written,"written"),("writeOwner","block.first","block.last","pure"))
    expect(init(old,"old"),("this.markdown.mid","block.raw.first",("-","block.raw.last","block.raw.first")))
    fallback=("operator()","checked","written")
    checked(early(same,fallback)==("operator==","written","old"),"equal spelling needs replay")
    expect(init(grid,"table"),("!=",((("construct","QTextCursor","block.first"),"currentTable"),),"nullptr"))
    canon=init(canonical,"canonical")["inner"][-1]["inner"]
    expect(canon[2],("this.importBody",("&","parsed"),"wire",("defaultValue","const QString"),
           "Metadata","default","default","default"))
    returned(canon[-1],("writeOwner","a","z","pure"))
    expect(init(prior,"prior"),("operator()","canonical","old"))
    checked(early(missing,fallback)==("!",("prior.operator bool",)),"missing canonical spelling")
    checked(early(retain,"old")==("&&",("operator==",("operator*","prior"),"written"),replay("old")),
            "retain old owner only after replay")
    expect(init(compact,"compact"),("if","table",("retainGrid","old",("operator*","prior"),"written"),
           ("project","old",("operator*","prior"),"written")))
    proposed=("operator*","compact")
    checked(early(use,proposed)==("&&",("&&",("&&",("compact.operator bool",),
            ("operator!=",proposed,"written")),("operator==",("operator()","canonical",proposed),"written")),
            replay(proposed)),"compact replay")
    returned(done,fallback)
    return """
Require ReceiptProgram OwnerPath.
Record ExportInputs := exportInputs {
    writtenOwner:Text; insertedFrames:Text; isGrid:bool; canonical:Text->option Text;
    compactWire:bool->Text->Text->Text->option Text
}.
Definition verified (check:Text->bool) t := if check t then Some t else None.
Definition freshOffer (source:Text) size b inputs (check:Text->bool) :=
 if ReceiptProgram.replaces b then
   verified check (if Nat.ltb (ReceiptProgram.newEnd b) size
                   then insertedFrames inputs++[10] else insertedFrames inputs)
 else
 let written:=writtenOwner inputs in
 let '(a,z):=ReceiptProgram.extent b in
 let old:=selected source a (z-a) in
 let fallback:=verified check written in
 if OwnerPath.equal written old then fallback else
 match canonical inputs old with
 | None=>fallback
 | Some prior=>if andb (OwnerPath.equal prior written) (check old) then Some old else
    match compactWire inputs (isGrid inputs) old prior written with
    | Some t=>if andb (andb (negb (OwnerPath.equal t written))
                   (match canonical inputs t with Some w=>OwnerPath.equal w written | None=>false end))
                   (check t) then Some t else fallback
    | None=>fallback end
 end.
Fixpoint allOffered (offer:ReceiptProgram.Owner->option Text) bs :=
 match bs with []=>true | b::tail=>match offer b with
 | Some _=>allOffered offer tail | None=>false end end.
"""

def extract_blocks():
    editor=methods("editor/editor.h","Editor",{"exportEditedBlock":1,"freezeEditedBlocks":0,"freezePlan":4,"saveWrittenBody":0,"writeFrame":2})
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
    bounds,fresh,absent,value,keep,space,save,append,advance,copy=loop[-1]["inner"]
    checked([(v["name"],expr(v["inner"][-1])) for v in bounds["inner"]]==
            [("start","block.raw.first"),("stop","block.raw.last")],"frozen endpoints")
    expect(init(fresh,"fresh"),("if",("values.isEmpty",),("this.exportEditedBlock","block"),("rect",)))
    checked(early(absent,("defaultValue","Frozen"))==("&&",("values.isEmpty",),
            ("!",("fresh.operator bool",))),"complete verified vector")
    expect(init(value,"value"),("if",("values.isEmpty",),("operator*","fresh"),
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
""" + exporter(editor["exportEditedBlock"])
