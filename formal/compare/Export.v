From Corelib Require Import extraction.Extraction extraction.ExtrOcamlBasic.
Require Import SourceReport.
Extraction Language OCaml.
Extract Inductive nat => "int" [ "0" "(fun n -> n+1)" ]
 "(fun zero succ n -> if n = 0 then zero () else succ (n-1))".
Extract Inlined Constant Nat.add => "( + )".
Extract Inlined Constant Nat.mul => "( * )".
Extract Inlined Constant Nat.sub => "(fun a b -> max 0 (a-b))".
Extract Inlined Constant Nat.eqb => "( = )".
Extract Inlined Constant Nat.leb => "( <= )".
Extract Inlined Constant Nat.ltb => "( < )".
Extract Inlined Constant Nat.min => "min".
Extract Inlined Constant Nat.max => "max".
Extraction "scan.ml" signature.
