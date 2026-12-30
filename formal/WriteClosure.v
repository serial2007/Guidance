(* Compare the entire ordered list, including empty branches. This is a
   static wiring property, independent of argument values and reachability. *)
Require Import WriteSpec WriteNative.

Theorem native_wiring_exact (caller : Caller) :
  WriteNative.native caller = WriteSpec.expected caller.
Proof. destruct caller; reflexivity. Qed.

Print Assumptions native_wiring_exact.
