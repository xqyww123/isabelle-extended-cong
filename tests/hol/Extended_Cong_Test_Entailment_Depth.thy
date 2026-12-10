(* The entailment rule of Extended_Cong_Test_Entailment_Self, with the simplifier's trace hook
   counting the invocations of the simplifier whose term is a condition with the two binders:
   the prover's call on the entailment-shaped condition.  After a path whose conditions are not
   proved the prover is not tried, so there is none at any depth.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Entailment_Depth
  imports Extended_Cong_Test_Entailment_Base
begin

declare self_ent [cong entailment]

ML \<open>
structure Entailment_Depth =
struct

(*by depth: the invocations on a term with the two binders*)
val table = Synchronized.var "Entailment_Depth.table" (Inttab.empty: int Inttab.table);

fun reset () = Synchronized.change table (K Inttab.empty);

fun note depth t =
  if Entailment_Test.two_binders t then
    Synchronized.change table (Inttab.map_default (depth, 0) (fn n => n + 1))
  else ();

fun total () = Inttab.fold (fn (_, n) => fn m => m + n) (Synchronized.value table) 0;

fun show () =
  (case Inttab.dest (Synchronized.value table) of
    [] => "none"
  | rows =>
      commas (map (fn (d, n) => "depth " ^ string_of_int d ^ ": " ^ string_of_int n) rows));

end
\<close>

setup \<open>
  Raw_Simplifier.set_trace_ops
   {trace_invoke = fn {depth, cterm} => fn ctxt =>
      (Entailment_Depth.note depth (Thm.term_of cterm); ctxt),
    trace_rrule = fn _ => fn ctxt => fn cont => cont ctxt,
    trace_simproc = fn _ => fn ctxt => fn cont => cont ctxt}
\<close>

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  val t = \<^term>\<open>wr G0 (hk2 G0 a1)\<close>;
  fun run what bundles extra n =
    let
      val name = what ^ ", simp_depth_limit=" ^ string_of_int n;
      val _ = Entailment_Depth.reset ();
      val _ =
        rewrite name (cfg' bundles (SOME n) true extra) ctxt t Same
          (counts (1, n, n, 0, n, 2 * n, 0, 0));
    in
      Extended_Cong_Test.check (name ^ ": no invocation of the simplifier on the condition")
        (Entailment_Depth.total () = 0)
        (fn () => "invocations on the condition: " ^ Entailment_Depth.show ())
    end;
  val with_rk = ["b_wr", "b_rk", "b_hk2", "b_step", "b_pk"];
  val without_rk = ["b_wr", "b_hk2", "b_step", "b_pk"];
  val refusing = Raw_Simplifier.add_condition_solver ("refuse", refuse_two_binders);
in

val _ = List.app (run "with the relation's own cong rule" with_rk I) [3, 6, 8];
val _ = List.app (run "without the relation's own cong rule" without_rk I) [3, 6, 8];
val _ =
  List.app (run "with the relation's own cong rule, an item that proves none" with_rk refusing)
    [6];

end
\<close>

end
