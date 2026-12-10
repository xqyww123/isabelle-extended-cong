(* The checks of the comparison of strength at a node, which completes the answers about
   entailment between the relations of the node transitively: each check is a line, the engine's
   answer for two relations or a rewrite with its result and counters, against the line
   recorded. *)

theory Extended_Cong_Test_Strength_Base
  imports Extended_Cong_Test_Relations
begin

ML \<open>
structure Strength_Test =
struct

fun str ctxt t = Extended_Cong_Test.term_text ctxt t;

(*the lines of one theory, newest first*)
type log = string list Unsynchronized.ref;
fun new () : log = Unsynchronized.ref [];
fun add (log: log) s = log := s :: ! log;

(*what the engine hands back for "T entails S": the conditions of the first path, its theorem at
  two free variables, and the conditions of each path of the same cost*)
fun engine log ctxt0 bundles T S =
  let
    val ctxt = Extended_Cong_Test.include_bundles bundles ctxt0;
    val R = Extended_Cong_Test_HOL.relation;
    val answer =
      (case Cong_Entailment.entailed ctxt [R S] [R T] of
        [Cong_Entailment.No_Rule] => "No_Rule"
      | [Cong_Entailment.Entails {first, ties}] =>
          let
            val aT = Term.domain_type (Term.fastype_of T);
            val cx = Thm.cterm_of ctxt (Free ("x", aT)) and cy = Thm.cterm_of ctxt (Free ("y", aT));
            fun conds ({conditions, ...}: Cong_Entailment.entailment) =
              "[" ^ commas (map (str ctxt) conditions) ^ "]";
            val others = ties ();
          in
            "Entails; conditions of the first path " ^ conds first ^ "; its theorem: " ^
            str ctxt (Thm.prop_of (#thm first (cx, cy))) ^ "; paths of the same cost: " ^
            string_of_int (length others) ^
            (if null others then "" else " with conditions " ^ commas (map conds others))
          end
      | _ => "an answer list of another length");
  in add log ("engine    " ^ str ctxt0 T ^ "  entails  " ^ str ctxt0 S ^ ": " ^ answer) end;

val shown =
  ["candidates", "attempts", "taken", "engine_questions", "normal_forms", "condition_proofs",
   "condition_failures", "refl_trans_failures", "relation_steps"];

(*a rewrite as a line: the term, the result, whether it changed, the counters*)
fun probe log name ctxt0 bundles t =
  let
    val ctxt = Extended_Cong_Test.include_bundles bundles ctxt0;
    val (res, _, counts) = Extended_Cong_Test.capture name (fn () =>
      Extended_Cong_Test.run_conv Simplifier.rewrite Extended_Cong_Test.step_bound ctxt t);
    val res_text = Extended_Cong_Test.result_text ctxt res;
  in
    add log (name ^ ": " ^ str ctxt t ^ "   ==>   " ^ res_text ^
      (if res_text = str ctxt t then "   (UNCHANGED)" else "") ^
      "\n      " ^ Extended_Cong_Test.counters_text shown counts)
  end;

(*the lines of the log against the expected ones, in order*)
fun check_lines (log: log) expected =
  let
    val got = rev (! log);
    fun label s =
      space_implode " " (filter_out (equal "") (space_explode " " (hd (space_explode ":" s))));
  in
    ListPair.app (fn (e, g) => Extended_Cong_Test.check_text (label e) e g) (expected, got);
    Extended_Cong_Test.check "the number of lines" (length got = length expected)
      (fn () => string_of_int (length got) ^ " lines, " ^ string_of_int (length expected) ^
        " expected")
  end;

end
\<close>

end
