(*  Title:      extended_cong/tests/extended_cong_test.ML

The checks shared by the tests of extended_cong.  A failing check raises ERROR with its name, what
it got and what it expected.
*)

structure Extended_Cong_Test =
struct

(** texts **)

fun plain s = XML.content_of (YXML.parse_body s);
fun term_text ctxt t = plain (Syntax.string_of_term ctxt t);
fun thm_text ctxt th = plain (Thm.string_of_thm ctxt th);
fun ints xs = "[" ^ commas (map string_of_int xs) ^ "]";


(** checks **)

fun check name ok details =
  if ok then () else error ("Failed check: " ^ name ^ "\n  " ^ details ());

fun check_text name expected actual =
  check name (actual = expected) (fn () => "expected: " ^ expected ^ "\n  got:      " ^ actual);

(*what f gives; an exception fails the check of this name*)
fun capture name f =
  (case Exn.capture_body f of
    Exn.Res x => x
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else error ("Failed check: " ^ name ^ "\n  exception " ^ Runtime.exn_message exn));

(*the context in an option; NONE fails the check of this name*)
fun context_of _ (SOME ctxt) = ctxt
  | context_of name NONE = error ("Failed check: " ^ name ^ ": a context\n  got none");


(** counters of Simp_Stats **)

fun counter counts c = the_default ~1 (AList.lookup (op =) counts c);

fun counters_text names counts =
  commas (map (fn c => c ^ "=" ^ string_of_int (counter counts c)) names);

(*the calls that a bound on them counts (structure Simp_Calls), without a refused one*)
val call_counters = ["simp_calls", "condition_proofs", "normal_forms"];
fun calls_of counts = Integer.sum (map (counter counts) call_counters);

(*f on a context: the counters of Simp_Stats; the calls counted meanwhile are calls_of them*)
fun counting f ctxt =
  let
    val (ctxt1, calls) = Simp_Calls.meter ctxt;
    val (res, counts) = Simp_Stats.counting f ctxt1;
    val _ =
      check "the calls counted" (calls () = calls_of counts) (fn () =>
        string_of_int (calls ()) ^ " calls, " ^ counters_text call_counters counts);
  in (res, counts) end;

(*a condition on a counter: its name, the test, what is expected*)
type condition = string * (int -> bool) * string;

fun eq_to c n : condition = (c, fn v => v = n, c ^ " = " ^ string_of_int n);
fun at_most c n : condition = (c, fn v => v <= n, c ^ " <= " ^ string_of_int n);
fun at_least c n : condition = (c, fn v => v >= n, c ^ " >= " ^ string_of_int n);

val shown_counters =
  ["visits", "candidates", "attempts", "selections", "selection_hits", "reselections",
   "applications", "instances", "restarts", "refused_starts", "weakened_marks", "differences",
   "recorded_skips", "condition_proofs", "condition_failures", "engine_questions",
   "normal_forms"];


(** rewriting **)

val step_bound = 10000;

(*conv on t under a bound of simplifier steps: the right-hand side (NONE: the bound is reached),
  the steps, the counters*)
fun run_conv conv bound ctxt t =
  let
    val ct = Thm.cterm_of ctxt t;
    val ((res, steps), counts) =
      counting (fn ctxt' => Simp_Steps.counting bound (fn c => conv c ct) ctxt') ctxt;
    val rhs = if steps > bound then NONE else SOME (Thm.term_of (Thm.rhs_of (Exn.release res)));
  in (rhs, steps, counts) end;

fun rewrite ctxt t = run_conv Simplifier.rewrite step_bound ctxt t;

val norm = Envir.beta_eta_contract;

fun same_result (SOME u, SOME e) = norm u aconv norm e
  | same_result (NONE, NONE) = true
  | same_result _ = false;

fun result_text _ NONE = "the step limit"
  | result_text ctxt (SOME u) = term_text ctxt u;

(*Rewriting t by conv gives expect (NONE: the step limit); simp at simp_at gives the same; the
  counters meet the conditions; with idempotent, a second call on the result leaves it as it is,
  unless the first call gave the weakened mark.*)
fun gen_probe {conv, idempotent} name ctxt t expect simp_at conditions =
  let
    fun run u = capture name (fn () => run_conv conv step_bound ctxt u);
    val (res, _, counts) = run t;
    val at = Option.map (#1 o run) simp_at;
    val second =
      (case res of
        SOME u =>
          if idempotent andalso counter counts "weakened_marks" = 0 then
            (case #1 (run u) of
              SOME u' => if norm u' aconv norm u then NONE else SOME (SOME u')
            | NONE => SOME NONE)
          else NONE
      | NONE => NONE);
    val failed = filter_out (fn (c, test, _) => test (counter counts c)) conditions;
    val ok =
      same_result (res, expect) andalso
      (case at of NONE => true | SOME r => same_result (res, r)) andalso
      is_none second andalso null failed;
  in
    check name ok (fn () =>
      "expected: " ^ result_text ctxt expect ^ "\n  got:      " ^ result_text ctxt res ^
      (case (simp_at, at) of
        (SOME u, SOME r) => "\n  simp at " ^ term_text ctxt u ^ ": " ^ result_text ctxt r
      | _ => "") ^
      (if null conditions then "" else "\n  counters expected: " ^ commas (map #3 conditions)) ^
      (if null failed then "" else "\n  counters failed: " ^ commas (map #1 failed)) ^
      (case second of
        NONE => ""
      | SOME r => "\n  a second call changes the result to: " ^ result_text ctxt r) ^
      "\n  counters: " ^ counters_text shown_counters counts)
  end;

fun probe name ctxt t expect conditions =
  gen_probe {conv = Simplifier.rewrite, idempotent = true} name ctxt t expect NONE conditions;

(*the same, and simp at simp_at gives the same result*)
fun probe_at name ctxt t expect simp_at conditions =
  gen_probe {conv = Simplifier.rewrite, idempotent = true} name ctxt t expect (SOME simp_at)
    conditions;


(** declarations **)

(*the facts of the bundles with their attributes, applied in a visible context: a refused
  declaration is an error (Bundle.includes applies them in a context that is not visible)*)
fun include_bundles names ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun transfer (ths, atts) = (map (Thm.transfer thy) ths, (map o map) (Token.transfer thy) atts);
    fun include_one name ctxt' =
      let val facts = map transfer (Bundle.get ctxt' (Bundle.check ctxt' (name, Position.none)))
      in #2 (Attrib.local_notes "" [(Binding.empty_atts, facts)] ctxt') end;
  in fold include_one names ctxt end;

(*an attribute written as text, e.g. cong "eqs G"*)
fun attribute_src ctxt text =
  (case filter Token.is_proper (Token.explode0 (Thy_Header.get_keywords' ctxt) text) of
    name :: args =>
      Attrib.check_src ctxt (Token.make_src (Token.content_of name, Position.none) args)
  | [] => error "attribute_src");

(*a declaration as "declare" makes it, in a visible local theory*)
fun declare thy text ths =
  Named_Target.theory_map
    (fn lthy => snd (Local_Theory.note ((Binding.empty, [attribute_src lthy text]), ths) lthy))
    thy;

fun attribute_on att th ctxt =
  Context.proof_of (Thm.attribute_declaration att th (Context.Proof ctxt));

(*the attribute written as text, applied to th in ctxt*)
fun declare_in ctxt text th =
  attribute_on (Attrib.attribute ctxt (attribute_src ctxt text)) th ctxt;

(*the attribute of a modifier of simp written as text, e.g. flip: or cong:*)
fun modifier ctxt text =
  let
    val toks =
      Token.explode (Thy_Header.get_keywords' ctxt) Position.none text |> filter Token.is_proper;
    val (m: Method.modifier, _) =
      Scan.finite Token.stopper (Scan.first Simplifier.simp_modifiers') toks;
  in #attribute m end;

fun error_text f =
  (case Exn.capture_body f of
    Exn.Exn (ERROR msg) => plain msg
  | Exn.Exn exn => "EXCEPTION " ^ plain (Runtime.exn_message exn)
  | Exn.Res _ => "(no error)");


(** warnings **)

(*Every warning goes through one dispatcher: a thread that collects warnings keeps them and
  they are not printed; a listener records those it accepts, from any thread.*)
val collectors =
  Synchronized.var "Extended_Cong_Test.collectors"
    ([]: (Isabelle_Thread.T * string list Unsynchronized.ref) list);
val listeners =
  Synchronized.var "Extended_Cong_Test.listeners"
    ([]: ((string -> bool) * string list Synchronized.var) list);

val printed = ! Private_Output.warning_fn;

fun dispatch ss =
  let
    val s = implode ss;
    val _ =
      Synchronized.value listeners |> List.app (fn (accepts, var) =>
        if accepts (plain s) then Synchronized.change var (cons (plain s)) else ());
  in
    (case AList.lookup Isabelle_Thread.equal (Synchronized.value collectors)
        (Isabelle_Thread.self ()) of
      SOME r => r := s :: ! r
    | NONE => printed ss)
  end;

val _ = Private_Output.warning_fn := dispatch;

(*the warnings accepted by accepts from now on, newest first*)
fun listen accepts =
  let val var = Synchronized.var "Extended_Cong_Test.listener" []
  in Synchronized.change listeners (cons (accepts, var)); var end;

(*what f gives, and the warnings it prints in this thread*)
fun collect f =
  let
    val r = Unsynchronized.ref [];
    val _ = Synchronized.change collectors (cons (Isabelle_Thread.self (), r));
    val res = Exn.capture f ();
    val _ = Synchronized.change collectors (filter_out (fn (_, r') => r' = r));
  in (Exn.release res, map plain (rev (! r))) end;

(*the error of f and the warnings it prints*)
fun outcome f =
  let val (err, ws) = collect (fn () => (f (); "") handle ERROR msg => plain msg)
  in
    cat_lines
      ((if err = "" then ["(no error)"] else ["ERROR: " ^ err]) @ map (prefix "WARNING: ") ws)
  end;

fun check_outcome name f expected = check_text name expected (outcome f);


(** the congruence rules of a head **)

fun ordinary_congs ctxt c =
  Raw_Simplifier.dest_congs (Simplifier.simpset_of ctxt)
  |> filter (fn ((_, a), _) => a = c) |> map #2;

fun extended_congs ctxt c =
  #extended_congs (Raw_Simplifier.dest_extended (Simplifier.simpset_of ctxt))
  |> filter (fn ((_, a), _) => a = c) |> maps #2;

fun is_weak ctxt c =
  exists (fn (_, a) => a = c) (#weak_congs (Raw_Simplifier.dest_ss (Simplifier.simpset_of ctxt)));

(*the rules of head c in one line: ordinary; extended; in the weak list*)
fun cong_table ctxt c =
  let
    fun ths [] = "none"
      | ths l = space_implode "; " (map (thm_text ctxt) l);
  in
    "ordinary: " ^ ths (ordinary_congs ctxt c) ^ " / extended: " ^ ths (extended_congs ctxt c) ^
      " / weak: " ^ Value.print_bool (is_weak ctxt c)
  end;

fun check_table ctxt name c expected =
  check_text (name ^ " -- head " ^ c) expected (cong_table ctxt c);

(*the attribute att on th in ctxt: the error text, or the rules of head c afterwards*)
fun try_attribute ctxt att th c =
  (case Exn.capture (fn () => Thm.attribute_declaration att th (Context.Proof ctxt)) () of
    Exn.Res context' => "accepted; " ^ cong_table (Context.proof_of context') c
  | Exn.Exn (ERROR msg) => "error: " ^ plain msg
  | Exn.Exn exn => Exn.reraise exn);

fun try_text ctxt text th c =
  try_attribute ctxt (Attrib.attribute ctxt (attribute_src ctxt text)) th c;

(*the attribute of the modifier of cong written as text, e.g. cong:*)
fun try_modifier ctxt text th c =
  let
    val toks =
      Token.explode (Thy_Header.get_keywords' ctxt) Position.none text |> filter Token.is_proper;
    val (m: Method.modifier, _) =
      Scan.finite Token.stopper (Scan.first Simplifier.cong_modifiers) toks;
  in try_attribute ctxt (#attribute m) th c end;

(*a local theory operation on thy: the error text, or "done"*)
fun try_theory thy f =
  (case Exn.capture (fn () => Named_Target.theory_map f thy) () of
    Exn.Res _ => "done"
  | Exn.Exn (ERROR msg) => "error: " ^ plain msg
  | Exn.Exn exn => Exn.reraise exn);


(** the walk order of a rule **)

(*the arguments in the walk order and restart_reads, NONE if th is no extended rule*)
fun walk_order ctxt th =
  (case Simplifier.read_cong ctxt NONE th of
    Simplifier.Extended r => SOME (map #arg (#premises r), #restart_reads r)
  | _ => NONE);

fun check_walk_order ctxt name th walk restart =
  let val r = walk_order ctxt th in
    check name (r = SOME (walk, restart)) (fn () =>
      "expected walk order " ^ ints walk ^ ", restart_reads " ^ ints restart ^ "; got " ^
      (case r of
        SOME (w, rs) => "walk order " ^ ints w ^ ", restart_reads " ^ ints rs
      | NONE => "no extended rule"))
  end;


(** rules of the simpset, for simp flip: **)

(*up to the names of schematic variables*)
fun norm_vars t =
  let val t' = Envir.beta_eta_contract t in
    Term.subst_Vars
      (map_index (fn (i, (xi, T)) => (xi, Var (("v", i), T))) (rev (Term.add_vars t' []))) t'
  end;

fun same_prop (t, u) = norm_vars t aconv norm_vars u;

(*a proposition as written, its free variables that ctxt does not fix schematic*)
fun schematic ctxt s =
  Term.map_aterms
    (fn t as Free (x, T) => if Variable.is_fixed ctxt x then t else Var ((x, 0), T) | t => t)
    (Syntax.read_prop ctxt s);

fun mentions cs t = Term.exists_subterm (fn Const (c, _) => member (op =) cs c | _ => false) t;

(*the rules of the simpset that mention one of the constants cs, each with its kind: simps for
  rules of \<equiv>, relation_simps for rules of a relation*)
fun rules_of cs ctxt =
  let
    val ss = Simplifier.simpset_of ctxt;
    fun pick kind ths =
      map_filter (fn (_, th) =>
        let val t = Thm.full_prop_of th
        in if mentions cs t then SOME (kind, t) else NONE end) ths;
  in
    pick "simps" (#simps (Raw_Simplifier.dest_ss ss)) @
    pick "relation_simps" (#relation_simps (Raw_Simplifier.dest_extended ss))
  end;

fun rules_text ctxt rs =
  if null rs then "(none)" else commas (map (fn (k, t) => k ^ ": " ^ term_text ctxt t) rs);

fun same_rules (xs, ys) =
  let fun has zs (k: string, t) = exists (fn (k', t') => k = k' andalso same_prop (t, t')) zs
  in length xs = length ys andalso forall (has ys) xs andalso forall (has xs) ys end;

fun check_rules name ctxt cs expected =
  let val got = rules_of cs ctxt in
    check name (same_rules (got, expected)) (fn () =>
      "expected: " ^ rules_text ctxt expected ^ "\n  got:      " ^ rules_text ctxt got)
  end;

val add_simps = Raw_Simplifier.add_simps;
val flip = attribute_on Simplifier.simp_flip;

(*rewriting the proposition written as input by conv, under a bound of steps, gives expected
  (NONE: the step limit), up to the names of schematic variables*)
fun check_rewrite name conv bound ctxt input expected =
  let
    val (got, _, _) =
      capture name (fn () => run_conv conv bound ctxt (Syntax.read_prop ctxt input));
    val exp = Option.map (Syntax.read_prop ctxt) expected;
    val ok =
      (case (got, exp) of
        (SOME t, SOME u) => same_prop (t, u)
      | (NONE, NONE) => true
      | _ => false);
  in
    check name ok (fn () =>
      "expected: " ^ result_text ctxt exp ^ "\n  got:      " ^ result_text ctxt got)
  end;


(** symmetry and transitivity of the relation a proposition states **)

fun relation_of ctxt s =
  let val t = Syntax.read_prop ctxt s
  in (#1 (the (Cong_Entailment.read_statement ctxt t)), Term.maxidx_of_term t) end;

fun symmetry_of ctxt s =
  let val (U, maxidx) = relation_of ctxt s in Simplifier.symmetry ctxt maxidx U end;

fun transitivity_of ctxt s =
  let val (U, maxidx) = relation_of ctxt s in Simplifier.transitivity ctxt maxidx U end;

(*the rule got is the proposition written as expected, up to the names of its variables*)
fun check_rule name ctxt got expected =
  let
    val got' = Option.map Thm.full_prop_of got;
    val exp = Option.map (schematic ctxt) expected;
    fun show NONE = "NONE"
      | show (SOME t) = term_text ctxt t;
    val ok =
      (case (got', exp) of
        (SOME t, SOME u) => same_prop (t, u)
      | (NONE, NONE) => true
      | _ => false);
  in check name ok (fn () => "expected: " ^ show exp ^ "\n  got:      " ^ show got') end;

end;
