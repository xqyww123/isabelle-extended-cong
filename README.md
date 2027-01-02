# extended_cong

With this package, Isabelle's simplifier rewrites modulo relations other than `≡`. Every position
that the simplifier visits carries a relation, the *relation of the position*. At a position of
relation `N`, the simplifier does what it does without this package, with `N` in place of `≡`: it
replaces the subterm `t` by a term `t'` with `N t t'`, using the rewrite rules whose relation
entails `N`, and joins its steps by the transitivity of `N`. The whole term is at `≡`. Isabelle's
simplifier without this package is the case where every position is at `≡`.

The relations of the arguments of `f t₁ … tₙ` are given by *extended congruence rules* of `f`:
congruence rules whose premises or conclusion state relations other than `≡`, for example
`x =⇘G⇙ x' ⟹ y =⇘G⇙ y' ⟹ x * y =⇘G⇙ x' * y'`. A relation is *registered* by its reflexivity
theorem; its congruence rules, declared with a relation written (`[cong "R"]`), may come before or
after. Once it is registered, a simp theorem that states `l R r` can also rewrite `l` to `r`
at a position of `R`.

What stays as it is:

- A simplification still proves `t ≡ t'`. `simp`, `auto` and the other tools are used as before.
- Where no relation is registered and the simpset has no extended congruence rule, simplification
  gives the same results and takes the same steps as with `generic_mksimps` alone. HOL itself
  registers no relation.
- At `≡`, a relation rewrite rule cannot rewrite the term directly. An extended congruence rule
  concluding `≡` can put its arguments at other relations. Registration also enables reflexivity
  solvers and, in HOL, adds ordinary simp rules. See [Registering a relation](#registering-a-relation).
- The mechanism is part of Pure and does not depend on HOL. On Pure alone, relations have type
  `'a ⇒ 'a ⇒ prop`.

This package changes Isabelle2026 only. It is built on `generic_mksimps`. In Isar it adds
`[cong "R"]`, `[cong entailment]` and, in HOL, `[simplifier_relation]`. The modifier `simp flip:`
also applies to rules of relations.

## An example

`eqs G x y` is an equality indexed by a structure `G` (read `x =⇘G⇙ y`), `mults G x y` is the
product `x * y` in `G`, and `ones G` is its unit. The proofs are left out.

```isabelle
lemma eqs_refl: "eqs G x x"
lemma eqs_trans [trans]: "eqs G x y ⟹ eqs G y z ⟹ eqs G x z"
lemma eqs_cong: "G = G' ⟹ eqs G x x' ⟹ eqs G y y' ⟹ eqs G x y = eqs G' x' y'"
lemma mults_cong: "G = G' ⟹ eqs G x x' ⟹ eqs G y y' ⟹ eqs G (mults G x y) (mults G' x' y')"
lemma mults_one: "eqs G (mults G x (ones G)) x"

declare eqs_refl [cong "eqs G"]
declare eqs_cong [cong "eqs G"] mults_cong [cong "eqs G"]
declare mults_one [simp]
```

- The first declaration registers the relation pattern `eqs ?G` (see "Registering a relation").
  Its transitivity rule `eqs_trans` is found in `[trans]` where the relation is used.
- `eqs_cong` is the relation's own congruence rule: in a statement `eqs G l r`, it puts `l` and
  `r` at positions of relation `eqs G`.
- `mults_cong` puts both factors at `eqs G`. Its premise `G = G'` puts the *subscript* `G` at `≡`:
  the argument that is also a parameter of the relation.
- `mults_one` is a rewrite rule of `eqs G`.

Now `simp` proves `eqs G (mults G a (mults G b (ones G))) (mults G a b)`:

1. The whole statement is at `≡`. `eqs_cong` is chosen there: `G` goes to `≡`, both sides to
   `eqs G`.
2. At the left side, `mults_cong` is chosen: `G` goes to `≡`, `a` and `mults G b (ones G)` to
   `eqs G`.
3. At `mults G b (ones G)`, `mults_one` rewrites to `b`, a step of `eqs G`.
4. An instance of `mults_cong` gives `eqs G (mults G a (mults G b (ones G))) (mults G a b)`; an
   instance of `eqs_cong` turns the statement into `eqs G (mults G a b) (mults G a b)`.
5. The registration made `eqs_refl` the simp rule `eqs G x x ≡ True`, which ends the proof.

## Registering a relation

`[cong "R"]` on a reflexivity theorem `R x x` registers the relation `R`. The theorem may have
conditions.

- `R` is written either `c t₁ … tₖ`, which relates `x` to `y` as `c t₁ … tₖ x y`, or
  `λx y. c s₁ … sₖ`, where `x` and `y` are two of the `sᵢ` and occur nowhere else. `c` is a
  constant or a fixed variable.
- The *parameters* of a relation are the other arguments of its head, such as `G` in `eqs G`.
  Free variables of `R` that are not fixed in the context stand for parameters: `[cong "eqs G"]`
  registers the *relation pattern* `eqs ?G`.
- In HOL, a predicate `R :: 'a ⇒ 'a ⇒ bool` stands for the relation `λx y. Trueprop (R x y)`.

The transitivity rule of `R` is looked up where the relation is used, not at the registration, so
it may be declared before or after the registration. A rule in `[trans]` of the context at hand
fits when it has the premises `R x y` and `R y z`, in this order and at any places, and the
conclusion `R x z`, for the relation instance `R` that is used; a more general rule fits through
its instance. Its other premises are conditions; they may come last, as Isabelle's `also` needs.
If no rule fits, registration succeeds with a warning. If rules fit but none satisfies the
restriction on variables below, registration fails.

The requirements:

- Every schematic term variable in the conditions of the reflexivity theorem or the transitivity
  rule must occur in `R`. The conditions may mention the parameters, not the related terms. An
  indexed equality meant for the elements of a carrier must therefore also be reflexive and
  transitive outside the carrier, for example by relating each element outside it only to itself.
- `≡` and the object logic's equality cannot be registered. A relation and its converse cannot
  both be registered.

To use `R` as the relation of a position, the simplifier needs both reflexivity and transitivity.
It selects the most recently declared fitting transitivity rule that satisfies the variable
restriction, then tries to prove the conditions of both theorems (see [Conditions](#conditions)).
If this fails, it does not try an earlier transitivity rule.

What a registration adds:

- In HOL the reflexivity theorem becomes the ordinary simp rule `R x x ≡ True`. The prover proves
  its conditions as for any simp rule; `simp del:` removes it, and `simp only:` does not have it.
  Pure alone has no such rule.
- All registered relations share two solvers, one safe and one unsafe. They can close a subgoal
  `R l r` by reflexivity alone, without a transitivity rule. The unsafe one may
  instantiate a schematic variable of the goal: `simp` proves
  `eqs K (mults K a (mults K b (ones K))) ?r` with `?r := mults K a b`. The safe one leaves `?r`
  alone.

Repeating the same pattern and reflexivity statement leaves their priority in the registry
unchanged. A different reflexivity statement replaces the previous one for the same pattern.
For replacement, the registry compares both the written pattern and any normal form it retained.
Overlapping patterns coexist: if `eqs ?G` is registered and a locale registers `eqs H`, a
statement matching both is read using the later registration. If two theories registered the
same pattern, a theory importing both keeps the first one's registration. A relation cannot be
unregistered: `[cong del]` and `[cong del "R"]` on a reflexivity theorem are errors.

### Registering by a predicate (HOL)

In HOL, one fact registers a relation together with its other rules: `[simplifier_relation]` on a
fact `conds ⟹ equivp R` or `conds ⟹ partial_preordering R`.

- On `equivp R` it derives four rules and declares each: the reflexivity theorem with
  `[cong "R"]` (the registration), the transitivity rule with `[trans]`, the symmetry rule with
  `[sym]`, and the relation's own congruence rule with `[cong "R"]`. The congruence rule has a
  premise `p = p'` for each parameter `p` of `R`, so the parameters are simplified too.
- On `partial_preordering R` it derives the reflexivity theorem and the transitivity rule only.
- Every derived rule keeps the conditions `conds`.
- On any other fact it is an error.
- `[simplifier_relation "S"]` reads `S` as `[cong "S"]` does and checks that `R` is `S` with
  values for its variables: `[simplifier_relation "mq p"]` accepts a fact about `mq 5`, while
  `[simplifier_relation "mq 5"]` refuses one about `mq p` for every `p`.

```isabelle
lemma mq_equivp [simplifier_relation]: "0 < p ⟹ equivp (λx y. [x = y] (mod p))"
```

declares, among others, `0 < p ⟹ p = p' ⟹ [x = x'] (mod p) ⟹ [y = y'] (mod p) ⟹
[x = y] (mod p) = [x' = y'] (mod p')`. A locale, an interpretation or a bundle replays the
attribute, which derives the rules again from the copy of the fact.

### The symmetry rule

A relation may have a symmetry rule. It serves only to turn rules of the relation round (see
"Rewrite rules of relations"), and it is looked up where a rule is turned round, not at the
registration. So it may be declared at any time, before or after the registration.

- The rule used is the last declared rule in `[sym]` of the context at hand that has a premise
  `R x y`, at any place, and the conclusion `R y x`, for the relation instance `R` to be turned.
  A general rule fits through its instance, and a rule stated for one instance fits that instance.
- Its conditions may mention anything, also the related terms. They become conditions of the
  rule turned round.

## Congruence rules

A congruence rule has the shape

    conditions ⟹ rewritings ⟹ R (f t₁ … tₙ) (f u₁ … uₙ)

`R` is its *conclusion relation*, `f t₁ … tₙ` its *left side*, and `f` its *head*, a constant or a
fixed variable. `R` is `≡` (the object logic's `=` counts as `≡`), a registered relation, or the
relation named in `[cong "R"]`, which may be registered later. The premises may come in any
order: a premise of the shape below for an argument is a rewriting, and every other premise is a
condition. Each argument `tᵢ` has a rewriting or none:

- A *rewriting* `⋀z. H ⟹ S (tᵢ z) (uᵢ z)`, with `uᵢ` a variable unlike `tᵢ`: the argument may be
  rewritten by the relation `S` (`≡`, a registered relation, the one named in `[cong "R"]`, or
  another relation, which may be registered later) while the hypotheses `H` are assumed. A
  premise that relates an argument to itself, such as `S y y` on a frozen argument, is a
  condition, whatever `S` is. A relation that is neither registered nor named is read from the
  shape of the premise: of the arguments of its head, exactly one is `tᵢ z` and exactly one,
  after it, is `uᵢ z`. So `S u t` is a condition. With `⋀z` the argument is a function,
  and the rewriting relates its values; without `⋀z` and `H`, the rewriting is `S tᵢ uᵢ`. The new
  variable `uᵢ` is *the result of the rewriting*. A premise `x = x'` rewrites `x` by `≡`.
- No rewriting: `uᵢ` is `tᵢ`, and the argument is *frozen*. Wherever the simplifier uses this rule,
  it does not visit the argument. Write `G = G'` to have a subscript simplified.

An *ordinary congruence rule* has `≡` as its conclusion relation and as the relation of every
rewriting; it is the congruence rule of Isabelle without this package, with the same shape and use.
Any other congruence rule is an *extended congruence rule* (*extended rule* for short). It must
satisfy these restrictions:

1. Each argument has at most one rewriting. Its result occurs only in that rewriting, at its place
   on the right side of the conclusion, and in hypotheses of later rewritings.
2. No condition and no relation mentions the result of a rewriting: conditions are proved and
   relations compared before any argument is visited. So `mults_cong` writes `eqs G x x'`, not
   `eqs G' x x'`.
3. Every variable of a condition or a relation occurs in the left side or in the conclusion
   relation; the relation of the position determines the latter
   ([Variables that the left side lacks](#variables-that-the-left-side-lacks)).
4. A hypothesis mentions only variables of the left side and results of rewritings written before
   it.
5. The relation of a rewriting does not mention the rewriting's own `⋀` variables.

`tᵢ` need not be a variable. In `carr G = S' ⟹ eqs G x x' ⟹ (x ∈ carr G) = (x' ∈ S')`, the
argument `carr G` is rewritten by `≡` as a whole, which simplifies the subscript inside it.

For an equivalence relation `R`, declare its own congruence rule, such as `eqs_cong`, unless HOL
has derived it from `equivp` with `[simplifier_relation]`. This rule lets the simplifier rewrite
both sides of `l R r` by `R`. For a non-symmetric preorder the rule does not hold: replacing both
arguments by related terms need not preserve the truth of the statement.

In either case, declare a rule for each predicate or operation that respects `R`, such as the
rule of `∈` above or `mults_cong`. These rules can put arguments at `R` even when `R` has no
congruence rule of its own.

A rule that holds for every relation is declared for each relation pattern. For `If`:

```isabelle
lemma if_eqs: "b = b' ⟹ (b' ⟹ eqs G x x') ⟹ (¬ b' ⟹ eqs G y y') ⟹
    eqs G (if b then x else y) (if b' then x' else y')"
declare if_eqs [cong "eqs G"]
```

At a position of `eqs K`, or of a relation that an entailment rule derives from `eqs K`, the `then`
branch is now simplified assuming `b'`, the `else` branch assuming `¬ b'`. At a position of `≡`, HOL's
`if_weak_cong` applies as before.

## The attribute `cong`

Use `[cong]` for an ordinary congruence rule and `[cong "R"]` for an extended one. If the
conclusion states `R`, name that relation. If the conclusion is an equality, name the relation
of any rewriting other than an equality. For `eqs_cong`, write `[cong "eqs G"]`, not
`[cong "(=)"]` for the premise `G = G'`. The third and fourth rows below show where `[cong]`
and `[cong "(=)"]` differ.

| Written | Theorem | Result |
|---|---|---|
| `[cong]` | ordinary congruence rule | declared, as without this package |
| `[cong]` | extended rule | error: declare it with `[cong "R"]` |
| `[cong]` | rule that concludes an equality, none of its relations other than `≡` registered | declared as an ordinary rule, as without this package |
| `[cong "(=)"]` | the same | error: declare it with `[cong "R"]` |
| `[cong]` | reflexivity theorem | error: register its relation with `[cong "R"]` |
| `[cong "R"]` | reflexivity theorem `R x x` | `R` registered |
| `[cong "R"]` | rule that concludes a statement of `R` | checked and declared |
| `[cong "R"]` | rule that concludes an equality, `R` the relation of one of its rewritings | checked and declared |
| `[cong "R"]` | rule that concludes an equality, `R` the relation of none of its rewritings | error |
| `[cong "R"]` | conclusion neither a statement of `R` nor an equality | error |
| `[cong "W"]` | entailment rule `conds ⟹ R x y ⟹ W x y` | declared as by `[cong entailment "W"]` |

Where `R`, or another relation of the rule, is not registered yet, the rule is read as if it
were registered, checked and declared, with a warning for each such relation; it is used once
they are registered.

`[cong del]` and `[cong del "R"]` work row by row the same way, with deleting in place of
declaring; on a reflexivity theorem they are errors. A rule of the third row that `[cong]` has
declared is deleted by `[cong del]` only, and only while none of its relations is registered.
Once a relation is registered, the modifiers `simp cong:`, `cong add:` and `cong del:` read the
relations from the theorem and take ordinary and extended rules alike.

Errors and warnings arise only where the user writes the declaration. A copy that a locale, an
interpretation or a bundle replays, and that fails a check, is left out without a message. This is
why an extended rule carries its relation: where an interpretation turns a locale's relation into
`=`, the copy of a rule like `mults_cong` reads as an ordinary congruence rule, and the relation
written in the attribute lets the replay leave it out.

## Rewrite rules of relations

Once `R` is registered, a theorem `conditions ⟹ l R r` can give a rewrite rule of `R` through
`[simp]`, `simp add:` or a premise that the simplifier assumes. In HOL it also gives the ordinary
simp rule `l R r ≡ True`, with the same conditions. Pure alone has no such companion rule.

- Its conditions are proved by the *prover*, the function with which the simplifier proves the
  conditions of rewrite rules (for `simp` and `auto`, the subgoaler with the solvers of the
  simpset).
- A variable of `R` that `l` lacks is determined by the relation of the position where the rule is
  used, also through an entailment rule: see
  [Variables that the left side lacks](#variables-that-the-left-side-lacks). With `modeq x y m`
  registered as `λx y. modeq x y m` (congruence modulo `m`), the rule
  `7 < n ⟹ modeq (fw a) (gw a) n` rewrites `fw a` to `gw a` at a position of modulus 10, and not at
  one of modulus 5.
- There is no relation rewrite rule if `l` is a schematic variable or if `r` has a variable
  absent from `l`, the conditions and `R`. The prover can instantiate a variable of `r` that
  occurs in a condition. Nor is there one if `l` and `r` are equal.
- Permutative rules are used for ordered rewriting, as rules of `≡`.
- A simpset takes no rule that one of its own conditions gives already, such as those of
  `l R r ⟹ l R r` (`generic_mksimps`, "Rules that a simpset leaves out"). `simp flip:` tests the
  turned rules.
- In HOL, the parts of `a R b ∧ c R d`, and of `∀` and `⟶`, become rules too. A bounded
  `∀x∈S. l R r` gives only the ordinary rule `x ∈ S ⟹ l R r ≡ True`. It gives no rule of `R` as a
  premise, and as a `[simp]` theorem only if it is declared before the registration (next item).
- In HOL, registration recovers earlier `[simp]` statements from their companion rules by turning
  `l R r ≡ True` back into `l R r`. This does not happen in Pure alone or across a theory merge:
  a `[simp]` theorem from one parent and the registration from another are not combined.
  Nor does it work for `⟶` as a relation, since HOL takes `A ⟶ B` apart into
  `A ⟹ B ≡ True`. For a theorem with outer `⋀`-parameters, `simp del` after the registration does
  not find the rule (the variables are numbered differently).
- `print_simpset` lists the rules of relations under "rules of relations:", not under
  "simplification rules:".

The features of `generic_mksimps` that take simp rules by a pattern (its README, "Simp rules by a
pattern") see the rules of relations too, in the same lists as the others. Of the two rules that a
theorem `a R b` gives in HOL, the rule of `R` and `a R b ≡ True`, a pattern selects:

| pattern | selects |
|---|---|
| `a` | every rule that rewrites `a`, those of relations among them |
| `a R b`, `A ⟹ a R b` | both |
| `(a R b) = True` | `a R b ≡ True` only |
| `a = b`, `a = _` | rules of `≡` only |

So `declare [[simp del: "a R b"]]` does what `declare th [simp del]` does for the theorem `th` of `a R b`.
With `[[simp del: "a"]]` the rule `a R b ≡ True` stays, and a later registration of `R` makes the
deleted rule from it again. After conditions, `(a R b) = _` is read as `a R b`.

`simp flip: th` turns the rules of `th` round. For each statement `l R r` in `th`, it removes the
rules of that statement and adds those of `r R l`, made with the symmetry rule of `R`; the
conditions of the symmetry rule become conditions of the new rule.

- If the turned statement cannot be a relation rewrite rule, HOL still adds `r R l ≡ True`.
- Equations are turned as without this package.
- If `R` has no symmetry rule, `simp flip:` is an error.
- In HOL the flip removes `l R r ≡ True` too. The original statement no longer proves a goal
  `l R r` directly. The relation's own congruence rule can still let `simp` rewrite `r` to `l`
  and close the goal by reflexivity.

An assumed statement `l R r` whose direction the simpset's `reorient` function rejects is turned
round by the symmetry rule of `R`, if there is one. These are the cases in which an assumed
equation is turned round: `l` a constant while `r` is not, `l` occurring in `r` or in a condition,
and so on. The turned statement is used only if `reorient` accepts it. In HOL the companion rule
`l R r ≡ True` is kept. The turned rule may make a cycle with a declared rule of the opposite
direction, which does not end by itself; see [Loops](#loops). A `[simp]` rule is never turned round
automatically.

## Entailments between relations

A relation `S` *entails* a relation `W` when `S x y ⟹ W x y`. Then a rule of `S` can rewrite at a
position of `W`. Where `W` is available as the relation of a position, a step of `≡` is also a
step of `W`, by reflexivity. The simplifier does not use any other relation to rewrite at `≡`.

An *entailment rule* `conditions ⟹ S x y ⟹ W x y`, for example
`subgrp H G ⟹ eqs H x y ⟹ eqs G x y`, is declared with `[cong entailment]` and deleted with
`[cong entailment del]`.

- `S x y` is the last premise. `x` and `y` are distinct variables, and the conditions do not
  mention them.
- Every variable of the conditions occurs in `S` or `W`.
- `W` is read among the registered relations, unless `[cong entailment "λx y. …"]` names it.
- `S` and `W` must be distinct higher-order patterns. Neither may have a schematic variable as
  its head. No entailment rule concludes `≡`.
- An invalid rule is an error where it is written. A replayed copy that fails a check is omitted
  silently. The checks are repeated after normalization: a rule that fails only then is also
  omitted silently, even at its original declaration.

The *engine*, the structure `Cong_Entailment`, keeps the registered relations and the entailment
rules. Of the paths it finds from one relation to another, it returns those with the fewest
conditional rules and, among these, the fewest steps. The simplifier tries to prove the conditions
on these paths. If all fail, it does not try a more expensive path. For example, a direct rule
with an unprovable condition can hide a two-step path with two provable conditions.

The simplifier asks about two relations as they are written and with their parameters simplified.
Each question has its own cheapest paths, and one proved path of either is enough. The relations
that the entailment rules of a path give are not simplified. With an entailment rule
`down (Suc k) x y ⟹ same k x y`, `same 3` is concluded from `down (Suc 3)`: a rule of `down (Suc 3)`
is used at a position of `same 3`, one of `down 4` is not. Nor is a longer path found through a
relation that its next rule matches only after simplification; declare the composed rule then.

An entailment that holds only for some `x` and `y`, for example on a carrier, cannot be used.
The configuration option `cong_entailment_trace` prints what the engine stores, what it is asked, and
which premise relations it finds for the relation of a position (see the next section).

### Variables that the left side lacks

The relation of a rewrite rule, or the conclusion relation of an extended congruence rule, can have
variables or type variables that the left side lacks. For example, the left side of `step` does not
show `k`:

```isabelle
lemma weaken [cong entailment]: "down k x y ⟹ same k x y"
lemma step [simp]: "down k (Suc 0) 0"
```

At a position of relation `N`, such variables are determined as follows:

1. The rule's relation is matched against `N`. At a position of `down n`, `step` is used with `k = n`.
2. If this match fails, the rule's relation is matched against the premise relation of each
   entailment rule that concludes `N`. At a position of `same n`, `weaken` concludes `same n` from
   `down n`, so `step` is used with `k = n` there too.

Step 2 can give several *instances* of the rule. An instance from an entailment rule without
conditions comes before one from an entailment rule with conditions; otherwise the one from the later
declared entailment rule comes first. Declaring an entailment rule again does not change its place;
delete it first, with `[cong entailment del]`.

- Of a rewrite rule, the first instance is used whose conditions, and those of the entailment, are
  proved.
- Of an extended congruence rule, each instance is a candidate (see
  [Which rule is chosen](#which-rule-is-chosen)).

This has limits:

- Only one entailment rule is used, not a path of several. With entailment rules from `a` to `b` and
  from `b` to `c`, declare the one from `a` to `c` too.
- `N` must determine the whole premise relation. With `subgrp H G ⟹ ru1 H x y ⟹ ru2 G x y`, a rule
  of `ru1 ?H` is not used at `ru2 K`: nothing tells `H`.
- The match takes the relations as they are written. Only entailment rules are kept with their
  parameters simplified. The relation of a position is as the congruence rule above it states it. So
  write parameters as the simplifier leaves them, in the relation of a rule and in the relations of a
  congruence rule's rewritings.
  - With an entailment rule `down k 1 x y ⟹ same k x y`, a rule of `down k (Suc 0)` is used at
    `same n`, one of `down k 1` is not.
  - A congruence rule with the rewriting `same (k + 1) x x'` puts its argument at `same (n + 1)`,
    where a rule of `same (Suc k)` is not used. With `same (Suc k) x x'` in the congruence rule it is.
  - A parameter that the left side shows has its value from the term. The rule is used only if the
    relation matched has this value in the same writing.

Two other forms of the rule do not need this match:

- `step[where k = n]` fixes the parameter. The rule is used wherever `down n` entails the relation of
  the position, through any number of entailment rules
  ([Entailments between relations](#entailments-between-relations) says how the two are compared).
  Where a congruence rule changes the parameter, as under binders, each depth needs its own `where`.
- `weaken[OF step]` is a rule of `same k` itself, used at every position of `same`, whatever its
  parameter. This does not help in the second case above: `H` then occurs only in the condition.

## At a node

A *node* is a position with its subterm. At a node `f a₁ … aₙ` of relation `N`, the simplifier
uses at most one extended rule of `f` at a time. It can choose again as the arguments change.
After simplifying the arguments it rewrites the node with rules whose relation entails `N`.

### Which rule is chosen

A rule is a *candidate* when its left side matches the term and its conclusion relation *reaches*
`N`. That is, the conclusion relation is `≡`, has the same normal form as `N`, or has a path to
`N` whose conditions the simplifier can prove. Matching is one way: it never instantiates the
term's own schematic variables. A rule can give several candidates: its instances at `N`
([Variables that the left side lacks](#variables-that-the-left-side-lacks)). A candidate is *usable*
when its conditions are proved, and so are the conditions of the reflexivity theorems and
transitivity rules of the relations of its rewritings.

For this comparison, the simplifier takes the transitive closure of the proved entailments among
`N` and the candidates' conclusion relations that reach `N`. Thus if `A` entails `B` and `B`
entails `C`, it counts `A` as entailing `C` even if the direct check failed. Of the usable
candidates, the simplifier

1. leaves out each one whose conclusion relation entails that of another usable candidate but
   not conversely;
2. of the rest, leaves out each one whose left side is less specific than another's (a left side
   is more specific than another when it is an instance of it and not the other way round; types
   count);
3. takes the last declared of what remains, and of several instances of one rule the first.

So with a rule for `mults ?G x y`, then one for `mults K x y`, then another for `mults ?G x y`, the
term `mults K a b` gets the rule for `K`, and `mults H a b` gets the last one. If a later rule needs
`group G` and an earlier one with the same left side needs `monoid G`, then where only `monoid G`
holds, the earlier one is chosen.

Relations are compared in *normal form*: with their parameters simplified at `≡`. At
`mults (fst (K, H)) a b` of relation `eqs K`, the conclusion relation of `mults_cong` is
`eqs (fst (K, H))`, whose normal form is `eqs K`.

The chosen rule puts each argument at the relation of its rewriting, with the rewriting's `⋀`
variables fixed and its hypotheses assumed. The bodies of `λ`, the function part of an
application, both sides of `⟹`, and the parameters of a relation are at `≡`.

If no rule is chosen, the node is simplified as without this package: by a congruence procedure,
else by the ordinary congruence rule of `f`, else with every argument at `≡`. Ordinary congruence
rules take no part in the choice. An extended rule that can be chosen is chosen whether it was
declared before or after the ordinary congruence rule of `f`: `simp cong:` with an ordinary rule
does not stop it, `cong del:` on the extended rule does.

Then the node is rewritten with the rules of `≡`, the simprocs, and the rules of relations that
entail `N`, in the order used without this package. Rules of relations are never used at `≡`.
Simprocs and congruence procedures make steps of `≡` only. After a step, the new term is
simplified at `N` again, with a new choice. Each step counts as one step of `Simp_Steps`, the step
counter of the feature `generic_mksimps`, so its bound on the number of steps applies too.

The bound of `generic_mksimps` on the work of the simplifier (`Simp_Visits`) applies as well; the
README there says what counts, under "A bound on the work of the simplifier". Two more things count
here, each by its size, the number of its constants, variables and abstractions:

- a condition, each time the simplifier tries to prove it by the steps under
  [Conditions](#conditions), and again if the prover tries it, since that is a call of the simplifier;
- a relation, when its reflexivity theorem and transitivity rule are looked up, again when its normal
  form is made, and when it is looked up as the premise relation of an entailment rule that concludes
  the relation of a position ([Variables that the left side lacks](#variables-that-the-left-side-lacks)).

An answer that is reused does not count. A rewriting of an extended rule is no call, unlike a
premise of an ordinary congruence rule: its argument is simplified within the call at hand, so its
size counts once, however deep extended rules nest.

Besides what that README lists under "What is not bounded", three things can still take long here:
bringing a condition or a relation into beta normal form, a condition solver, and the search for the
paths of entailment rules between two relations.

What the chosen rule needs (its conditions, the reflexivity and transitivity of the relations of
its rewritings, the entailment from its conclusion relation to `N`) is proved before any argument
is visited, and what a rewrite step needs is proved before the step. So putting the new term
together never fails, and nothing is undone: there is no backtracking.

### Loops

The option `simp_loop_detection` of `generic_mksimps` (its README, "Loop detection") says what the
simplifier does where its rewriting repeats itself: nothing (`"none"`, the default), leave the loop and
go on (`"skip"`), or raise the exception `LOOP` (`"error"`).

Suppose a rule rewrites `t`. While simplifying the result in this call, the simplifier detects a loop if
it is about to make the same step at `t` again, under the same simpset and with no λ entered since, and
no simproc and no congruence procedure has given a rule since it began to look for the rule of the
earlier step. The check compares terms after η-contraction, names of bound variables included, and does
not count β-reduction as a step. Three more things have to be the same here:

- The relation of the position. Rewriting a term at `eqs G` and then at `≡` does not by itself make a
  loop.
- What is known of the subterms. A subterm simplified under a premise of a congruence rule may count as
  simplified where that premise is not assumed, so the second round can end where the first went on.
- What the simplifier has kept of this simplification for reuse: proved conditions, entailments between
  relations, the rule chosen at a node. With more of these, the next round can go another way. So a loop
  in which something new was kept is detected one round later. A loop is not detected if every round
  chooses the rules of two nodes whose read arguments (see [The walk order](#the-walk-order)) differ only
  in the names of bound variables: each choice replaces the other.

What the README of `generic_mksimps` assumes there of the functions given to the simplifier is assumed
of condition solvers too.

With `"skip"`:

- At one position, the simplifier leaves the least term of the cycle in the simpset's term order.
  It warns at most once per call if the caller's context is visible. The warning lists the steps
  at that position, not the rewrites of their subterms. With tracing on, each detection is traced.
- If the term recurs inside its own result, simplification fails with an error. In a run bounded
  by `Simp_Steps.limited` or `Simp_Visits.limited`, the result is `NONE`.

A term that keeps growing need never repeat. The check also does not compare steps across separate
calls, for example one made to prove a condition and the call that asked for it.

With `"skip"`, a later rewrite can move a term left in a cycle to a position with a different
relation. The simplifier can then rewrite it there. One exception: a term left while proving a
premise of an ordinary congruence rule can come back from that separate call as already simplified.
A second `simp` may then do more.

### The walk order

The simplifier may visit a rule's rewritings in an order other than the written one.

- First come the rewritings of the arguments that the rule *reads*, with every rewriting whose
  result one of their hypotheses mentions, and so on. An argument is read when, at its place, the
  left side has something other than a variable, or a variable that occurs again in the left side
  or occurs in a condition or a relation of the rule.
- The other rewritings follow.
- Within each of the two groups, a rewriting whose hypothesis mentions the result of another comes
  after it. One whose hypothesis mentions the value of another's argument before its rewriting
  comes after it too, unless this makes a cycle. Otherwise the written order holds.

The order is computed at the declaration, which warns when it differs from the written order and
prints the rule as it is used. For `mults_cong` written with its premises for `y`, `G`, `x`:

```
The simplifier uses this congruence rule with its premises in another order:
⟦G = G'; eqs G y y'; eqs G x x'⟧ ⟹ eqs G (mults G x y) (mults G' x' y')
```

Writing the rule as printed removes the warning. Visiting the read arguments first avoids work
on arguments that a different rule might freeze. If an argument read by **any** rule under
consideration changes, the simplifier chooses again. Even ordinary descent can make an extended
rule applicable.

Choosing again need not mean starting again. If the same rule wins, the simplifier can continue
with the remaining arguments. A new start may require another visit to an argument. At this
node the simplifier never starts again from a term it has already started from. This restriction
is separate from [loop detection](#loops).

At `mults (fst (K, H)) (mults K a (ones K)) b` of relation `eqs K`, `mults_cong` first rewrites the
subscript to `K`, is chosen again, and starts anew on the new term. The new term at the node is
`mults K a b`, and each factor is visited once.

### Frozen arguments

A rule that freezes arguments is declared with a warning. For `mults_cong` without `G = G'`:

```
This congruence rule does not rewrite the argument G, so the simplifier leaves G unchanged wherever it uses this rule:
⟦eqs G x x'; eqs G y y'⟧ ⟹ eqs G (mults G x y) (mults G x' y')
```

With this rule, `mults (fst (K, H)) (mults K a (ones K)) b` at `eqs K` becomes
`mults (fst (K, H)) a b`.

- A more specific rule is chosen even if it rewrites fewer arguments than a general one; the
  arguments it does not rewrite are frozen.
- Freezing holds where the rule that freezes is chosen. When a step moves the subterm to a position
  where another rule or none is chosen, for example to a position of `≡`, the argument is
  simplified there.

### The order of declaration

The extended rules of a head are kept in the order of declaration.

- A declaration puts the rule last, even if it is present already. This holds for declarations by
  a locale, an interpretation, a bundle, `simp cong:` and ML.
- `[cong del "R"]` and `cong del:` remove it.
- `imports A B` keeps A's order and counts the rules that only B has as declared after all of A's,
  as for `[trans]` and named theorems. (For ordinary congruence rules, the first parent's rule of a
  head wins.)
- In a locale, its own rules count as declared after equally specific rules of the theory, since
  entering the locale replays them.
- `simp only:` keeps the extended rules, in their order.
- `print_simpset` lists them under "extended congruences:", for each head the last declared first,
  and the condition solvers under "condition solvers:".

## Conditions

The simpset has a table of *condition solvers*. It is empty by default and is set up in ML. Each
condition solver has a name, a priority, a function `accepts`, which tells by the context and the
shape of a condition whether the solver takes it, and an optional function `solve`.

The following procedure applies to conditions of extended congruence rules, entailment rules,
reflexivity theorems and transitivity rules:

1. For `⋀x y. A x y ⟹ B x y` (or `⋀x y. A y x ⟹ B y x`), the simplifier first checks whether
   `A` entails `B`, provided each is a registered relation or `≡` and neither mentions `x` or `y`.
   If paths are found, for the relations as written or with their parameters simplified, but their
   conditions cannot be proved, the check fails without trying another method. If no path is found,
   the next step is tried.
2. The first condition solver that accepts it (by decreasing priority, then by name) proves it, by
   its `solve`, or by the prover if it has none. `solve` gets the condition and gives a theorem
   that states it, or `NONE`; a theorem that states something else is not used. If `solve` fails,
   so does the condition. The premises of the theorem that `solve` gives are proved as conditions in
   turn; so `solve` may do one step only: for `a ⊗ b ∈ carrier G`, one closure rule, leaving
   `a ∈ carrier G` and `b ∈ carrier G`.
3. If no condition solver accepts it, the simplifier tries one rewrite at the root of the
   statement at `≡`, including simprocs, then tries to close the result with the safe solvers.
   It strips the object logic's judgment for this rewrite; in Pure alone it uses the whole
   proposition. It recursively proves the conditions of a conditional rewrite only if each is
   strictly smaller than the original condition after βη-contraction. If this method fails,
   the prover tries the original condition.

In the ordinary simplification of a term, the conditions of rewrite rules and the premises of
ordinary congruence rules go directly to the prover.

Within one simplification, the simplifier reuses answers to these condition checks under the
same assumptions at the same simplification depth. A failed check can be tried again under
different assumptions. Merging two simpsets keeps the condition solvers of both; of two with
one name, the second simpset's.

The option `simp_conditions_once` of `generic_mksimps` (its README, "Conditions that are proved once")
does not apply to these checks themselves, but to the conditions that come up when the prover
simplifies. So a rule whose condition leads back to the same rule by way of the prover ends at once. If
it leads back through entailment rules or condition solvers alone, `simp_depth_limit` ends it. The
option assumes of condition solvers what it assumes of simprocs: one with a state needs it off.

A condition solver that accepts the conditions `mmon G`, for a predicate `mmon :: mstr ⇒ bool`,
and leaves them to the prover:

```ML
setup ‹
  Simplifier.map_theory_simpset
    (Raw_Simplifier.add_condition_solver ("My_Theory.mmon",
      {priority = 0,
       accepts = fn _ => fn t =>
        (case t of \<^Const_>‹Trueprop for ‹\<^Const_>‹mmon for _››› => true | _ => false),
       solve = NONE}))
›
```

## Costs and limits

- **One rule at a time.** If two rules of `f` rewrite different arguments or give an argument
  different hypotheses, the simplifier does not combine them. It gives no warning if a rule is
  never chosen.
  Which rule is chosen depends on the order of declaration, and so on the order of imports,
  locales and bundles. Write one rule that does both:
  - Where the conditions and hypotheses of one rule do not mention the other's argument, the rule
    that rewrites both arguments follows from the two by transitivity.
  - In an object logic with excluded middle, such as HOL, the rule with both hypotheses follows
    from the two by cases on the first hypothesis, where the hypotheses do not mention the
    rewriting's own `⋀` variables.
  - Not repairable this way: two rules that rewrite two arguments in opposite orders (the shapes of
    HOL's `conj_cong` and `rev_conj_cong`; without this package they cannot be used together
    either); or two rules whose conclusion relations do not entail each other, where `f` does not
    respect the relation of the position.
- **Parameters fixed by the position.** At modulus 5 the simplifier tries the `modeq` rule above
  with `n = 5`, so `7 < n` fails. It does not try `n = 10`, even though congruence modulo 10
  entails congruence modulo 5: where the rule's relation matches that of the position, no entailment
  rule is asked for other values.
- **Rules must be complete.** What the chosen rule does not rewrite is frozen there. If the
  conclusion relation of one usable candidate entails that of another but not conversely, the
  first is left out even if it rewrites more arguments or gives more hypotheses.
- **Rules of stronger relations.** An extended rule of `S` is used at a position of a weaker relation
  `W` too, where an entailment leads from `S` to `W`. It then takes the node like any chosen rule: an
  argument that it freezes is not simplified there, although the simplifier would visit it without
  this rule. Of several usable instances of the rule whose relations do not entail each other, the
  first is used, so another entailment rule into `W` can change the result. To decide it yourself,
  declare a rule that concludes `W`: where it is usable it is chosen, unless `W` entails `S` as well.
- **Left sides as simplified.** If a rule's own rewriting changes an argument that its left side
  reads, so that the left side no longer matches, the node goes on as the simplifier would on the
  changed term, without that rule. Write left sides as the terms look after simplification.
- **Nodes that a second `simp` may improve.** If a hypothesis mentions the value that an argument
  has before its rewriting, and the hypothesis is assumed before or while that argument is
  rewritten (for example a hypothesis of the argument's own rewriting), or if rules change a term
  back and forth, the node counts as fully simplified only under the present assumptions. A
  rewrite that needs a hypothesis about the new value may have to wait for another visit under
  different assumptions or another `simp`. Rewriting an argument before assuming a hypothesis
  about it normally lets the rule start again with the new value. An earlier rewriting under a
  hypothesis about a value that has since changed can prevent that restart.
- **Recursive equations.** A rule that enters the branches of `If` or `case` can keep unfolding
  a recursive simp equation, as declaring `if_cong` can. This holds at the positions of weaker
  relations too. See [Loops](#loops) for what is detected.
- **Time.** The simplifier checks the conditions of the chosen rule even when nothing below
  changes. It may also check conditions of candidates that it does not choose. Within a call,
  applications of the same rule at the same types share the type instantiation. A
  membership condition left to the prover costs much more than a condition solver that does one
  step. Parameters of relations are simplified in order to choose, where the relations as written do
  not decide. A rewrite rule with several instances proves its conditions once for each instance in
  which they differ. Hypotheses that mention whole nested subterms make the time grow at least
  quadratically with the depth, as without this package. At every occurrence of a head that has an extended rule concluding `≡` (such as `eqs`,
  or `∈` above), the simplifier makes a choice, also at positions of `≡`. Without relations and
  extended rules, a call costs a small constant more.
- **Not done.** Relations that are reflexive or transitive only under conditions on the related
  terms, such as HOL-Algebra's `equivalence`; extended congruence rules with variables determined
  only by conditions; simprocs that make steps of a relation; rewriting the body of a `λ` by a
  relation on functions, or the sides of `⟹` by a relation on propositions; backtracking; a
  message for a rule that other rules always hide; using the symmetry rule to close goals, in
  entailments, or on `[simp]` rules.

## The ML interface

### Reusing the premises of a subgoal

When several subgoals have the same premises but different conclusions, a tool can simplify the
premises once and reuse the resulting context. The subgoals here have no outer `⋀` parameters.
Pass all premises of the implication in order, leaving a conclusion that is not an implication.

```ML
val Simplifier.asm_full_simp_premises: Proof.context -> cterm list -> thm * Proof.context option
val Simplifier.simp_tac_prover: Proof.context -> Proof.context -> thm -> thm option
val Raw_Simplifier.rewrite_premises: (Proof.context -> thm -> thm option) -> Proof.context ->
  cterm list -> thm * Proof.context option
```

`Simplifier.asm_full_simp_premises ctxt prems` calls `Raw_Simplifier.rewrite_premises` with
`Simplifier.simp_tac_prover ctxt`, the prover used by the simplification tactics. It rewrites
`prems ⟹ PROP ?X` in mode `(true, true, true)`, with `?X` fresh. The result is a pair:

- An equation `(prems ⟹ PROP ?X) ≡ R`. The premises are not hypotheses of this equation.
  Instantiate `?X` with each conclusion.
- `SOME ctxt'` if `R` is `prems' ⟹ PROP ?X` and `prems'` are the premises under which the
  simplifier last visited `?X`. The context has those premises as the simplifier assumes them;
  premises with schematic variables remain in the implication but are not assumed. Otherwise,
  including when `prems` is empty, the second component is `NONE`. In that case simplify the
  whole subgoal instead.

To use the same mode and prover as `asm_full_simp_tac`, rewrite each conclusion `c` by

```ML
Raw_Simplifier.rewrite_cterm (true, true, true) (Simplifier.simp_tac_prover ctxt) ctxt' c
```

`Simplifier.asm_full_rewrite` uses the unsafe solvers in the opposite order. Use `ctxt'` for a
fresh call of `rewrite_cterm` or a tactic that makes one, one call at a time in one thread. It
has the original simplification depth, body mode and visibility. Keep the assumptions, simpset
and simplifier options intact. Changing solvers, the subgoaler or loopers is allowed but can
change the result. When applying a theorem proved in `ctxt'` to a subgoal, discharge any
hypotheses it uses from the simplified premises.

This is not a replacement for simplifying the whole implication in every case. If the premises
are rewritten again, a single call may already have simplified the conclusion under earlier
premises. Also, rules on the implication see `PROP ?X` instead of the real conclusion. For
example, in HOL the returned context can assume `False` without closing the subgoal. For a
worked ML example see `tests/hol/Extended_Cong_Test_Rewrite_Premises.thy` in the source repository.

### Reading and declaring rules

```ML
datatype Simplifier.cong_reading =
    Ordinary
  | Reflexivity of term
  | Extended of ext_cong
  | Refused of string
val Simplifier.read_cong: Proof.context -> term option -> thm -> cong_reading
val Simplifier.read_cong_relation: Proof.context -> string -> term
val Simplifier.cong_named: term -> attribute
val Simplifier.relation_texts: Proof.context -> thm -> term list -> string list * string
val Simplifier.add_extended_cong: term option -> thm -> Context.generic -> Context.generic option
val Simplifier.del_extended_cong: term option -> thm -> Context.generic -> Context.generic
val Simplifier.covers_extended_cong: Proof.context -> term option -> thm -> thm -> bool
datatype Simplifier.rule_kind =
    Transitivity_Rule of term
  | Symmetry_Rule of term
  | Reflexivity_Rule of term * {transitivity: bool}
  | Extended_Rule of term * {unregistered: term list}
  | Entailment_Rule of term * {registered: bool}
  | Ordinary_Rule
  | Other_Theorem
val Simplifier.rule_kind: Proof.context -> thm -> rule_kind
```

- `read_cong ctxt opt_R th` reads `th` as a congruence rule, under the relation `opt_R`, or with the
  relations read from `th` if `opt_R` is `NONE`; `NONE` reads `th` as `cong:` does, so a rule of
  the third row of the table in "The attribute `cong`" is `Ordinary`. `SOME R` names `R` even
  if it is not registered yet. Give `R` as written in `[cong "R"]` (as `rule_kind` gives it) or
  in kernel form (of type `'a ⇒ 'a ⇒ prop`, its parameters schematic). `read_cong` checks the
  congruence-rule reading, not the attribute's separate test for entailment rules or all the
  checks for registering a relation. Its result is one of:
  - `Ordinary`: `th` is read neither as an extended rule nor as a reflexivity theorem; it is not
    checked as a congruence rule.
  - `Reflexivity R`: a reflexivity theorem, with its relation in the kernel's form.
  - `Extended`: a checked extended rule.
  - `Refused`: a refusal, with its message.
- `read_cong_relation ctxt text` reads `text` as `[cong "text"]` reads its relation, and gives it
  in the form that `read_cong` takes. A text that does not read is an `ERROR`. To check the
  congruence-rule reading with that text, use
  `read_cong ctxt (SOME (read_cong_relation ctxt text)) th`.
- `cong_named R` supplies the relation to the attribute as a term. `relation_texts ctxt th Rs`
  prints the relations `Rs` and the theorem `th` with consistent names for shared variables.
- `add_extended_cong opt_R th` declares the extended rule read from `th` as `read_cong` reads it,
  as the last of its head, with no error and no warning. `NONE` means that nothing changed: `th`
  is not an extended rule, or it fails a check. A rule of a relation not registered yet is kept,
  and used once the relation is registered. `del_extended_cong opt_R th` removes the extended
  rule read from `th`, and changes nothing otherwise.
- `covers_extended_cong ctxt opt_R general copy` compares the left sides, conclusion relations
  and rewritings of two extended rules, including the hypotheses of the rewritings. It does not
  compare conditions. A caller deciding whether to omit `copy` must check those separately.
  Both rules are read under `opt_R`, so a relation given must fit both.
- `rule_kind ctxt th` tells which declaration fits `th`, trying in this order: `[trans]`, `[sym]`,
  `[cong "R"]` on a reflexivity theorem, `[cong "R"]` on an extended rule, `[cong entailment]`,
  `[cong]`; otherwise `Other_Theorem`. Each relation given is as written in `[cong "R"]`: without
  the judgment, η-contracted (in HOL of type `'a ⇒ 'a ⇒ bool`).
  - Rules are read by their shape, whether their relations are registered or not. A relation that
    the registry does not read is found as the one pair of arguments of the head that are related:
    in a conclusion, two arguments that apply one constant or fixed variable to as many
    arguments; in a rewriting, the argument and, after it, the result of the rewriting, as
    declarations read it (see "Congruence rules"). So a monotonicity
    lemma `x ≤ y ⟹ f x ≤ f y` reads as an extended rule of `≤`, and a relation with three such
    arguments gives no reading. In an entailment, the related terms are two variables that are
    arguments of the head of the conclusion and of the head of the last premise; exactly one such
    pair must pass the checks of `[cong entailment "R"]`.
  - What the declaration lacks at this place comes with the answer:
    `Reflexivity_Rule (R, {transitivity = false})`: no fitting `[trans]` rule yet;
    `Extended_Rule (R, {unregistered})`: the relations of the rule that are not registered;
    `Entailment_Rule (W, {registered = false})`: the conclusion's relation is not registered (a
    premise's relation need not be).
  - `Ordinary_Rule` needs that `[cong]` accepts `th` and that `th` passes the checks of an
    extended rule's shape; so an equation such as `a + b = b + a` is `Other_Theorem`.

```ML
type Raw_Simplifier.condition_solver =
 {priority: int, accepts: Proof.context -> term -> bool,
  solve: (Proof.context -> cterm -> thm option) option}
val Raw_Simplifier.add_condition_solver: string * condition_solver -> Proof.context ->
  Proof.context
val Raw_Simplifier.del_condition_solver: string -> Proof.context -> Proof.context
val Raw_Simplifier.condition_accepted: Proof.context -> term -> bool
val Raw_Simplifier.prove_conditions: (Proof.context -> thm -> thm option) -> Proof.context ->
  thm -> thm option
val Raw_Simplifier.symmetry: Proof.context -> int -> cterm -> thm option
val Raw_Simplifier.transitivity: Proof.context -> int -> cterm -> thm option
exception Raw_Simplifier.NO_SYMMETRY of term * thm
val Raw_Simplifier.dest_extended: simpset ->
 {extended_congs: (cong_name * thm list) list,
  relation_simps: (Thm_Name.T * thm) list,
  condition_solvers: (string * {priority: int, has_solver: bool}) list}
val Calculation.get_trans_rules: Proof.context -> thm list
val Calculation.get_sym_rules: Proof.context -> thm list
val Cong_Entailment.has_relations: Proof.context -> bool
val Cong_Entailment.read_statement: Proof.context -> term -> (term * (term * term)) option
```

- The names of `Raw_Simplifier` are in `Simplifier` too.
- A condition solver added under an existing name replaces it. `accepts` gets the condition as a
  proposition. `condition_accepted ctxt P` tells whether some condition solver accepts `P`.
- `prove_conditions prover ctxt th` proves the premises of `th` as conditions; it gives `NONE`
  if one fails.
- `symmetry ctxt i V` is the symmetry rule that turning round uses for the relation instance `V`:
  `V x y ⟹ conds ⟹ V y x`, with `V` as given and the rule's own variables above the index `i`;
  `NONE` if no rule fits. `flip_simp` and `flip_simps` raise `NO_SYMMETRY` with the relation and
  the statement that cannot be turned round.
- `transitivity ctxt i V` is the transitivity rule that the simplifier uses for the relation
  instance `V`: `conds ⟹ V x y ⟹ V y z ⟹ V x z`, with `V` as given and the rule's own
  variables above the index `i`; `NONE` if no rule fits.
- `dest_extended` gives what this package adds to a simpset: the extended rules, the rules of
  relations (which are not among `dest_ss`'s `simps`), and the condition solvers. `dest_ss` keeps
  its type.
- `get_trans_rules` and `get_sym_rules` give the rules declared `[trans]` and `[sym]`.
- `has_relations` tells whether a relation other than `≡` is registered. `read_statement ctxt P`
  gives the instance of a registered relation pattern that the proposition `P` states, with its
  two related terms; it neither simplifies nor proves.

The signatures in `Pure/raw_simplifier.ML` and `Pure/cong_entailment.ML` describe the rest:

- the rules as read (`ext_cong`, `premise`) and the functions on them (`add_ext_cong`,
  `del_ext_cong`, `ext_covers`);
- the engine;
- `set_judgment`, `set_symmetry` and `set_transitivity`, through which `Pure/simplifier.ML` gives
  the simplifier the object logic's judgment and the lookup of symmetry and transitivity rules;
- `set_dest_eq_True`, the inverse of `set_mkeqTrue`'s function, which HOL sets in
  `HOL/Tools/simpdata.ML`, and `add_statement_rules`, with which a registration gives the
  statements declared `[simp]` before it their rules;
- `extended_cong_compare_choices`, `compared_choices` and `checked_finishes`, which are for tests,
  as is the structure `Simp_Stats` in `Pure/simp_stats.ML`.

`Pure/Concurrent/generation_cache.ML` is a cache that the engine uses.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/extended_cong/<m>`, where `<m>` is the last number of the package's version:
version `2026.0.1` was made from `Isabelle2026/extended_cong/1`.
