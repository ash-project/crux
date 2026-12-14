-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Apply
public import Elixir.Crux.Laws.RewriteRuleLawsTest
public import Erlang.program

/-!
`to_cnf/1` returns a term that `in_cnf?/1` accepts.

`to_cnf/1` returns `cnfOf`: De Morgan's chunk rerun until nothing changes, then
the negation and distribution chunk rerun until nothing changes (`Apply.lean`).
Each rerun stops at a pass that returns its input (`loop_fix`). Erlang's `==`
decides when to stop, which also equates integers with floats, but terms it
relates have the same shape, so they have the same measure (`equal_measure`),
and a pass that keeps the measure changes nothing.

A pass that returns its input leaves every node unchanged (`fix_T3`, `fix_T2`),
so no rule applies anywhere in it. De Morgan's fixed point negates no `and` or
`or` (`dem_fix_nnf`), and negation with distribution keeps it that way
(`nnf_pw`). With negation also fixed, a negation applies only to a variable,
and with distribution fixed, no `or` has an `and` beneath it. That is the shape
`in_cnf?/1`'s check accepts (`fix_check`, from `check_lit`, `check_not`,
`check_and` and `check_or`).
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Laws.Reference
open Elixir.Crux.Expression.RewriteRule
open Elixir.Crux.Expression

/-! ## Erlang's `==` sees only shape -/

theorem equal_atom_l {n : Nat} {a : Term} {s : String} (h : Term.equal (n + 1) (.atom s) a = true) :
    a = .atom s := by
  simp only [Term.equal] at h
  cases a <;> simp only [Term.Compare.equalStep, beq_iff_eq, reduceCtorEq] at h
  · rw [h]

theorem equal_atom_r {n : Nat} {a : Term} {s : String} (h : Term.equal (n + 1) a (.atom s) = true) :
    a = .atom s := by
  simp only [Term.equal] at h
  cases a <;> simp only [Term.Compare.equalStep, beq_iff_eq, reduceCtorEq] at h
  · rw [h]

theorem nesting_T3 (s : String) (l r : Term) :
    Term.nesting (T3 s l r) = max (Term.nesting l) (Term.nesting r) + 1 := by
  simp [Term.nesting, Term.nestingList]

theorem nesting_T2 (e : Term) : Term.nesting (T2 e) = Term.nesting e + 1 := by
  simp [Term.nesting, Term.nestingList]

theorem nesting_tuple_pos {y : Term} {xs : Array Term} (h : y = .tuple xs) : 1 ≤ Term.nesting y := by
  subst h; simp [Term.nesting]

/-- Equal to a binary operation is being that operation over equal operands. -/
theorem equal_T3 {n : Nat} {s : String} {l r x : Term} (hn : Term.nesting (T3 s l r) < n + 1)
    (h : Term.equal (n + 1) (T3 s l r) x = true) :
    ∃ l' r', x = T3 s l' r' ∧ Term.equal n l l' = true ∧ Term.equal n r r' = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [nesting_T3] at hn; omega⟩
  simp only [Term.equal] at h
  cases x with
  | tuple xs =>
    rcases xs with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩⟩ <;>
      simp only [Term.Compare.equalStep, Term.Compare.equalLists, Bool.and_eq_true, Bool.and_false, reduceCtorEq] at h
    rcases h with ⟨ha, hb, hc, -⟩
    have := equal_atom_l (n := m) ha
    subst this
    exact ⟨b, c, rfl, hb, hc⟩
  | _ => simp only [Term.Compare.equalStep, reduceCtorEq] at h

theorem equal_T3' {n : Nat} {s : String} {l' r' y : Term} (hn : Term.nesting y < n + 1)
    (h : Term.equal (n + 1) y (T3 s l' r') = true) :
    ∃ l r, y = T3 s l r ∧ Term.equal n l l' = true ∧ Term.equal n r r' = true := by
  simp only [Term.equal] at h
  cases y with
  | tuple ys =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := nesting_tuple_pos (y := .tuple ys) rfl; omega⟩
    rcases ys with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩⟩ <;>
      simp only [Term.Compare.equalStep, Term.Compare.equalLists, Bool.and_eq_true, Bool.and_false, reduceCtorEq] at h
    rcases h with ⟨ha, hb, hc, -⟩
    have := equal_atom_r (n := m) ha
    subst this
    exact ⟨b, c, rfl, hb, hc⟩
  | _ => simp only [Term.Compare.equalStep, reduceCtorEq] at h

theorem equal_T2 {n : Nat} {e x : Term} (hn : Term.nesting (T2 e) < n + 1)
    (h : Term.equal (n + 1) (T2 e) x = true) :
    ∃ e', x = T2 e' ∧ Term.equal n e e' = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [nesting_T2] at hn; omega⟩
  simp only [Term.equal] at h
  cases x with
  | tuple xs =>
    rcases xs with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩⟩ <;>
      simp only [Term.Compare.equalStep, Term.Compare.equalLists, Bool.and_eq_true, Bool.and_false, reduceCtorEq] at h
    rcases h with ⟨ha, hb, -⟩
    have := equal_atom_l (n := m) ha
    subst this
    exact ⟨b, rfl, hb⟩
  | _ => simp only [Term.Compare.equalStep, reduceCtorEq] at h

theorem equal_T2' {n : Nat} {e' y : Term} (hn : Term.nesting y < n + 1)
    (h : Term.equal (n + 1) y (T2 e') = true) :
    ∃ e, y = T2 e ∧ Term.equal n e e' = true := by
  simp only [Term.equal] at h
  cases y with
  | tuple ys =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := nesting_tuple_pos (y := .tuple ys) rfl; omega⟩
    rcases ys with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩⟩ <;>
      simp only [Term.Compare.equalStep, Term.Compare.equalLists, Bool.and_eq_true, Bool.and_false, reduceCtorEq] at h
    rcases h with ⟨ha, hb, -⟩
    have := equal_atom_r (n := m) ha
    subst this
    exact ⟨b, rfl, hb⟩
  | _ => simp only [Term.Compare.equalStep, reduceCtorEq] at h

/-- `x` is none of the expression operations. -/
def NotOp (x : Term) : Prop := (∀ l r, x ≠ T3 "and" l r) ∧ (∀ l r, x ≠ T3 "or" l r) ∧ (∀ e, x ≠ T2 e)

/-- A measure that sees only an expression's shape, not its variables. -/
structure Shape (μ : Term → Nat) : Prop where
  and_ : ∀ l r l' r', μ l = μ l' → μ r = μ r' → μ (T3 "and" l r) = μ (T3 "and" l' r')
  or_ : ∀ l r l' r', μ l = μ l' → μ r = μ r' → μ (T3 "or" l r) = μ (T3 "or" l' r')
  not_ : ∀ e e', μ e = μ e' → μ (T2 e) = μ (T2 e')
  leaf : ∀ x y, NotOp x → NotOp y → μ x = μ y

/-- Terms that Erlang's `==` relates have the same shape. -/
theorem equal_measure {μ : Term → Nat} (S : Shape μ) :
    ∀ n y x, Term.nesting y < n → Term.equal n y x = true → μ y = μ x := by
  intro n
  induction n with
  | zero => intro y x hy; omega
  | succ n ih =>
    intro y x hy he
    by_cases ha : ∃ l r, y = T3 "and" l r
    · obtain ⟨l, r, rfl⟩ := ha
      obtain ⟨l', r', rfl, hl, hr⟩ := equal_T3 hy he
      rw [nesting_T3] at hy
      exact S.and_ _ _ _ _ (ih _ _ (by omega) hl) (ih _ _ (by omega) hr)
    by_cases ho : ∃ l r, y = T3 "or" l r
    · obtain ⟨l, r, rfl⟩ := ho
      obtain ⟨l', r', rfl, hl, hr⟩ := equal_T3 hy he
      rw [nesting_T3] at hy
      exact S.or_ _ _ _ _ (ih _ _ (by omega) hl) (ih _ _ (by omega) hr)
    by_cases hn : ∃ e, y = T2 e
    · obtain ⟨e, rfl⟩ := hn
      obtain ⟨e', rfl, h⟩ := equal_T2 hy he
      rw [nesting_T2] at hy
      exact S.not_ _ _ (ih _ _ (by omega) h)
    refine S.leaf _ _ ⟨fun l r h => ha ⟨l, r, h⟩, fun l r h => ho ⟨l, r, h⟩, fun e h => hn ⟨e, h⟩⟩
      ⟨fun l r h => ?_, fun l r h => ?_, fun e h => ?_⟩
    · subst h; obtain ⟨a, b, h, -⟩ := equal_T3' hy he; exact ha ⟨a, b, h⟩
    · subst h; obtain ⟨a, b, h, -⟩ := equal_T3' hy he; exact ho ⟨a, b, h⟩
    · subst h; obtain ⟨a, h, -⟩ := equal_T2' hy he; exact hn ⟨a, h⟩

/-! ## `in_cnf?/1`'s check -/

attribute [local simp] Erlang.erlang.«is_tuple/1» Erlang.erlang.«tuple_size/1» Erlang.erlang.«element/2»
  Erlang.erlang.«==/2» Lynx.Except.andAlso Lynx.Except.orElse Erlang.erlang.«not/1» Erlang.erlang.«is_boolean/1»
  Erlang.erlang.«=:=/2»

set_option hygiene false in
/-- Closes a goal about the guard `is_literal(x)` for a term `x` that isn't an
operation (`h1`, `h2`, `h3`), splitting `x` by its shape. -/
macro "lit_tac" x:ident : tactic => `(tactic| (
  cases $x:ident with
  | tuple xs =>
    rcases xs with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩⟩
    · simp [Lynx.Except.guard, Lynx.Except.tryWith]
    · simp [Lynx.Except.guard, Lynx.Except.tryWith]
    · have hn : a ≠ .atom "not" := fun e => h3 b (by rw [e])
      simp [hn, Lynx.Except.guard, Lynx.Except.tryWith]
    · have ha : a ≠ .atom "and" := fun e => h1 b c (by rw [e])
      have ho : a ≠ .atom "or" := fun e => h2 b c (by rw [e])
      simp [ha, ho, Lynx.Except.guard, Lynx.Except.tryWith]
    · have e3 : (rest.length : Int) + 1 + 1 + 1 + 1 ≠ 3 := by omega
      have e2 : (rest.length : Int) + 1 + 1 + 1 + 1 ≠ 2 := by omega
      simp [e3, e2, Lynx.Except.guard, Lynx.Except.tryWith]
  | atom n =>
    by_cases h : n = "true" <;> by_cases h' : n = "false" <;> simp_all [Lynx.Except.guard, Lynx.Except.tryWith]
  | _ => simp [Lynx.Except.guard, Lynx.Except.tryWith]))

theorem check_lit (x lvl : Term) (h1 : ∀ l r, x ≠ T3 "and" l r) (h2 : ∀ l r, x ≠ T3 "or" l r)
    (h3 : ∀ e, x ≠ T2 e) (hl : lvl = .atom "conjunction" ∨ lvl = .atom "literal") :
    «check_cnf_structure/2» x lvl = .ok Term.true := by
  rcases hl with rfl | rfl <;> unfold «check_cnf_structure/2» <;> lit_tac x

theorem check_not (x lvl : Term) (h1 : ∀ l r, x ≠ T3 "and" l r) (h2 : ∀ l r, x ≠ T3 "or" l r)
    (h3 : ∀ e, x ≠ T2 e) (hl : lvl = .atom "conjunction" ∨ lvl = .atom "literal") :
    «check_cnf_structure/2» (T2 x) lvl = .ok Term.true := by
  rcases hl with rfl | rfl <;> unfold «check_cnf_structure/2» <;>
    simp [Lynx.Except.guard, Lynx.Except.tryWith] <;> lit_tac x

theorem check_and (l r : Term) (hl : «check_cnf_structure/2» l (.atom "conjunction") = .ok Term.true)
    (hr : «check_cnf_structure/2» r (.atom "conjunction") = .ok Term.true) :
    «check_cnf_structure/2» (T3 "and" l r) (.atom "conjunction") = .ok Term.true := by
  unfold «check_cnf_structure/2»; simp [hl, hr]

theorem check_or (l r lvl : Term) (hl : «check_cnf_structure/2» l (.atom "literal") = .ok Term.true)
    (hr : «check_cnf_structure/2» r (.atom "literal") = .ok Term.true)
    (hlvl : lvl = .atom "conjunction" ∨ lvl = .atom "literal") :
    «check_cnf_structure/2» (T3 "or" l r) lvl = .ok Term.true := by
  rcases hlvl with rfl | rfl <;> unfold «check_cnf_structure/2» <;>
    simp [hl, hr]

/-! ## Fixed points -/

theorem T3_inj {s : String} {l r l' r' : Term} (h : T3 s l r = T3 s l' r') : l = l' ∧ r = r' := by
  simp only [T3, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h; exact ⟨h.2.1, h.2.2.1⟩

theorem T2_inj {e e' : Term} (h : T2 e = T2 e') : e = e' := by
  simp only [T2, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h; exact h.2.1

theorem shr_back {μ : Term → Nat} {x y : Term} (a : Shr μ x y) (b : Shr μ y x) : y = x := by
  rcases a with h | h
  · exact h
  · rcases b with h' | h'
    · exact h'.symm
    · omega

/-- A pass that returns its input leaves both operands of a binary node unchanged. -/
theorem fix_T3 {μ : Term → Nat} (mono : Mono μ) {f : Term → Term} (hf : ∀ x, Shr μ x (f x))
    {s : String} (hs : s = "and" ∨ s = "or") {l r l' r' : Term} (hl : Shr μ l l') (hr : Shr μ r r')
    (h : f (T3 s l' r') = T3 s l r) : l' = l ∧ r' = r := by
  have a : Shr μ (T3 s l r) (T3 s l' r') := by
    rcases hs with rfl | rfl
    · exact mono.and_ _ _ _ _ hl hr
    · exact mono.or_ _ _ _ _ hl hr
  have b := hf (T3 s l' r')
  rw [h] at b
  exact T3_inj (shr_back a b)

theorem fix_T2 {μ : Term → Nat} (mono : Mono μ) {f : Term → Term} (hf : ∀ x, Shr μ x (f x))
    {e e' : Term} (he : Shr μ e e') (h : f (T2 e') = T2 e) : e' = e := by
  have b := hf (T2 e')
  rw [h] at b
  exact T2_inj (shr_back (mono.not_ _ _ he) b)

/-- When the loop stops, its last pass changed nothing. -/
theorem loop_fix {μ : Term → Nat} (S : Shape μ) {g : Term → Term} (hg : ∀ x, Shr μ x (g x)) :
    ∀ n x, μ x ≤ n → g (loop g n x) = loop g n x := by
  have fixed : ∀ x, Term.equal (Term.fuel (g x) x) (g x) x = true → g x = x := by
    intro x h
    have := equal_measure S _ _ _ (by simp only [Term.fuel]; omega) h
    rcases hg x with e | e
    · exact e
    · omega
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [loop]
    rcases hg x with e | e
    · rw [e, e]
    · omega
  | succ n ih =>
    intro x hx
    simp only [loop]
    split
    · next h => rw [fixed x h, fixed x h]
    · next h =>
      rcases hg x with e | e
      · exact absurd (by rw [e]; exact equal_self' x) h
      · exact ih _ (by omega)

theorem notOp_mND {x : Term} (h : NotOp x) : mND x = 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold mND; split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl (h3 _)
  · rfl

theorem notOp_mDM {x : Term} (h : NotOp x) : mDM x = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold mDM; split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl (h3 _)
  · rfl

theorem mND_shape : Shape mND where
  and_ l r l' r' a b := by simp only [mND, a, b]
  or_ l r l' r' a b := by simp only [mND, a, b]
  not_ e e' a := by simp only [mND, a]
  leaf x y hx hy := by rw [notOp_mND hx, notOp_mND hy]

theorem mDM_shape : Shape mDM where
  and_ l r l' r' a b := by simp only [mDM, a, b]
  or_ l r l' r' a b := by simp only [mDM, a, b]
  not_ e e' a := by simp only [mDM, a]
  leaf x y hx hy := by rw [notOp_mDM hx, notOp_mDM hy]

/-! ## What the rules do to each shape -/

theorem fNeg_eq {x w : Term} (h : NegationLaw.«walk/1» x = .ok w) : fNeg x = w := by
  have := (fNeg_spec x).1; rw [h] at this; cases this; rfl
theorem fDem_eq {x w : Term} (h : DeMorgansLaw.«walk/1» x = .ok w) : fDem x = w := by
  have := (fDem_spec x).1; rw [h] at this; cases this; rfl
theorem fDis_eq {x w : Term} (h : DistributiveLaw.«walk/1» x = .ok w) : fDis x = w := by
  have := (fDis_spec x).1; rw [h] at this; cases this; rfl

theorem neg_other {x : Term} (h : ∀ e, x ≠ T2 e) : fNeg x = x := by
  apply fNeg_eq
  rw [NegationLaw.«walk/1».eq_def]; split
  · exact absurd rfl (h _)
  · exact absurd rfl (h _)
  · exact absurd rfl (h _)
  · rfl

theorem neg_not {e : Term} (h1 : e ≠ .atom "true") (h2 : e ≠ .atom "false") (h3 : ∀ v, e ≠ T2 v) :
    fNeg (T2 e) = T2 e := by
  apply fNeg_eq
  rw [NegationLaw.«walk/1».eq_def]; split
  · next h => exact absurd (T2_inj (e' := .atom "true") h) h1
  · next h => exact absurd (T2_inj (e' := .atom "false") h) h2
  · next v h => exact absurd (T2_inj (e' := T2 v) h) (h3 v)
  · rfl

theorem neg_true : fNeg (T2 (.atom "true")) = .atom "false" := fNeg_eq rfl
theorem neg_false : fNeg (T2 (.atom "false")) = .atom "true" := fNeg_eq rfl
theorem neg_neg (v : Term) : fNeg (T2 (T2 v)) = v := fNeg_eq rfl

theorem dis_other {x : Term} (h : ∀ l r, x ≠ T3 "or" l r) : fDis x = x := by
  apply fDis_eq
  rw [DistributiveLaw.«walk/1».eq_def]; split
  · exact absurd rfl (h _ _)
  · exact absurd rfl (h _ _)
  · rfl

theorem dis_right (l a b : Term) :
    fDis (T3 "or" l (T3 "and" a b)) = T3 "and" (T3 "or" l a) (T3 "or" l b) := fDis_eq rfl

theorem dis_left (a b r : Term) (hr : ∀ c d, r ≠ T3 "and" c d) :
    fDis (T3 "or" (T3 "and" a b) r) = T3 "and" (T3 "or" a r) (T3 "or" b r) := by
  apply fDis_eq
  rw [DistributiveLaw.«walk/1».eq_def]; split
  · rename_i h; exact absurd (T3_inj h).2 (hr _ _)
  · rename_i h
    obtain ⟨h1, rfl⟩ := T3_inj h
    obtain ⟨rfl, rfl⟩ := T3_inj h1
    rfl
  · next h => exact absurd rfl (h _ _ _)

theorem dis_keep {l r : Term} (hl : ∀ a b, l ≠ T3 "and" a b) (hr : ∀ a b, r ≠ T3 "and" a b) :
    fDis (T3 "or" l r) = T3 "or" l r := by
  apply fDis_eq
  rw [DistributiveLaw.«walk/1».eq_def]; split
  · rename_i h; exact absurd (T3_inj h).2 (hr _ _)
  · rename_i h; exact absurd (T3_inj h).1 (hl _ _)
  · rfl

theorem dem_and (a b : Term) : fDem (T2 (T3 "and" a b)) = T3 "or" (T2 a) (T2 b) := fDem_eq rfl
theorem dem_or (a b : Term) : fDem (T2 (T3 "or" a b)) = T3 "and" (T2 a) (T2 b) := fDem_eq rfl

/-! ## No negated operations -/

/-- `e` is neither a conjunction nor a disjunction. -/
def NotAO (e : Term) : Prop := (∀ a b, e ≠ T3 "and" a b) ∧ (∀ a b, e ≠ T3 "or" a b)

/-- Negations apply only to negations and leaves. -/
def NNF : Term → Prop
  | .tuple ⟨[.atom "and", l, r]⟩ => NNF l ∧ NNF r
  | .tuple ⟨[.atom "or", l, r]⟩ => NNF l ∧ NNF r
  | .tuple ⟨[.atom "not", e]⟩ => NotAO e ∧ NNF e
  | _ => True

theorem NNF_leaf {x : Term} (h : NotOp x) : NNF x := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold NNF; split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl (h3 _)
  · trivial

theorem notOp_atom (s : String) : NotOp (.atom s) :=
  ⟨fun _ _ h => Term.noConfusion h, fun _ _ h => Term.noConfusion h, fun _ h => Term.noConfusion h⟩

theorem T3_ne {s s' : String} {l r l' r' : Term} (h : s ≠ s') : T3 s l r ≠ T3 s' l' r' := by
  intro e; simp only [T3, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq] at e; exact h e.1

theorem T3_ne_T2 {s : String} {l r e : Term} : T3 s l r ≠ T2 e := by
  intro h; simp [T3, T2] at h

theorem pw_leaf {f : Term → Term} {v : Term} (h : NotOp v) : pw f v = f v := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold pw; split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl (h3 _)
  · rfl

/-- What De Morgan's chunk stops at has no negated operations. -/
theorem dem_fix_nnf (e : Term) (h : pw fDem e = e) : NNF e := by
  have hf : ∀ x, Shr mDM x (fDem x) := fun x => (fDem_spec x).2
  have hc : ∀ x, Shr mDM x (pw fDem x) := fun x => (pw_good mDM_mono fDem_good x).2
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    simp only [pw] at h
    obtain ⟨el, er⟩ := fix_T3 mDM_mono hf (.inl rfl) (hc l) (hc r) h
    exact ⟨ihl el, ihr er⟩
  | case2 l r ihl ihr =>
    simp only [pw] at h
    obtain ⟨el, er⟩ := fix_T3 mDM_mono hf (.inr rfl) (hc l) (hc r) h
    exact ⟨ihl el, ihr er⟩
  | case3 e ih =>
    simp only [pw] at h
    have ee := fix_T2 mDM_mono hf (hc e) h
    rw [ee] at h
    refine ⟨⟨fun a b he => ?_, fun a b he => ?_⟩, ih ee⟩
    · subst he; rw [dem_and] at h; exact T3_ne_T2 h
    · subst he; rw [dem_or] at h; exact T3_ne_T2 h
  | case4 => exact NNF_leaf (notOp_atom _)
  | case5 => exact NNF_leaf (notOp_atom _)
  | case6 v h1 h2 h3 _ _ => exact NNF_leaf ⟨h1, h2, h3⟩

theorem notAO_of_notOp {x : Term} (h : NotOp x) : NotAO x := ⟨h.1, h.2.1⟩

theorem fND_and (l r : Term) : fND (T3 "and" l r) = T3 "and" l r := by
  simp only [fND, neg_other (fun _ => T3_ne_T2), dis_other (fun _ _ => T3_ne (s := "and") (s' := "or") (by decide))]

theorem fND_or (l r : Term) : fND (T3 "or" l r) = fDis (T3 "or" l r) := by
  simp only [fND, neg_other (fun _ => T3_ne_T2)]

theorem fND_leaf {x : Term} (h : NotOp x) : fND x = x := by
  simp only [fND, neg_other h.2.2, dis_other h.2.1]

/-- Negation and distribution passes keep negations off operations. -/
theorem nnf_pw (e : Term) (h : NNF e) : NNF (pw fND e) ∧ (NotAO e → NotAO (pw fND e)) := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    simp only [NNF] at h
    simp only [pw, fND_and]
    exact ⟨⟨(ihl h.1).1, (ihr h.2).1⟩, fun n => absurd rfl (n.1 l r)⟩
  | case2 l r ihl ihr =>
    simp only [NNF] at h
    have nl := (ihl h.1).1
    have nr := (ihr h.2).1
    simp only [pw, fND_or]
    refine ⟨?_, fun n => absurd rfl (n.2 l r)⟩
    by_cases hr : ∃ a b, pw fND r = T3 "and" a b
    · obtain ⟨a, b, e⟩ := hr
      rw [e] at nr ⊢; simp only [NNF] at nr
      rw [dis_right]; exact ⟨⟨nl, nr.1⟩, ⟨nl, nr.2⟩⟩
    · have hr' : ∀ c d, pw fND r ≠ T3 "and" c d := fun c d e => hr ⟨c, d, e⟩
      by_cases hl : ∃ a b, pw fND l = T3 "and" a b
      · obtain ⟨a, b, e⟩ := hl
        rw [e] at nl ⊢; simp only [NNF] at nl
        rw [dis_left _ _ _ hr']; exact ⟨⟨nl.1, nr⟩, ⟨nl.2, nr⟩⟩
      · rw [dis_keep (fun c d e => hl ⟨c, d, e⟩) hr']; exact ⟨nl, nr⟩
  | case3 e ih =>
    simp only [NNF] at h
    obtain ⟨ne, nn⟩ := ih h.2
    have ao := nn h.1
    simp only [pw, fND]
    by_cases ht : pw fND e = .atom "true"
    · rw [ht, neg_true, dis_other (fun _ _ h => Term.noConfusion h)]
      exact ⟨NNF_leaf (notOp_atom _), fun _ => notAO_of_notOp (notOp_atom _)⟩
    by_cases hf : pw fND e = .atom "false"
    · rw [hf, neg_false, dis_other (fun _ _ h => Term.noConfusion h)]
      exact ⟨NNF_leaf (notOp_atom _), fun _ => notAO_of_notOp (notOp_atom _)⟩
    by_cases hn : ∃ v, pw fND e = T2 v
    · obtain ⟨v, hv⟩ := hn
      rw [hv] at ne
      simp only [NNF] at ne
      rw [hv, neg_neg, dis_other ne.1.2]
      exact ⟨ne.2, fun _ => ne.1⟩
    · rw [neg_not ht hf (fun v e => hn ⟨v, e⟩), dis_other (fun _ _ h => T3_ne_T2 h.symm)]
      exact ⟨⟨ao, ne⟩, fun _ => ⟨fun _ _ h => T3_ne_T2 h.symm, fun _ _ h => T3_ne_T2 h.symm⟩⟩
  | case4 =>
    simp only [pw, fND_leaf (notOp_atom _)]
    exact ⟨NNF_leaf (notOp_atom _), fun _ => notAO_of_notOp (notOp_atom _)⟩
  | case5 =>
    simp only [pw, fND_leaf (notOp_atom _)]
    exact ⟨NNF_leaf (notOp_atom _), fun _ => notAO_of_notOp (notOp_atom _)⟩
  | case6 v h1 h2 h3 _ _ =>
    rw [pw_leaf ⟨h1, h2, h3⟩, fND_leaf ⟨h1, h2, h3⟩]
    exact ⟨h, id⟩

theorem loop_nnf {g : Term → Term} (hg : ∀ x, NNF x → NNF (g x)) : ∀ n x, NNF x → NNF (loop g n x) := by
  intro n
  induction n with
  | zero => intro x h; exact hg x h
  | succ n ih =>
    intro x h
    simp only [loop]
    split
    · exact hg x h
    · exact ih _ (hg x h)

/-! ## What negation and distribution stop at is in CNF -/

/-- A term that negation and distribution leave alone, with no negated
operations, passes `in_cnf?/1`'s check: at the clause level too, unless it is a
conjunction. -/
theorem fix_check (e : Term) (hfix : pw fND e = e) (hn : NNF e) :
    ((∀ a b, e ≠ T3 "and" a b) → ∀ lvl, lvl = .atom "conjunction" ∨ lvl = .atom "literal" →
      «check_cnf_structure/2» e lvl = .ok Term.true) ∧
    «check_cnf_structure/2» e (.atom "conjunction") = .ok Term.true := by
  have hf : ∀ x, Shr mND x (fND x) := fun x => (fND_good x).2
  have hc : ∀ x, Shr mND x (pw fND x) := fun x => (pw_good mND_mono fND_good x).2
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    simp only [NNF] at hn
    simp only [pw] at hfix
    obtain ⟨el, er⟩ := fix_T3 mND_mono hf (.inl rfl) (hc l) (hc r) hfix
    exact ⟨fun n => absurd rfl (n l r), check_and _ _ (ihl el hn.1).2 (ihr er hn.2).2⟩
  | case2 l r ihl ihr =>
    simp only [NNF] at hn
    simp only [pw] at hfix
    obtain ⟨el, er⟩ := fix_T3 mND_mono hf (.inr rfl) (hc l) (hc r) hfix
    rw [el, er, fND_or] at hfix
    have nr : ∀ a b, r ≠ T3 "and" a b := by
      intro a b e; subst e; rw [dis_right] at hfix; exact T3_ne (by decide) hfix
    have nl : ∀ a b, l ≠ T3 "and" a b := by
      intro a b e; subst e; rw [dis_left _ _ _ nr] at hfix; exact T3_ne (by decide) hfix
    have cl := (ihl el hn.1).1 nl (.atom "literal") (.inr rfl)
    have cr := (ihr er hn.2).1 nr (.atom "literal") (.inr rfl)
    exact ⟨fun _ lvl hl => check_or _ _ _ cl cr hl, check_or _ _ _ cl cr (.inl rfl)⟩
  | case3 e ih =>
    simp only [NNF] at hn
    simp only [pw] at hfix
    have ee := fix_T2 mND_mono hf (hc e) hfix
    rw [ee] at hfix
    have hneg : fNeg (T2 e) = T2 e := by
      rcases (fNeg_spec (T2 e)).2 with h | h
      · exact h
      · have := (fDis_spec (fNeg (T2 e))).2
        simp only [fND] at hfix
        rw [hfix] at this
        rcases this with h' | h'
        · exact h'.symm
        · exact absurd (Nat.lt_trans h' h) (Nat.lt_irrefl _)
    have h1 : e ≠ .atom "true" := by intro e1; subst e1; rw [neg_true] at hneg; exact Term.noConfusion hneg
    have h2 : e ≠ .atom "false" := by intro e1; subst e1; rw [neg_false] at hneg; exact Term.noConfusion hneg
    have h3 : ∀ v, e ≠ T2 v := by
      intro v e1; subst e1; rw [neg_neg] at hneg
      have := congrArg mND hneg; simp only [mND] at this; omega
    have c := fun lvl hl => check_not e lvl hn.1.1 hn.1.2 h3 hl
    exact ⟨fun _ => c, c _ (.inl rfl)⟩
  | case4 =>
    have c := fun lvl hl => check_lit (.atom "true") lvl (notOp_atom _).1 (notOp_atom _).2.1 (notOp_atom _).2.2 hl
    exact ⟨fun _ => c, c _ (.inl rfl)⟩
  | case5 =>
    have c := fun lvl hl => check_lit (.atom "false") lvl (notOp_atom _).1 (notOp_atom _).2.1 (notOp_atom _).2.2 hl
    exact ⟨fun _ => c, c _ (.inl rfl)⟩
  | case6 v h1 h2 h3 _ _ =>
    have c := fun lvl hl => check_lit v lvl h1 h2 h3 hl
    exact ⟨fun _ => c, c _ (.inl rfl)⟩

/-! ## `to_cnf/1` -/

/-- What `to_cnf/1` returns passes `in_cnf?/1`. -/
theorem cnfOf_in_cnf (e : Term) : Elixir.Crux.Expression.«in_cnf?/1» (cnfOf e) = .ok Term.true := by
  let e1 := pw fNeg e
  let e2 := loop (pw fDem) (mDM e1) e1
  have f2 : pw fDem e2 = e2 :=
    loop_fix mDM_shape (fun x => (pw_good mDM_mono fDem_good x).2) _ _ (Nat.le_refl _)
  have n3 : NNF (cnfOf e) := loop_nnf (fun x h => (nnf_pw x h).1) _ _ (dem_fix_nnf e2 f2)
  have f3 : pw fND (cnfOf e) = cnfOf e :=
    loop_fix mND_shape (fun x => (pw_good mND_mono fND_good x).2) _ _ (Nat.le_refl _)
  exact (fix_check _ f3 n3).2

theorem to_cnf_in_cnf_law (expr : Term) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «to_cnf_is_in_cnf:ensures/1» Erlang.program.fun_table depth expr = .ok Term.true := by
  obtain ⟨bound, h⟩ := to_cnf_eq expr
  refine ⟨bound, fun depth hd => ?_⟩
  show (do let x ← Elixir.Crux.Expression.«to_cnf/1» (DT depth) expr; Elixir.Crux.Expression.«in_cnf?/1» x) = _
  rw [h depth hd]
  exact cnfOf_in_cnf expr

end Elixir.Crux.Laws.RewriteRuleLawsTest
