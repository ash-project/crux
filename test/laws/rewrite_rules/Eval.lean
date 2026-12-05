-- SPDX-FileCopyrightText: 2025 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Lynx
public import Elixir.Crux.Laws.RewriteRuleLawsTest

/-!
Foundations for the rewrite-rule laws: the reference semantics `eval/2` from
`rewrite_rule_laws_test.exs` always returns a boolean, and it gives the same
answer for terms that are exactly equal (`=:=`), which is what rule patterns
with repeated variables compare by. `ev` names that boolean so that laws
become boolean identities.
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

/-- An Elixir boolean. -/
def B (b : Bool) : Term := if b then .atom "true" else .atom "false"

@[simp] theorem B_true : B true = .atom "true" := rfl
@[simp] theorem B_false : B false = .atom "false" := rfl

theorem eval_and (l r env : Term) :
    «eval/2» (.tuple ⟨[.atom "and", l, r]⟩) env = Except.andAlso («eval/2» l env) («eval/2» r env) true := by
  rw [«eval/2».eq_def]; rfl

theorem eval_or (l r env : Term) :
    «eval/2» (.tuple ⟨[.atom "or", l, r]⟩) env = Except.orElse («eval/2» l env) («eval/2» r env) true := by
  rw [«eval/2».eq_def]; rfl

theorem eval_not (e env : Term) :
    «eval/2» (.tuple ⟨[.atom "not", e]⟩) env = («eval/2» e env >>= Erlang.erlang.«not/1») := by
  rw [«eval/2».eq_def]; rfl

theorem member_cons (v h t : Term) :
    «member?/2» v (.cons h t) =
      if Term.equalExact (Term.fuel h v) h v then .ok (.atom "true") else «member?/2» v t := by
  rw [«member?/2».eq_def]
  simp only [Except.guard, Erlang.erlang.«=:=/2»]
  split <;> rfl

theorem member_bool (v env : Term) : ∃ b, «member?/2» v env = .ok (B b) := by
  induction v, env using «member?/2».induct with
  | case1 t v ih =>
    cases t with
    | cons h t =>
      rw [member_cons]
      split
      · exact ⟨true, rfl⟩
      · exact ih
    | _ => exact ⟨false, by rw [«member?/2».eq_def]; rfl⟩

/-- Shapes `eval/2` treats as operators or constants rather than variables. -/
def IsVar (v : Term) : Prop :=
  (∀ l r, v ≠ .tuple ⟨[.atom "and", l, r]⟩) ∧ (∀ l r, v ≠ .tuple ⟨[.atom "or", l, r]⟩) ∧
  (∀ e, v ≠ .tuple ⟨[.atom "not", e]⟩) ∧ v ≠ .atom "true" ∧ v ≠ .atom "false"

theorem eval_var {v : Term} (env : Term) (var : IsVar v) : «eval/2» v env = «member?/2» v env := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := var
  rw [«eval/2».eq_def]
  split <;> first | rfl | (exfalso; simp_all)

theorem eval_bool (e env : Term) : ∃ b, «eval/2» e env = .ok (B b) := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    obtain ⟨b, hb⟩ := ihr
    exact ⟨a && b, by rw [eval_and, ha, hb]; cases a <;> cases b <;> rfl⟩
  | case2 l r ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    obtain ⟨b, hb⟩ := ihr
    exact ⟨a || b, by rw [eval_or, ha, hb]; cases a <;> cases b <;> rfl⟩
  | case3 e ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨!a, by rw [eval_not, ha]; cases a <;> rfl⟩
  | case4 => exact ⟨true, by rw [«eval/2».eq_def]; rfl⟩
  | case5 => exact ⟨false, by rw [«eval/2».eq_def]; rfl⟩
  | case6 v h1 h2 h3 h4 h5 =>
    rw [eval_var env ⟨fun l r h => h1 l r h, fun l r h => h2 l r h, fun e h => h3 e h, h4, h5⟩]
    exact member_bool v env

/-- Exact equality (`=:=`). -/
def CE (a b : Term) : Prop := Term.compareExact (Term.fuel a b) a b = .eq

theorem CE_symm {a b : Term} (h : CE a b) : CE b a := Term.compareExact_eq_symm h
theorem CE_trans {a b c : Term} (h : CE a b) (h' : CE b c) : CE a c := Term.compareExact_eq_trans h h'

theorem CE_atom {s : String} {y : Term} (h : CE (.atom s) y) : y = .atom s := by
  unfold CE at h
  rw [Term.compareExact_step] at h
  cases y <;> simp [Term.Compare.compareStep] at h
  exact h ▸ rfl

theorem CE_tuple3 {a b c y : Term} (h : CE (.tuple ⟨[a, b, c]⟩) y) :
    ∃ a' b' c', y = .tuple ⟨[a', b', c']⟩ ∧ CE a a' ∧ CE b b' ∧ CE c c' := by
  unfold CE at h
  rw [Term.compareExact_step] at h
  cases y <;> simp [Term.Compare.compareStep] at h
  rename_i ys
  obtain ⟨size, lex⟩ := h
  obtain ⟨ys⟩ := ys
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩⟩ <;> simp at size
  simp [List.compareLex_cons_cons, Ordering.then_eq_eq] at lex
  exact ⟨y0, y1, y2, rfl, lex.1, lex.2.1, lex.2.2.1⟩

theorem CE_tuple2 {a b y : Term} (h : CE (.tuple ⟨[a, b]⟩) y) :
    ∃ a' b', y = .tuple ⟨[a', b']⟩ ∧ CE a a' ∧ CE b b' := by
  unfold CE at h
  rw [Term.compareExact_step] at h
  cases y <;> simp [Term.Compare.compareStep] at h
  rename_i ys
  obtain ⟨size, lex⟩ := h
  obtain ⟨ys⟩ := ys
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, ys⟩⟩⟩ <;> simp at size
  simp [List.compareLex_cons_cons, Ordering.then_eq_eq] at lex
  exact ⟨y0, y1, rfl, lex.1, lex.2.1⟩

theorem member_congr (x y env : Term) (h : CE x y) : «member?/2» x env = «member?/2» y env := by
  induction x, env using «member?/2».induct with
  | case1 t v ih =>
    cases t with
    | cons hd tl =>
      rw [member_cons, member_cons]
      have same : Term.equalExact (Term.fuel hd v) hd v = Term.equalExact (Term.fuel hd y) hd y := by
        simp only [Term.equalExact_eq_decide]
        exact decide_eq_decide.mpr ⟨fun e => CE_trans e h, fun e => CE_trans e (CE_symm h)⟩
      rw [same]
      split
      · rfl
      · exact ih h
    | _ => rw [«member?/2».eq_def, «member?/2».eq_def]

theorem eval_congr (x y env : Term) (h : CE x y) : «eval/2» x env = «eval/2» y env := by
  induction x using «eval/2».induct generalizing y with
  | case1 l r ihl ihr =>
    obtain ⟨a, l', r', rfl, ha, hl, hr⟩ := CE_tuple3 h
    have := CE_atom ha; subst this
    rw [eval_and, eval_and, ihl l' hl, ihr r' hr]
  | case2 l r ihl ihr =>
    obtain ⟨a, l', r', rfl, ha, hl, hr⟩ := CE_tuple3 h
    have := CE_atom ha; subst this
    rw [eval_or, eval_or, ihl l' hl, ihr r' hr]
  | case3 e ih =>
    obtain ⟨a, e', rfl, ha, he⟩ := CE_tuple2 h
    have := CE_atom ha; subst this
    rw [eval_not, eval_not, ih e' he]
  | case4 => rw [CE_atom h]
  | case5 => rw [CE_atom h]
  | case6 v h1 h2 h3 h4 h5 =>
    have vvar : IsVar v := ⟨fun l r e => h1 l r e, fun l r e => h2 l r e, fun e' e => h3 e' e, h4, h5⟩
    have yvar : IsVar y := by
      refine ⟨fun l r hy => ?_, fun l r hy => ?_, fun e hy => ?_, fun hy => ?_, fun hy => ?_⟩
      · subst hy
        obtain ⟨a, l', r', hv, ha, -, -⟩ := CE_tuple3 (CE_symm h)
        exact h1 l' r' (CE_atom ha ▸ hv)
      · subst hy
        obtain ⟨a, l', r', hv, ha, -, -⟩ := CE_tuple3 (CE_symm h)
        exact h2 l' r' (CE_atom ha ▸ hv)
      · subst hy
        obtain ⟨a, e', hv, ha, -⟩ := CE_tuple2 (CE_symm h)
        exact h3 e' (CE_atom ha ▸ hv)
      · subst hy; exact h4 (CE_atom (CE_symm h))
      · subst hy; exact h5 (CE_atom (CE_symm h))
    rw [eval_var env vvar, eval_var env yvar]
    exact member_congr v y env h

/-- The boolean `eval/2` returns. -/
noncomputable def ev (e env : Term) : Bool := Classical.choose (eval_bool e env)

theorem eval_eq (e env : Term) : «eval/2» e env = .ok (B (ev e env)) :=
  Classical.choose_spec (eval_bool e env)

theorem B_inj {a b : Bool} (h : B a = B b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [B] at h)

theorem ev_of {e env : Term} {b : Bool} (h : «eval/2» e env = .ok (B b)) : ev e env = b := by
  rw [eval_eq] at h
  exact B_inj (Except.ok.inj h)

theorem ev_and (l r env : Term) : ev (.tuple ⟨[.atom "and", l, r]⟩) env = (ev l env && ev r env) := by
  apply ev_of
  rw [eval_and, eval_eq l, eval_eq r]
  cases ev l env <;> cases ev r env <;> rfl

theorem ev_or (l r env : Term) : ev (.tuple ⟨[.atom "or", l, r]⟩) env = (ev l env || ev r env) := by
  apply ev_of
  rw [eval_or, eval_eq l, eval_eq r]
  cases ev l env <;> cases ev r env <;> rfl

theorem ev_not (e env : Term) : ev (.tuple ⟨[.atom "not", e]⟩) env = !ev e env := by
  apply ev_of
  rw [eval_not, eval_eq e]
  cases ev e env <;> rfl

theorem ev_true (env : Term) : ev (.atom "true") env = true := ev_of (by rw [«eval/2».eq_def]; rfl)
theorem ev_false (env : Term) : ev (.atom "false") env = false := ev_of (by rw [«eval/2».eq_def]; rfl)

theorem ev_congr {x y : Term} (env : Term) (h : CE x y) : ev x env = ev y env := by
  apply ev_of; rw [eval_congr x y env h, eval_eq]

theorem CE_of_guard {x y : Term} (h : Term.equalExact (Term.fuel x y) x y = true) : CE x y := by
  unfold CE; simpa [Term.equalExact_eq_decide] using h

/-- Every rule law: `walk` returns some `w` that evaluates like the input. -/
theorem law_of {walk : Term → Except Exception Term} {e env : Term}
    (h : ∃ w, walk e = .ok w ∧ ev w env = ev e env) :
    (do let x ← walk e; let a ← «eval/2» x env; let b ← «eval/2» e env; Erlang.erlang.«==/2» a b) =
      .ok Term.true := by
  obtain ⟨w, hw, he⟩ := h
  simp [hw, eval_eq, he]

end Elixir.Crux.Laws.RewriteRuleLawsTest
