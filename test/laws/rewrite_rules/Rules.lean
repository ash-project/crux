-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Eval
public import Elixir.Crux.Laws.RewriteRuleLawsTest
public meta import Lean

/-!
Soundness of every pattern-matching rewrite rule. `rule_auto` unfolds a rule's
`walk/1`, splits one clause at a time on its pattern and `=:=` guards, and
closes every branch as a boolean identity over the subexpressions' `ev` values.
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Laws.Reference

/-- Every rule law: `walk` returns some `w` that evaluates like the input. -/
theorem law_of {walk : Term → Except Exception Term} {e env : Term}
    (h : ∃ w, walk e = .ok w ∧ ev w env = ev e env) :
    (do let x ← walk e; let a ← «eval/2» x env; let b ← «eval/2» e env; Erlang.erlang.«==/2» a b) =
      .ok Term.true := by
  obtain ⟨w, hw, he⟩ := h
  simp [hw, eval_eq, he]
open Lean Elab Tactic Meta in
/-- Splits on every `ev _ _` in the goal, then closes the boolean cases. -/
meta partial def evCases : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  match target.find? (fun e => e.isAppOfArity ``ev 2) with
  | none => evalTactic (← `(tactic| first | rfl | decide))
  | some e =>
    let (fvars, g) ← goal.generalize #[{ expr := e }]
    let subgoals ← g.cases fvars[0]!
    for sg in subgoals do
      setGoals [sg.mvarId]
      evCases

elab "ev_cases" : tactic => evCases

theorem ev_guard {x y : Term} (h : Term.equalExact (Term.fuel x y) x y = true) (env : Term) :
    ev x env = ev y env := ev_congr env (CE_of_guard h)

theorem guard_exact {α : Type} (x y : Term) (body next : Unit → Except Exception α) :
    Except.guard (Erlang.erlang.«=:=/2» x y) body next =
      if Term.equalExact (Term.fuel x y) x y then body () else next () := by
  simp only [Except.guard_ok, Erlang.erlang.«=:=/2»]
  cases Term.equalExact (Term.fuel x y) x y <;> rfl

theorem guard_exact2 {α : Type} (a b c d : Term) (body next : Unit → Except Exception α) :
    Except.guard
        (do
          let x ← Erlang.erlang.«=:=/2» a b
          let y ← Erlang.erlang.«=:=/2» c d
          Erlang.erlang.«and/2» x y)
        body next =
      if Term.equalExact (Term.fuel a b) a b then
        (if Term.equalExact (Term.fuel c d) c d then body () else next ())
      else next () := by
  simp only [Erlang.erlang.«=:=/2»]
  cases Term.equalExact (Term.fuel a b) a b <;> cases Term.equalExact (Term.fuel c d) c d <;> rfl

theorem guard_exact3 {α : Type} (a b c d f g : Term) (body next : Unit → Except Exception α) :
    Except.guard
        (do
          let x ← Erlang.erlang.«=:=/2» a b
          let y ← Erlang.erlang.«=:=/2» c d
          let z ← Erlang.erlang.«=:=/2» f g
          let yz ← Erlang.erlang.«and/2» y z
          Erlang.erlang.«and/2» x yz)
        body next =
      if Term.equalExact (Term.fuel a b) a b then
        (if Term.equalExact (Term.fuel c d) c d then
          (if Term.equalExact (Term.fuel f g) f g then body () else next ())
        else next ())
      else next () := by
  simp only [Erlang.erlang.«=:=/2»]
  cases Term.equalExact (Term.fuel a b) a b <;> cases Term.equalExact (Term.fuel c d) c d <;>
    cases Term.equalExact (Term.fuel f g) f g <;> rfl

open Lean Elab Tactic Meta in
/-- Turns every passed `=:=` guard into a premise `ev x env = ev y env` of the
goal, then evaluates everything to booleans over atoms. Guards become premises
rather than rewrites because a branch can hold guards from several clauses that
contradict each other; `ev_cases` then discharges those branches. -/
elab "ev_simp" : tactic => do
  let guards ← withMainContext do
    let mut out := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOfArity ``Lynx.Term.equalExact 3 then
        out := out.push decl.fvarId
    pure out
  for fvar in guards do
    let proof ← withMainContext <| Lean.Elab.Term.exprToSyntax (.fvar fvar)
    evalTactic (← `(tactic| have := ev_guard $proof $(mkIdent `env)))
    evalTactic (← `(tactic| revert this))
  evalTactic (← `(tactic| try simp only [ev_and, ev_or, ev_not, ev_true, ev_false]))

open Lean Elab Tactic Meta in
/-- Runs `cases` on equations between constructor applications until none are
left, which injects them and substitutes pattern variables. -/
meta partial def casesEqs (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then return
  if (← getGoals).isEmpty then return
  let candidates ← withMainContext do
    let mut out := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      let some (_, lhs, rhs) := ty.eq? | continue
      if (← isConstructorApp lhs) && (← isConstructorApp rhs) then out := out.push decl.fvarId
    pure out
  for fvar in candidates do
    let saved ← saveState
    let attempt (tac : TacticM Unit) : TacticM Bool := do
      try tac; pure true catch _ => saved.restore; pure false
    let hyp : TacticM (TSyntax `term) := withMainContext <| Lean.Elab.Term.exprToSyntax (.fvar fvar)
    if ← attempt (do evalTactic (← `(tactic| cases $(← hyp):term))) then
      casesEqs (fuel - 1)
      return
    -- `cases` cannot tell string literals apart; simp can.
    if ← attempt (do evalTactic (← `(tactic| exact absurd $(← hyp) (by simp)))) then
      return

elab "cases_eqs" : tactic => casesEqs 64

/-- A rewrite result that returns and evaluates like `e`. -/
def Sound (result : Except Exception Term) (e env : Term) : Prop :=
  ∃ w, result = .ok w ∧ ev w env = ev e env

theorem Sound.ite {c : Prop} [Decidable c] {a b : Except Exception Term} {e env : Term}
    (ha : c → Sound a e env) (hb : ¬c → Sound b e env) : Sound (if c then a else b) e env := by
  by_cases h : c
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

theorem Sound.next {B : (Unit → Except Exception Term) → Except Exception Term}
    {N : Unit → Except Exception Term} {e env : Term}
    (hn : Sound (N ()) e env)
    (hb : ∀ n : Unit → Except Exception Term, Sound (n ()) e env → Sound (B n) e env) :
    Sound (B N) e env := hb N hn

/-- Proves one clause of an unfolded `walk`, closing its fallthrough `n ()`
by the hypothesis that the remaining clauses are sound. -/
macro "clause_auto" : tactic => `(tactic| (
  try simp only [guard_exact3, guard_exact2, guard_exact]
  repeat' (first | (apply Sound.ite <;> intro) | split)
  all_goals (try cases_eqs)
  all_goals (first | assumption | contradiction | (refine ⟨_, rfl, ?_⟩ <;> ev_simp <;> ev_cases))))

open Lean Elab Tactic Meta in
/-- Proves `Sound (walk e) e env` once `walk` is unfolded. Each clause is
translated as `(fun body next => body next) B N`, where `N` holds the remaining
clauses. Proving `N ()` first and then `B` against an abstract fallthrough keeps
one clause's guards out of another's branches; beta-reducing instead copies `N`
into every failed guard and pattern, and the case splits grow exponentially in
the number of clauses. -/
meta partial def clausesAuto : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let r := ty.getArg! 0
  if ty.isAppOfArity ``Sound 3 && r.getAppFn.isLambda && r.getAppNumArgs == 3 then
    let lemma := mkApp4 (mkConst ``Sound.next) (r.getArg! 1) (r.getArg! 2) (ty.getArg! 1) (ty.getArg! 2)
    let [hn, hb] ← goal.apply lemma | throwError "rule_auto: unexpected goals"
    setGoals [hb]
    evalTactic (← `(tactic| intro _ _))
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    setGoals [← g.change (mkApp3 t.getAppFn (t.getArg! 0).headBeta (t.getArg! 1) (t.getArg! 2))]
    evalTactic (← `(tactic| clause_auto))
    let t ← instantiateMVars (← hn.getType)
    setGoals [← hn.change (mkApp3 t.getAppFn (t.getArg! 0).headBeta (t.getArg! 1) (t.getArg! 2))]
    clausesAuto
  else
    evalTactic (← `(tactic| clause_auto))

elab "rule_auto" : tactic => clausesAuto

section
open Elixir.Crux.Expression.RewriteRule

theorem negation_sound (e env : Term) : Sound (NegationLaw.«walk/1» e) e env := by
  rw [NegationLaw.«walk/1».eq_def]; rule_auto
theorem identity_sound (e env : Term) : Sound (IdentityLaw.«walk/1» e) e env := by
  rw [IdentityLaw.«walk/1».eq_def]; rule_auto
theorem annihilator_sound (e env : Term) : Sound (AnnihilatorLaw.«walk/1» e) e env := by
  rw [AnnihilatorLaw.«walk/1».eq_def]; rule_auto
theorem de_morgans_sound (e env : Term) : Sound (DeMorgansLaw.«walk/1» e) e env := by
  rw [DeMorgansLaw.«walk/1».eq_def]; rule_auto
theorem distributive_sound (e env : Term) : Sound (DistributiveLaw.«walk/1» e) e env := by
  rw [DistributiveLaw.«walk/1».eq_def]; rule_auto
theorem absorption_sound (e env : Term) : Sound (AbsorptionLaw.«walk/1» e) e env := by
  rw [AbsorptionLaw.«walk/1».eq_def]; rule_auto
theorem associativity_sound (e env : Term) : Sound (AssociativityLaw.«walk/1» e) e env := by
  rw [AssociativityLaw.«walk/1».eq_def]; rule_auto
theorem distributivity_based_simplification_sound (e env : Term) : Sound (DistributivityBasedSimplificationLaw.«walk/1» e) e env := by
  rw [DistributivityBasedSimplificationLaw.«walk/1».eq_def]; rule_auto
theorem tautology_sound (e env : Term) : Sound (TautologyLaw.«walk/1» e) e env := by
  rw [TautologyLaw.«walk/1».eq_def]; rule_auto
set_option maxHeartbeats 1000000 in
theorem consensus_theorem_sound (e env : Term) : Sound (ConsensusTheorem.«walk/1» e) e env := by
  rw [ConsensusTheorem.«walk/1».eq_def]; rule_auto
theorem complement_sound (e env : Term) : Sound (ComplementLaw.«walk/1» e) e env := by
  rw [ComplementLaw.«walk/1».eq_def]; rule_auto
theorem unit_resolution_sound (e env : Term) : Sound (UnitResolution.«walk/1» e) e env := by
  rw [UnitResolution.«walk/1».eq_def]; rule_auto
end

end Elixir.Crux.Laws.RewriteRuleLawsTest
