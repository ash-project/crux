-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Apply
public import Idempotent
public meta import Lean

/-!
`simplify/1` returns for every term, and means what its input means.

`RewriteRule.apply/2` runs `simplify/1`'s eleven rules as one chunk: a
`postwalk/3` pass whose walker applies them in turn at every node, rerun until
a pass changes nothing. Every rule returns its input or something smaller
(`*_shrinks`, and `idempotent_shrinks`), so tree size (`msz`) shrinks with
every pass that changes the expression. That bounds the reruns, and the call
depth they use. `IdempotentLaw.walk/1` calls closures through its dispatcher,
which is one level shallower on each rerun; `idempotent_indep` shows its result
does not depend on the dispatcher.

The pass and loop lemmas are the ones `to_cnf/1`'s proof in `Apply.lean` uses,
and `apply/2`'s plumbing on this fixed rule list is again evaluated by `rfl`.
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Laws.Reference
open Elixir.Crux.Expression.RewriteRule

/-! ## Size, which every simplification rule shrinks or keeps -/

def msz : Term → Nat
  | .tuple ⟨[.atom "and", l, r]⟩ => msz l + msz r + 1
  | .tuple ⟨[.atom "or", l, r]⟩ => msz l + msz r + 1
  | .tuple ⟨[.atom "not", e]⟩ => msz e + 1
  | _ => 1

theorem msz_mono : Mono msz where
  and_ l r l' r' a b := by
    rcases a with rfl | a <;> rcases b with rfl | b
    · exact .inl rfl
    all_goals exact .inr (by simp only [msz]; omega)
  or_ l r l' r' a b := by
    rcases a with rfl | a <;> rcases b with rfl | b
    · exact .inl rfl
    all_goals exact .inr (by simp only [msz]; omega)
  not_ e e' a := by
    rcases a with rfl | a
    · exact .inl rfl
    · exact .inr (by simp only [msz]; omega)

theorem msz_var {v : Term} (hv : IsVar v) : msz v = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  unfold msz
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl (h3 _)
  · rfl

/-- Exactly equal terms have the same size. -/
theorem msz_congr (x y : Term) (h : CE x y) : msz x = msz y := by
  induction x using «eval/2».induct generalizing y with
  | case1 l r ihl ihr =>
    obtain ⟨a, l', r', rfl, ha, hl, hr⟩ := CE_tuple3 h
    have := CE_atom ha; subst this
    simp only [msz, ihl l' hl, ihr r' hr]
  | case2 l r ihl ihr =>
    obtain ⟨a, l', r', rfl, ha, hl, hr⟩ := CE_tuple3 h
    have := CE_atom ha; subst this
    simp only [msz, ihl l' hl, ihr r' hr]
  | case3 e ih =>
    obtain ⟨a, e', rfl, ha, he⟩ := CE_tuple2 h
    have := CE_atom ha; subst this
    simp only [msz, ih e' he]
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
    rw [msz_var vvar, msz_var yvar]

theorem msz_guard {x y : Term} (h : Term.equalExact (Term.fuel x y) x y = true) : msz x = msz y :=
  msz_congr x y (CE_of_guard h)

open Lean Elab Tactic Meta in
/-- Records the size equality of every passed `=:=` guard. -/
elab "msz_guards" : tactic => do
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
    evalTactic (← `(tactic| have := msz_guard $proof))
    evalTactic (← `(tactic| revert this))

/-- A rewrite result that returns `x` itself or something smaller. -/
def Shrinks (result : Except Exception Term) (x : Term) : Prop := ∃ w, result = .ok w ∧ Shr msz x w

theorem Shrinks.ite {c : Prop} [Decidable c] {a b : Except Exception Term} {x : Term}
    (ha : c → Shrinks a x) (hb : ¬c → Shrinks b x) : Shrinks (if c then a else b) x := by
  by_cases h : c
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

theorem Shrinks.next {B : (Unit → Except Exception Term) → Except Exception Term}
    {N : Unit → Except Exception Term} {x : Term}
    (hn : Shrinks (N ()) x) (hb : ∀ n : Unit → Except Exception Term, Shrinks (n ()) x → Shrinks (B n) x) :
    Shrinks (B N) x := hb N hn

macro "shr_clause" : tactic => `(tactic| (
  try simp only [guard_exact3, guard_exact2, guard_exact]
  repeat' (first | (apply Shrinks.ite <;> intro) | split)
  all_goals (try cases_eqs)
  all_goals (first | assumption | contradiction |
    (refine ⟨_, rfl, ?_⟩ <;> first | exact .inl rfl | (right; msz_guards; simp only [msz]; intros; omega)))))

open Lean Elab Tactic Meta in
/-- `rule_auto`'s clause-by-clause strategy, for `Shrinks`. -/
meta partial def shrClauses : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let r := ty.getArg! 0
  if ty.isAppOfArity ``Shrinks 2 && r.getAppFn.isLambda && r.getAppNumArgs == 3 then
    let lemma := mkApp3 (mkConst ``Shrinks.next) (r.getArg! 1) (r.getArg! 2) (ty.getArg! 1)
    let [hn, hb] ← goal.apply lemma | throwError "shr_auto: unexpected goals"
    setGoals [hb]
    evalTactic (← `(tactic| intro _ _))
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    setGoals [← g.change (mkApp2 t.getAppFn (t.getArg! 0).headBeta (t.getArg! 1))]
    evalTactic (← `(tactic| shr_clause))
    let t ← instantiateMVars (← hn.getType)
    setGoals [← hn.change (mkApp2 t.getAppFn (t.getArg! 0).headBeta (t.getArg! 1))]
    shrClauses
  else
    evalTactic (← `(tactic| shr_clause))

elab "shr_auto" : tactic => shrClauses

theorem identity_shrinks (x : Term) : Shrinks (IdentityLaw.«walk/1» x) x := by
  rw [IdentityLaw.«walk/1».eq_def]; shr_auto
theorem annihilator_shrinks (x : Term) : Shrinks (AnnihilatorLaw.«walk/1» x) x := by
  rw [AnnihilatorLaw.«walk/1».eq_def]; shr_auto
theorem absorption_shrinks (x : Term) : Shrinks (AbsorptionLaw.«walk/1» x) x := by
  rw [AbsorptionLaw.«walk/1».eq_def]; shr_auto
theorem associativity_shrinks (x : Term) : Shrinks (AssociativityLaw.«walk/1» x) x := by
  rw [AssociativityLaw.«walk/1».eq_def]; shr_auto
theorem dbs_shrinks (x : Term) : Shrinks (DistributivityBasedSimplificationLaw.«walk/1» x) x := by
  rw [DistributivityBasedSimplificationLaw.«walk/1».eq_def]; shr_auto
theorem complement_shrinks (x : Term) : Shrinks (ComplementLaw.«walk/1» x) x := by
  rw [ComplementLaw.«walk/1».eq_def]; shr_auto
theorem tautology_shrinks (x : Term) : Shrinks (TautologyLaw.«walk/1» x) x := by
  rw [TautologyLaw.«walk/1».eq_def]; shr_auto
set_option maxHeartbeats 1000000 in
theorem consensus_shrinks (x : Term) : Shrinks (ConsensusTheorem.«walk/1» x) x := by
  rw [ConsensusTheorem.«walk/1».eq_def]; shr_auto
theorem unit_resolution_shrinks (x : Term) : Shrinks (UnitResolution.«walk/1» x) x := by
  rw [UnitResolution.«walk/1».eq_def]; shr_auto
theorem negation_shrinks_msz (x : Term) : Shrinks (NegationLaw.«walk/1» x) x := by
  rw [NegationLaw.«walk/1».eq_def]; shr_auto


/-! ## `IdempotentLaw` -/

/-- The size of a gathered list: each leaf counts its size plus one. -/
def wt (xs : List Term) : Nat := (xs.map fun y => msz y + 1).sum

theorem wt_append (xs ys : List Term) : wt (xs ++ ys) = wt xs + wt ys := by
  simp [wt, List.map_append, List.sum_append]

theorem wt_cons (x : Term) (xs : List Term) : wt (x :: xs) = msz x + 1 + wt xs := by
  simp [wt]

theorem msz_op (isAnd : Bool) (l r : Term) : msz (.tuple ⟨[opAtom isAnd, l, r]⟩) = msz l + msz r + 1 := by
  cases isAnd <;> simp [msz, opAtom]

theorem wt_sublist {us xs : List Term} (h : us.Sublist xs) : wt us ≤ wt xs := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [wt_cons]; omega
  | cons_cons x _ ih => rw [wt_cons, wt_cons]; omega

theorem wt_sublist_lt {us xs : List Term} (h : us.Sublist xs) (len : us.length < xs.length) : wt us < wt xs := by
  induction h with
  | slnil => simp at len
  | cons x h ih =>
    rw [wt_cons]; have := wt_sublist h; omega
  | cons_cons x h ih =>
    rw [wt_cons, wt_cons]; simp at len; have := ih len; omega

theorem wt_mem {y : Term} {l : List Term} (hy : y ∈ l) (len : 2 ≤ l.length) : msz y + 1 < wt l := by
  induction l with
  | nil => simp at hy
  | cons x t ih =>
    rw [wt_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · cases t with
      | nil => simp at len
      | cons z t => rw [wt_cons]; omega
    · cases t with
      | nil => simp at hy
      | cons z t' =>
        have := wt_sublist (List.sublist_cons_self z t')
        by_cases h2 : 2 ≤ (z :: t').length
        · have := ih hy h2; omega
        · simp at h2; subst h2; simp at hy; subst hy; rw [wt_cons]; simp [wt]

theorem gather_size (x op : Term) (isAnd : Bool) (hop : op = opAtom isAnd) :
    ∃ xs, IdempotentLaw.«gather/2» x op = .ok (Term.list xs) ∧ xs ≠ [] ∧ wt xs = msz x + 1 := by
  induction x, op using IdempotentLaw.«gather/2».induct with
  | case1 t o ih =>
    subst hop
    rw [IdempotentLaw.«gather/2».eq_def]
    simp only [Except.guard_ok, Erlang.erlang.«=:=/2»]
    split
    · rename_i op' l r
      obtain ⟨ihl, ihr⟩ := ih
      by_cases g : Term.equalExact (Term.fuel (opAtom isAnd) op') (opAtom isAnd) op' = true
      · have hc : CE (opAtom isAnd) op' := CE_of_guard g
        have op'_eq : op' = opAtom isAnd := by
          cases isAnd <;> exact CE_atom hc
        subst op'_eq
        obtain ⟨xs, hx, nx, ex⟩ := ihl rfl
        obtain ⟨ys, hy, ny, ey⟩ := ihr rfl
        have g' : Term.compareExact (Term.fuel (opAtom isAnd) (opAtom isAnd)) (opAtom isAnd) (opAtom isAnd) = .eq := hc
        refine ⟨xs ++ ys, ?_, by simp [nx], ?_⟩
        · simp [g', Term.true, hx, hy]
        · rw [wt_append, ex, ey, msz_op]; omega
      · have g' : ¬Term.compareExact (Term.fuel (opAtom isAnd) op') (opAtom isAnd) op' = .eq := by
          simpa [Term.equalExact_eq_decide] using g
        refine ⟨[.tuple ⟨[op', l, r]⟩], ?_, by simp, by simp [wt]⟩
        simp [g', Term.false]
    · exact ⟨[_], rfl, by simp, by simp [wt]⟩

theorem foldl_size (D : Dispatcher) (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (isAnd : Bool) (rest : List Term) : ∀ acc, ∃ r,
    Elixir.Enum.«-reduce/2-lists^foldl/2-/3» D (Term.list rest) acc (opFun (opAtom isAnd)) = .ok r ∧
      msz r + 1 = msz acc + 1 + wt rest := by
  induction rest with
  | nil =>
    intro acc
    refine ⟨acc, ?_, by simp [wt]⟩
    rw [Elixir.Enum.«-reduce/2-lists^foldl/2-/3».eq_def]
    simp [opFun, Erlang.erlang.«is_function/2»]
  | cons h t ih =>
    intro acc
    obtain ⟨r, hr, sr⟩ := ih (.tuple #[opAtom isAnd, acc, h])
    refine ⟨r, ?_, ?_⟩
    · rw [Elixir.Enum.«-reduce/2-lists^foldl/2-/3».eq_def]
      simp only [hW, bind, Except.bind]
      exact hr
    · rw [sr, wt_cons]
      have := msz_op isAnd acc h
      simp only [List.toArray] at this ⊢
      omega

theorem reduce_size (D : Dispatcher) (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (isAnd : Bool) (h : Term) (t : List Term) : ∃ r,
    Elixir.Enum.«reduce/2» D (Term.list (h :: t)) (opFun (opAtom isAnd)) = .ok r ∧ msz r + 1 = wt (h :: t) := by
  obtain ⟨r, hr, sr⟩ := foldl_size D hW isAnd t h
  refine ⟨r, ?_, by rw [sr, wt_cons]⟩
  rw [Elixir.Enum.«reduce/2».eq_def]
  simp only [is_list_list, Lynx.Except.guard_ok, Term.true]
  exact hr


set_option hygiene false in
/-- `walk` on `{op, l, r}` once `op` is known to be `opAtom isAnd`: the result is
the input, or is rebuilt from fewer of its leaves. -/
macro "idempotent_size_core" : tactic => `(tactic| (
  obtain ⟨xs, hx, nx, sx⟩ := gather_size l (opAtom isAnd) isAnd rfl
  obtain ⟨ys, hy, ny, sy⟩ := gather_size r (opAtom isAnd) isAnd rfl
  obtain ⟨us, hu, sub, cov⟩ := uniq_spec D hU (xs ++ ys)
  simp only [hx, hy, concat_spec, hu, length_list, bind, Except.bind]
  have total : wt (xs ++ ys) = msz (.tuple ⟨[opAtom isAnd, l, r]⟩) + 1 := by
    rw [wt_append, sx, sy, msz_op]; omega
  have len2 : 2 ≤ (xs ++ ys).length := by
    have := List.length_pos_iff.mpr nx; have := List.length_pos_iff.mpr ny
    rw [List.length_append]; omega
  rcases us with _ | ⟨s, _ | ⟨s2, t⟩⟩
  · exfalso
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs nx
    obtain ⟨y, hy, -⟩ := cov x (List.mem_append_left _ hx)
    simp at hy
  · refine ⟨s, rfl, .inr ?_⟩
    have := wt_mem (sub.subset (List.mem_singleton_self s)) len2
    omega
  · obtain ⟨w, hw, sw⟩ := reduce_size D hW isAnd s (s2 :: t)
    simp only [Term.list_cons, bind, Except.bind, Erlang.erlang.«==/2_integers»] at hw ⊢
    split
    · rename_i hfalse
      refine ⟨w, by simpa [opFun, pure, Except.pure] using hw, .inr ?_⟩
      have hne : (xs ++ ys).length ≠ (s :: s2 :: t).length := by
        intro e
        try simp only [List.length_cons, List.length_append] at e hfalse
        simp [e, Term.true] at hfalse
      have hlt : (s :: s2 :: t).length < (xs ++ ys).length := by
        have := sub.length_le; omega
      have := wt_sublist_lt sub hlt
      try simp only [Term.list_cons] at sw
      omega
    · exact ⟨_, rfl, .inl rfl⟩
    · exfalso
      rename_i hfalse htrue
      split at hfalse <;> simp_all [Term.true, Term.false]))

theorem idempotent_shrinks (D : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x)
    (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a])) (x : Term) :
    ∃ w, IdempotentLaw.«walk/1» D x = .ok w ∧ Shr msz x w := by
  rw [IdempotentLaw.«walk/1».eq_def]
  simp only [Except.guard_ok, Term.isMember_cons, Term.isMember_nil]
  split
  · rename_i op l r
    by_cases ha : Term.compareExact (op.fuel (Term.atom "and")) op (Term.atom "and") = .eq
    · rw [ite_eq_left ha]
      obtain ⟨isAnd, rfl⟩ : ∃ b, op = opAtom b := ⟨true, CE_atom (CE_symm ha)⟩
      idempotent_size_core
    · rw [ite_eq_right ha]
      by_cases ho : Term.compareExact (op.fuel (Term.atom "or")) op (Term.atom "or") = .eq
      · rw [ite_eq_left ho]
        obtain ⟨isAnd, rfl⟩ : ∃ b, op = opAtom b := ⟨false, CE_atom (CE_symm ho)⟩
        idempotent_size_core
      · rw [ite_eq_right ho]
        exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inl rfl⟩


/-! ### `walk/1` does not depend on its dispatcher -/

/-- What `Enum.uniq/1` keeps: the first of each run of exactly equal elements. -/
def uniqT : List Term → List (Term × Term) → List Term
  | [], _ => []
  | x :: xs, seen =>
    if Term.mapLookup seen x = none then x :: uniqT xs (Term.mapPut x (.atom "true") seen) else uniqT xs seen

theorem uniq_list_eq (D : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x) (xs : List Term) :
    ∀ entries : List (Term × Term), AllTrue entries →
      Elixir.Enum.«uniq_list/3» D (Term.list xs) (.map entries) uniqFun = .ok (Term.list (uniqT xs entries)) := by
  induction xs with
  | nil => intro entries _; rw [Elixir.Enum.«uniq_list/3».eq_def]; rfl
  | cons x xs ih =>
    intro entries all
    rw [Elixir.Enum.«uniq_list/3».eq_def]
    simp only [hU, bind, Except.bind, Term.getMapKeys_single]
    rcases all x with miss | hit
    · have := ih (Term.mapPut x (.atom "true") entries) (by
        intro q
        rw [Term.mapLookup_mapPut]
        split
        · exact Or.inr rfl
        · exact all q)
      simp [miss, Erlang.erlang.«is_map/1», Erlang.maps.«put/3», Term.true, this, uniqT]
    · have := ih entries all
      simp [hit, this, uniqT]

theorem uniq_eq (D : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x) (xs : List Term) :
    Elixir.Enum.«uniq/1» D (Term.list xs) = .ok (Term.list (uniqT xs [])) := by
  show Elixir.Enum.«uniq_by/2» D (Term.list xs) uniqFun = _
  rw [Elixir.Enum.«uniq_by/2».eq_def]
  simp only [is_list_list, Lynx.Except.guard_ok, Term.true]
  exact uniq_list_eq D hU xs [] (by intro q; simp [Term.mapLookup])

theorem foldl_eq (D : Dispatcher) (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (op : Term) (rest : List Term) : ∀ acc,
    Elixir.Enum.«-reduce/2-lists^foldl/2-/3» D (Term.list rest) acc (opFun op) =
      .ok (rest.foldl (fun acc x => .tuple #[op, acc, x]) acc) := by
  induction rest with
  | nil =>
    intro acc
    rw [Elixir.Enum.«-reduce/2-lists^foldl/2-/3».eq_def]
    simp [opFun, Erlang.erlang.«is_function/2»]
  | cons h t ih =>
    intro acc
    rw [Elixir.Enum.«-reduce/2-lists^foldl/2-/3».eq_def]
    simp only [hW, bind, Except.bind]
    exact ih _

theorem reduce_eq (D : Dispatcher) (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (op h : Term) (t : List Term) :
    Elixir.Enum.«reduce/2» D (Term.list (h :: t)) (opFun op) = .ok (t.foldl (fun acc x => .tuple #[op, acc, x]) h) := by
  rw [Elixir.Enum.«reduce/2».eq_def]
  simp only [is_list_list, Lynx.Except.guard_ok, Term.true]
  exact foldl_eq D hW op t h

/-- `walk/1` gives the same result through any dispatcher whose two closures behave. -/
theorem idempotent_indep (D D' : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x)
    (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (hU' : ∀ x, D'.pure uniqFun #[x] = .ok x)
    (hW' : ∀ op a b, D'.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a])) (x : Term) :
    IdempotentLaw.«walk/1» D x = IdempotentLaw.«walk/1» D' x := by
  have r1 := reduce_eq D hW
  have r2 := reduce_eq D' hW'
  simp only [opFun] at r1 r2
  rw [IdempotentLaw.«walk/1».eq_def, IdempotentLaw.«walk/1».eq_def]
  simp only [Except.guard_ok, Term.isMember_cons, Term.isMember_nil]
  split
  · rename_i op l r
    split
    · rename_i heq
      obtain ⟨isAnd, rfl⟩ : ∃ b, op = opAtom b := by
        by_cases ha : Term.compareExact (op.fuel (.atom "and")) op (.atom "and") = .eq
        · exact ⟨true, CE_atom (CE_symm ha)⟩
        · rw [ite_eq_right ha] at heq
          by_cases ho : Term.compareExact (op.fuel (.atom "or")) op (.atom "or") = .eq
          · exact ⟨false, CE_atom (CE_symm ho)⟩
          · rw [ite_eq_right ho] at heq; simp at heq
      obtain ⟨xs, hx, -, -⟩ := gather_size l (opAtom isAnd) isAnd rfl
      obtain ⟨ys, hy, -, -⟩ := gather_size r (opAtom isAnd) isAnd rfl
      simp only [hx, hy, concat_spec, uniq_eq D hU, uniq_eq D' hU', length_list, bind, Except.bind]
      generalize uniqT (xs ++ ys) [] = q
      rcases q with _ | ⟨h, _ | ⟨h2, t⟩⟩
      · rfl
      · rfl
      · simp only [pure, Except.pure]
        rw [show Term.cons h (Term.list (h2 :: t)) = Term.list (h :: h2 :: t) from rfl, r1, r2]
    · rfl
  · rfl


/-! ## The rules `simplify/1` applies -/

def SIMP : List Term := [.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw", .atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw", .atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw", .atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw", .atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw", .atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw", .atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw", .atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw", .atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw", .atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem", .atom "Elixir.Crux.Expression.RewriteRule.UnitResolution"]

/-- The accumulator map `apply/2` starts `simplify/1` with. -/
def A1 : Term := .map [(.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem", .atom "nil"), (.atom "Elixir.Crux.Expression.RewriteRule.UnitResolution", .atom "nil")]

/-- The walker `compose_walker/1` makes for `simplify/1`'s one chunk. -/
def WS : Term :=
  .function false "Elixir.Crux.Expression.RewriteRule" "-compose_walker/1-fun-1-" 2 #[Term.list [W0 (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem"), W0 (.atom "Elixir.Crux.Expression.RewriteRule.UnitResolution")]]

set_option maxRecDepth 100000 in
theorem simp_init (k : Nat) : «initialize_accumulator_map/1» (DT (k + 1)) (Term.list SIMP) = .ok A1 := by
  rfl

set_option maxRecDepth 100000 in
theorem simp_chunks (k : Nat) : «chunk_rules/1» (DT (k + 3)) (Term.list SIMP) = .ok (Term.list [Term.list SIMP]) := by
  rfl

set_option maxRecDepth 100000 in
theorem simp_chunk (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 2)) (Term.list SIMP) (.tuple #[x, A1]) =
      Elixir.Crux.Expression.Walk.«postwalk/3» (DT (k + 1)) x A1 WS := by
  rfl

set_option maxRecDepth 100000 in
theorem simp_needs (k : Nat) : «chunk_needs_reapplication?/1» (DT (k + 2)) (Term.list SIMP) = .ok Term.true := by
  rfl


theorem A1_get (mod : Term) (h : mod ∈ SIMP) : Elixir.Map.«get/2» A1 mod = .ok (.atom "nil") := by
  simp only [SIMP, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [A1, Elixir.Map.«get/2», Elixir.Map.«get/3», Term.getMapKeys]

theorem walkS_NegationLaw (k : Nat) (x w : Term) (hw : NegationLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.NegationLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.NegationLaw:walk_stateful/2»,
    NegationLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_IdentityLaw (k : Nat) (x w : Term) (hw : IdentityLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.IdentityLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.IdentityLaw:walk_stateful/2»,
    IdentityLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_AnnihilatorLaw (k : Nat) (x w : Term) (hw : AnnihilatorLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw:walk_stateful/2»,
    AnnihilatorLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_AbsorptionLaw (k : Nat) (x w : Term) (hw : AbsorptionLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.AbsorptionLaw:walk_stateful/2»,
    AbsorptionLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_AssociativityLaw (k : Nat) (x w : Term) (hw : AssociativityLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.AssociativityLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.AssociativityLaw:walk_stateful/2»,
    AssociativityLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_DistributivityBasedSimplificationLaw (k : Nat) (x w : Term) (hw : DistributivityBasedSimplificationLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw:walk_stateful/2»,
    DistributivityBasedSimplificationLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_ComplementLaw (k : Nat) (x w : Term) (hw : ComplementLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.ComplementLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.ComplementLaw:walk_stateful/2»,
    ComplementLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_TautologyLaw (k : Nat) (x w : Term) (hw : TautologyLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.TautologyLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.TautologyLaw:walk_stateful/2»,
    TautologyLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_ConsensusTheorem (k : Nat) (x w : Term) (hw : ConsensusTheorem.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.ConsensusTheorem:walk_stateful/2»,
    ConsensusTheorem.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_UnitResolution (k : Nat) (x w : Term) (hw : UnitResolution.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.UnitResolution")) #[x, A1] = .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.UnitResolution") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.UnitResolution" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.UnitResolution") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.UnitResolution:walk_stateful/2»,
    UnitResolution.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3», Term.mapPut]

theorem walkS_IdempotentLaw (k : Nat) (x w : Term) (hw : IdempotentLaw.«walk/1» (DT k) x = .ok w) :
    (DT (k + 2)).pure (W0 (.atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw")) #[x, A1] =
      .ok (.tuple #[w, A1]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT (k + 1)).resolve (.atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.IdempotentLaw" "walk_stateful" 2 #[]) := by
    rfl
  simp only [DT] at r hw
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, List.length, r,
    A1_get (.atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw") (by simp [SIMP]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.IdempotentLaw:walk_stateful/2»,
    IdempotentLaw.«walk_stateful/2», hw, Erlang.erlang.«is_map/1», A1, Erlang.maps.«put/3»,
    Term.mapPut]


/-! ## The composed walker -/

def CF0 : Term := .function false "Elixir.Crux.Expression.RewriteRule" "-compose_walker/1-fun-0-" 2 #[]

theorem compose_foldl {k : Nat} {A : Term} (ps : List (Term × (Term → Term)))
    (hps : ∀ p ∈ ps, ∀ x, (DT (k + 1)).pure p.1 #[x, A] = .ok (.tuple #[p.2 x, A])) :
    ∀ x, Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (DT (k + 2)) (Term.list (ps.map Prod.fst)) (.tuple #[x, A]) CF0 =
      .ok (.tuple #[ps.foldl (fun y p => p.2 y) x, A]) := by
  induction ps with
  | nil =>
    intro x
    rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
    simp [CF0, Erlang.erlang.«is_function/2»]
  | cons p ps ih =>
    intro x
    rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
    have hp := hps p (List.mem_cons_self) x
    simp only [DT] at hp
    simp only [List.map_cons, DT, CF0,
      Erlang.program.«Elixir.Crux.Expression.RewriteRule:-compose_walker/1-fun-0-/2».pure,
      «-compose_walker/1-fun-0-/2», hp, bind, Except.bind, List.foldl_cons]
    exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _

theorem compose_eq {k : Nat} {A : Term} (ps : List (Term × (Term → Term)))
    (hps : ∀ p ∈ ps, ∀ x, (DT (k + 1)).pure p.1 #[x, A] = .ok (.tuple #[p.2 x, A])) (x : Term) :
    (DT (k + 3)).pure (.function false "Elixir.Crux.Expression.RewriteRule" "-compose_walker/1-fun-1-" 2
      #[Term.list (ps.map Prod.fst)]) #[x, A] = .ok (.tuple #[ps.foldl (fun y p => p.2 y) x, A]) := by
  simp only [DT, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-compose_walker/1-fun-1-/2».pure]
  unfold «-compose_walker/1-fun-1-/3»
  have := compose_foldl ps hps x
  simp only [DT, CF0] at this
  simp [Elixir.Enum.«reduce/3», this]

/-! ## What `simplify/1`'s chunk computes -/

noncomputable def fOf (wk : Term → Except Exception Term) (h : ∀ x, Shrinks (wk x) x) (x : Term) : Term :=
  Classical.choose (h x)

theorem fOf_spec (wk : Term → Except Exception Term) (h : ∀ x, Shrinks (wk x) x) (x : Term) :
    wk x = .ok (fOf wk h x) ∧ Shr msz x (fOf wk h x) := Classical.choose_spec (h x)

theorem fOf_good {wk : Term → Except Exception Term} (h : ∀ x, Shrinks (wk x) x)
    (hs : ∀ x env, Sound (wk x) x env) (x : Term) : Good msz x (fOf wk h x) :=
  ⟨ev_of_sound (fOf_spec wk h x).1 (hs x), (fOf_spec wk h x).2⟩

theorem hU_DT (k : Nat) : ∀ x, (DT k).pure uniqFun #[x] = .ok x :=
  fun x => Erlang.program.«Elixir.Enum:-uniq/1-fun-0-/1».pure k x
theorem hW_DT (k : Nat) : ∀ op a b, (DT k).pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]) :=
  fun op a b => Erlang.program.«Elixir.Crux.Expression.RewriteRule.IdempotentLaw:-walk/1-fun-0-/2».pure k op a b

noncomputable def fSidem (x : Term) : Term := Classical.choose (idempotent_shrinks (DT 0) (hU_DT 0) (hW_DT 0) x)

theorem fSidem_walk (k : Nat) (x : Term) : IdempotentLaw.«walk/1» (DT k) x = .ok (fSidem x) := by
  rw [idempotent_indep (DT k) (DT 0) (hU_DT k) (hW_DT k) (hU_DT 0) (hW_DT 0)]
  exact (Classical.choose_spec (idempotent_shrinks (DT 0) (hU_DT 0) (hW_DT 0) x)).1

theorem fSidem_good (x : Term) : Good msz x (fSidem x) := by
  refine ⟨fun env => ?_, (Classical.choose_spec (idempotent_shrinks (DT 0) (hU_DT 0) (hW_DT 0) x)).2⟩
  obtain ⟨w, hw, e⟩ := idempotent_sound (DT 0) (hU_DT 0) (hW_DT 0) x env
  rw [fSidem_walk 0] at hw; cases hw; exact e

noncomputable def fSneg : Term → Term := fOf NegationLaw.«walk/1» negation_shrinks_msz
noncomputable def fSid : Term → Term := fOf IdentityLaw.«walk/1» identity_shrinks
noncomputable def fSann : Term → Term := fOf AnnihilatorLaw.«walk/1» annihilator_shrinks
noncomputable def fSabs : Term → Term := fOf AbsorptionLaw.«walk/1» absorption_shrinks
noncomputable def fSasc : Term → Term := fOf AssociativityLaw.«walk/1» associativity_shrinks
noncomputable def fSdbs : Term → Term := fOf DistributivityBasedSimplificationLaw.«walk/1» dbs_shrinks
noncomputable def fScmp : Term → Term := fOf ComplementLaw.«walk/1» complement_shrinks
noncomputable def fStau : Term → Term := fOf TautologyLaw.«walk/1» tautology_shrinks
noncomputable def fScon : Term → Term := fOf ConsensusTheorem.«walk/1» consensus_shrinks
noncomputable def fSunr : Term → Term := fOf UnitResolution.«walk/1» unit_resolution_shrinks

/-- The rules of `simplify/1`, each with its walker and what it computes. -/
noncomputable def PS : List (Term × (Term → Term)) := [
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw"), fSneg),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.IdentityLaw"), fSid),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.AnnihilatorLaw"), fSann),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.IdempotentLaw"), fSidem),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.AbsorptionLaw"), fSabs),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.AssociativityLaw"), fSasc),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw"), fSdbs),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.ComplementLaw"), fScmp),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.TautologyLaw"), fStau),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.ConsensusTheorem"), fScon),
  (W0 (.atom "Elixir.Crux.Expression.RewriteRule.UnitResolution"), fSunr)]

noncomputable def fS (x : Term) : Term := PS.foldl (fun y p => p.2 y) x

theorem PS_good : ∀ p ∈ PS, ∀ x, Good msz x (p.2 x) := by
  intro p hp x
  simp only [PS, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fOf_good negation_shrinks_msz (fun x env => negation_sound x env) x
  · exact fOf_good identity_shrinks (fun x env => identity_sound x env) x
  · exact fOf_good annihilator_shrinks (fun x env => annihilator_sound x env) x
  · exact fSidem_good x
  · exact fOf_good absorption_shrinks (fun x env => absorption_sound x env) x
  · exact fOf_good associativity_shrinks (fun x env => associativity_sound x env) x
  · exact fOf_good dbs_shrinks (fun x env => distributivity_based_simplification_sound x env) x
  · exact fOf_good complement_shrinks (fun x env => complement_sound x env) x
  · exact fOf_good tautology_shrinks (fun x env => tautology_sound x env) x
  · exact fOf_good consensus_shrinks (fun x env => consensus_theorem_sound x env) x
  · exact fOf_good unit_resolution_shrinks (fun x env => unit_resolution_sound x env) x

theorem foldl_good (ps : List (Term × (Term → Term))) (h : ∀ p ∈ ps, ∀ x, Good msz x (p.2 x)) :
    ∀ x, Good msz x (ps.foldl (fun y p => p.2 y) x) := by
  induction ps with
  | nil => intro x; exact ⟨fun _ => rfl, .inl rfl⟩
  | cons p ps ih =>
    intro x
    simp only [List.foldl_cons]
    exact (h p List.mem_cons_self x).trans (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _)

theorem fS_good (x : Term) : Good msz x (fS x) := foldl_good PS PS_good x

theorem PS_walk (k : Nat) : ∀ p ∈ PS, ∀ x, (DT (k + 2)).pure p.1 #[x, A1] = .ok (.tuple #[p.2 x, A1]) := by
  intro p hp x
  simp only [PS, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact walkS_NegationLaw (k + 1) x _ (fOf_spec _ negation_shrinks_msz x).1
  · exact walkS_IdentityLaw (k + 1) x _ (fOf_spec _ identity_shrinks x).1
  · exact walkS_AnnihilatorLaw (k + 1) x _ (fOf_spec _ annihilator_shrinks x).1
  · exact walkS_IdempotentLaw k x _ (fSidem_walk k x)
  · exact walkS_AbsorptionLaw (k + 1) x _ (fOf_spec _ absorption_shrinks x).1
  · exact walkS_AssociativityLaw (k + 1) x _ (fOf_spec _ associativity_shrinks x).1
  · exact walkS_DistributivityBasedSimplificationLaw (k + 1) x _ (fOf_spec _ dbs_shrinks x).1
  · exact walkS_ComplementLaw (k + 1) x _ (fOf_spec _ complement_shrinks x).1
  · exact walkS_TautologyLaw (k + 1) x _ (fOf_spec _ tautology_shrinks x).1
  · exact walkS_ConsensusTheorem (k + 1) x _ (fOf_spec _ consensus_shrinks x).1
  · exact walkS_UnitResolution (k + 1) x _ (fOf_spec _ unit_resolution_shrinks x).1

theorem WS_eq (k : Nat) (x : Term) : (DT (k + 4)).pure WS #[x, A1] = .ok (.tuple #[fS x, A1]) :=
  compose_eq (k := k + 1) PS (PS_walk k) x

theorem apply_simp (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 5)) (Term.list SIMP) (.tuple #[x, A1]) = .ok (.tuple #[pw fS x, A1]) := by
  rw [show k + 5 = (k + 3) + 2 from rfl, simp_chunk]
  exact postwalk_eq (WS_eq k) x

/-! ## `simplify/1` -/

set_option maxRecDepth 100000 in
theorem simplify_of {k : Nat} {e r A : Term}
    (h : «apply_chunk_with_reapplication/2» (DT (k + 3)) (Term.list SIMP) (.tuple #[e, A1]) = .ok (.tuple #[r, A])) :
    Elixir.Crux.Expression.«simplify/1» (DT (k + 4)) e = .ok r := by
  unfold Elixir.Crux.Expression.«simplify/1» «apply/2»
  have i := simp_init (k + 3)
  have c := simp_chunks (k + 1)
  simp only [SIMP] at i c h
  simp only [bind, Except.bind, i, c]
  simp only [DT] at h
  simp [Elixir.Enum.«reduce/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
    Erlang.program.«Elixir.Crux.Expression.RewriteRule:apply_chunk_with_reapplication/2».pure, h,
    Erlang.erlang.«is_list/1», Erlang.erlang.«is_function/2»]

/-- `simplify/1` returns, at any depth past a bound set by its input's size,
and means what its input means. -/
theorem simplify_sound (e : Term) : ∃ bound, ∀ depth, bound ≤ depth →
    ∃ r, Elixir.Crux.Expression.«simplify/1» (DT depth) e = .ok r ∧ ∀ env, ev r env = ev e env := by
  refine ⟨msz e + 7, fun depth hd => ⟨loop (pw fS) (msz e) e, ?_, fun env => ?_⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, depth = k + 4 := ⟨depth - 4, by omega⟩
    refine simplify_of (A := A1) ?_
    exact reapply_eq (c := 5) (fun d hd x => by
        obtain ⟨j, rfl⟩ : ∃ j, d = j + 5 := ⟨d - 5, by omega⟩
        exact apply_simp j x)
      (fun x => (pw_good msz_mono fS_good x).2)
      (fun d hd => by obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩; exact simp_needs j)
      (msz e) e (k + 2) (Nat.le_refl _) (by omega)
  · rw [loop_ev (fun x env => (pw_good msz_mono fS_good x).1 env)]

theorem simplify_law (expr env : Term) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «simplify_preserves_meaning:ensures/2» Erlang.program.fun_table depth expr env = .ok Term.true := by
  obtain ⟨bound, h⟩ := simplify_sound expr
  refine ⟨bound, fun depth hd => ?_⟩
  obtain ⟨r, hr, he⟩ := h depth hd
  exact law_of ⟨r, hr, he env⟩

end Elixir.Crux.Laws.RewriteRuleLawsTest
