-- SPDX-FileCopyrightText: 2025 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Eval
public meta import Lean

/-!
Soundness of `IdempotentLaw`: `gather/2` flattens a chain of one operator,
`Crux.Lists.uniq/1` drops only elements exactly equal to one it keeps, and
`rebuild/3` folds the rest back up, so the result evaluates like the input.
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Expression.RewriteRule

/-- `and` (`isAnd`) or `or` folded over a list of expressions. -/
noncomputable def opL (isAnd : Bool) (env : Term) (xs : List Term) : Bool :=
  if isAnd then xs.all (ev · env) else xs.any (ev · env)

theorem append_list (xs ys : List Term) :
    Erlang.erlang.«++/2» (Term.list xs) (Term.list ys) = .ok (Term.list (xs ++ ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Erlang.erlang.«++/2», ih]

/-- The operator atom `isAnd` stands for. -/
def opAtom (isAnd : Bool) : Term := if isAnd then .atom "and" else .atom "or"

theorem opL_singleton (isAnd : Bool) (env x : Term) : opL isAnd env [x] = ev x env := by
  cases isAnd <;> simp [opL]

theorem opL_append (isAnd : Bool) (env : Term) (xs ys : List Term) :
    opL isAnd env (xs ++ ys) = (if isAnd then (opL isAnd env xs && opL isAnd env ys)
      else (opL isAnd env xs || opL isAnd env ys)) := by
  cases isAnd <;> simp [opL, List.all_append, List.any_append]

theorem ev_op (isAnd : Bool) (l r env : Term) :
    ev (.tuple ⟨[opAtom isAnd, l, r]⟩) env =
      (if isAnd then (ev l env && ev r env) else (ev l env || ev r env)) := by
  cases isAnd
  · exact ev_or l r env
  · exact ev_and l r env

theorem gather_spec (env x op : Term) (isAnd : Bool) (hop : op = opAtom isAnd) :
    ∃ xs, IdempotentLaw.«gather/2» x op = .ok (Term.list xs) ∧ xs ≠ [] ∧
      opL isAnd env xs = ev x env := by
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
        · simp [g', Term.true, hx, hy, append_list]
        · rw [opL_append, ex, ey, ev_op]
      · have g' : ¬Term.compareExact (Term.fuel (opAtom isAnd) op') (opAtom isAnd) op' = .eq := by
          simpa [Term.equalExact_eq_decide] using g
        refine ⟨[.tuple ⟨[op', l, r]⟩], ?_, by simp, opL_singleton _ _ _⟩
        simp [g', Term.false]
    · exact ⟨[_], rfl, by simp, opL_singleton _ _ _⟩

/-- `x` is exactly equal to some key in a map's entries. -/
def IsKey (x : Term) (entries : List (Term × Term)) : Prop :=
  entries.any (fun e => Term.equalExact (Term.fuel x e.1) x e.1) = true

theorem CE_refl (x : Term) : CE x x := Term.compareExact_self x

theorem uniq_spec (xs : List Term) : ∀ entries : List (Term × Term), ∃ us,
    Elixir.Crux.Lists.«uniq/2» (Term.list xs) (.map entries) = .ok (Term.list us) ∧
      (∀ y ∈ us, y ∈ xs) ∧ (∀ x ∈ xs, (∃ y ∈ us, CE x y) ∨ IsKey x entries) := by
  induction xs with
  | nil =>
    intro entries
    exact ⟨[], by rw [Elixir.Crux.Lists.«uniq/2».eq_def]; rfl, by simp, by simp⟩
  | cons x xs ih =>
    intro entries
    rw [Elixir.Crux.Lists.«uniq/2».eq_def]
    simp only [Except.guard_ok, Erlang.erlang.«is_map_key/2»]
    by_cases k : IsKey x entries
    · obtain ⟨us, hu, sub, cov⟩ := ih entries
      refine ⟨us, ?_, fun y hy => List.mem_cons_of_mem _ (sub y hy), ?_⟩
      · unfold IsKey at k
        rw [ite_eq_left k]
        exact hu
      · intro x' hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact Or.inr k
        · exact cov x' hx'
    · obtain ⟨us, hu, sub, cov⟩ := ih ((x, .atom "true") :: entries)
      refine ⟨x :: us, ?_, ?_, ?_⟩
      · unfold IsKey at k
        rw [ite_eq_right k]
        simp [Erlang.erlang.«is_map/1», Erlang.maps.«put/3», hu, Term.true]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub y hy)
      · intro x' hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact Or.inl ⟨x', List.mem_cons_self, CE_refl x'⟩
        · rcases cov x' hx' with ⟨y, hy, c⟩ | key
          · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, c⟩
          · unfold IsKey at key
            simp only [List.any_cons, Bool.or_eq_true] at key
            rcases key with c | key
            · exact Or.inl ⟨x, List.mem_cons_self, CE_of_guard c⟩
            · exact Or.inr key

theorem opL_congr (isAnd : Bool) (env : Term) {xs us : List Term} (sub : ∀ y ∈ us, y ∈ xs)
    (cov : ∀ x ∈ xs, ∃ y ∈ us, CE x y) : opL isAnd env us = opL isAnd env xs := by
  cases isAnd
  · show us.any (ev · env) = xs.any (ev · env)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨y, hy, e⟩; exact ⟨y, sub y hy, e⟩
    · rintro ⟨x, hx, e⟩
      obtain ⟨y, hy, c⟩ := cov x hx
      exact ⟨y, hy, (ev_congr env c) ▸ e⟩
  · show us.all (ev · env) = xs.all (ev · env)
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h x hx
      obtain ⟨y, hy, c⟩ := cov x hx
      rw [ev_congr env c]; exact h y hy
    · intro h y hy; exact h y (sub y hy)

theorem rebuild_spec (isAnd : Bool) (env : Term) (rest : List Term) : ∀ acc, ∃ r,
    IdempotentLaw.«rebuild/3» (Term.list rest) (opAtom isAnd) acc = .ok r ∧
      ev r env = opL isAnd env (acc :: rest) := by
  induction rest with
  | nil =>
    intro acc
    exact ⟨acc, by rw [IdempotentLaw.«rebuild/3».eq_def]; rfl, (opL_singleton _ _ _).symm⟩
  | cons h t ih =>
    intro acc
    obtain ⟨r, hr, er⟩ := ih (.tuple #[opAtom isAnd, acc, h])
    refine ⟨r, by rw [IdempotentLaw.«rebuild/3».eq_def]; exact hr, ?_⟩
    rw [er]
    have := ev_op isAnd acc h env
    cases isAnd <;> simp_all [opL, Bool.and_assoc, Bool.or_assoc] <;> rfl

theorem length_list (zs : List Term) : Erlang.erlang.«length/1» (Term.list zs) = .ok (.integer zs.length) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [Erlang.erlang.«length/1», ih]

set_option hygiene false in
/-- `walk` on `{op, l, r}` once `op` is known to be `opAtom isAnd`. -/
macro "idempotent_core" : tactic => `(tactic| (
  obtain ⟨xs, hx, nx, ex⟩ := gather_spec env l (opAtom isAnd) isAnd rfl
  obtain ⟨ys, hy, ny, ey⟩ := gather_spec env r (opAtom isAnd) isAnd rfl
  obtain ⟨us, hu, sub, cov⟩ := uniq_spec (xs ++ ys) []
  have cov' : ∀ x ∈ xs ++ ys, ∃ y ∈ us, CE x y :=
    fun x hx => (cov x hx).resolve_right (by simp [IsKey])
  have sem : opL isAnd env us = ev (.tuple ⟨[opAtom isAnd, l, r]⟩) env := by
    rw [opL_congr isAnd env sub cov', opL_append, ex, ey, ev_op]
  have hu' : Elixir.Crux.Lists.«uniq/1» (Term.list (xs ++ ys)) = .ok (Term.list us) := hu
  simp only [hx, hy, append_list, hu', bind, Except.bind]
  rcases us with _ | ⟨s, _ | ⟨s2, t⟩⟩
  · exfalso
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs nx
    obtain ⟨y, hy, -⟩ := cov' x (List.mem_append_left _ hx)
    simp at hy
  · exact ⟨s, rfl, by rw [← sem, opL_singleton]⟩
  · obtain ⟨w, hw, ew⟩ := rebuild_spec isAnd env (s2 :: t) s
    simp only [Term.list_cons]
    simp only [length_list, Erlang.erlang.«length/1», bind, Except.bind, Erlang.erlang.«==/2_integers»]
    split
    · exact ⟨w, hw, by rw [ew, sem]⟩
    · exact ⟨_, rfl, rfl⟩
    · exfalso
      rename_i hfalse htrue
      split at hfalse <;> simp_all [Term.true, Term.false]))

theorem idempotent_sound (e env : Term) :
    ∃ w, IdempotentLaw.«walk/1» e = .ok w ∧ ev w env = ev e env := by
  rw [IdempotentLaw.«walk/1».eq_def]
  simp only [Except.guard_ok, Term.isMember_cons, Term.isMember_nil]
  split
  · rename_i op l r
    by_cases ha : Term.compareExact (op.fuel (Term.atom "and")) op (Term.atom "and") = .eq
    · rw [ite_eq_left ha]
      obtain ⟨isAnd, rfl⟩ : ∃ b, op = opAtom b := ⟨true, CE_atom (CE_symm ha)⟩
      idempotent_core
    · rw [ite_eq_right ha]
      by_cases ho : Term.compareExact (op.fuel (Term.atom "or")) op (Term.atom "or") = .eq
      · rw [ite_eq_left ho]
        obtain ⟨isAnd, rfl⟩ : ∃ b, op = opAtom b := ⟨false, CE_atom (CE_symm ho)⟩
        idempotent_core
      · rw [ite_eq_right ho]
        exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

end Elixir.Crux.Laws.RewriteRuleLawsTest
