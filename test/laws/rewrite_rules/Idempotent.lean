-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Rules
public import Elixir.Crux.Laws.RewriteRuleLawsTest
public import Erlang.program
public meta import Lean

/-!
Soundness of `IdempotentLaw`: `gather/2` flattens a chain of one operator,
`Enum.uniq/1` drops only elements exactly equal to one it keeps, and
`Enum.reduce/2` folds the rest back up, so the result evaluates like the input.

`walk/1` calls two closures through the dispatcher: the identity that
`Enum.uniq/1` passes to `uniq_by/2`, and its own `&{op, &2, &1}`. Both are pure
table entries, so the law holds at every call depth.
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Laws.Reference

/-- The identity closure `Enum.uniq/1` passes to `uniq_by/2`. -/
def uniqFun : Term := .function false "Elixir.Enum" "-uniq/1-fun-0-" 1 #[]

/-- Every key a map binds is bound to `true`, as in `Enum.uniq`'s set of seen values. -/
def AllTrue (entries : List (Term × Term)) : Prop :=
  ∀ q, Term.mapLookup entries q = none ∨ Term.mapLookup entries q = some (.atom "true")

theorem CE_refl (x : Term) : CE x x := Term.compareExact_self x

theorem uniq_list_spec (D : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x) (xs : List Term) :
    ∀ entries : List (Term × Term), AllTrue entries → ∃ us,
      Elixir.Enum.«uniq_list/3» D (Term.list xs) (.map entries) uniqFun = .ok (Term.list us) ∧
        (∀ y ∈ us, y ∈ xs) ∧
        (∀ x ∈ xs, (∃ y ∈ us, CE x y) ∨ Term.mapLookup entries x ≠ none) := by
  induction xs with
  | nil =>
    intro entries _
    exact ⟨[], by rw [Elixir.Enum.«uniq_list/3».eq_def]; rfl, by simp, by simp⟩
  | cons x xs ih =>
    intro entries all
    rw [Elixir.Enum.«uniq_list/3».eq_def]
    simp only [hU, bind, Except.bind, Term.getMapKeys_single]
    rcases all x with miss | hit
    · obtain ⟨us, hu, sub, cov⟩ := ih (Term.mapPut x (.atom "true") entries) (by
        intro q
        rw [Term.mapLookup_mapPut]
        split
        · exact Or.inr rfl
        · exact all q)
      refine ⟨x :: us, ?_, ?_, ?_⟩
      · simp [miss, Erlang.erlang.«is_map/1», Erlang.maps.«put/3», Term.true, hu]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub y hy)
      · intro x' hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact Or.inl ⟨x', List.mem_cons_self, CE_refl x'⟩
        · rcases cov x' hx' with ⟨y, hy, c⟩ | key
          · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, c⟩
          · rw [Term.mapLookup_mapPut] at key
            split at key
            · rename_i c
              exact Or.inl ⟨x, List.mem_cons_self, c⟩
            · exact Or.inr key
    · obtain ⟨us, hu, sub, cov⟩ := ih entries all
      refine ⟨us, ?_, fun y hy => List.mem_cons_of_mem _ (sub y hy), ?_⟩
      · simp [hit, hu]
      · intro x' hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact Or.inr (by simp [hit])
        · exact cov x' hx'


theorem append_list (xs ys : List Term) :
    Erlang.erlang.«++/2» (Term.list xs) (Term.list ys) = .ok (Term.list (xs ++ ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Erlang.erlang.«++/2», ih]

theorem is_list_list (xs : List Term) : Erlang.erlang.«is_list/1» (Term.list xs) = .ok Term.true := by
  cases xs <;> rfl

theorem concat_spec (D : Dispatcher) (xs ys : List Term) :
    Elixir.Enum.«concat/2» D (Term.list xs) (Term.list ys) = .ok (Term.list (xs ++ ys)) := by
  rw [Elixir.Enum.«concat/2».eq_def]
  simp [is_list_list, Lynx.Except.andAlso, append_list]

theorem length_list (zs : List Term) : Erlang.erlang.«length/1» (Term.list zs) = .ok (.integer zs.length) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [Erlang.erlang.«length/1», ih]

theorem count_spec (D : Dispatcher) (xs : List Term) :
    Elixir.Enum.«count/1» D (Term.list xs) = .ok (.integer xs.length) := by
  rw [Elixir.Enum.«count/1».eq_def]
  simp [is_list_list, length_list]

theorem uniq_spec (D : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x) (xs : List Term) :
    ∃ us, Elixir.Enum.«uniq/1» D (Term.list xs) = .ok (Term.list us) ∧
      (∀ y ∈ us, y ∈ xs) ∧ (∀ x ∈ xs, ∃ y ∈ us, CE x y) := by
  obtain ⟨us, hu, sub, cov⟩ := uniq_list_spec D hU xs [] (by intro q; simp [Term.mapLookup])
  refine ⟨us, ?_, sub, fun x hx => (cov x hx).resolve_right (by simp [Term.mapLookup])⟩
  show Elixir.Enum.«uniq_by/2» D (Term.list xs) uniqFun = _
  rw [Elixir.Enum.«uniq_by/2».eq_def]
  simp only [is_list_list, Lynx.Except.guard_ok, Term.true]
  exact hu

open Elixir.Crux.Expression.RewriteRule

noncomputable def opL (isAnd : Bool) (env : Term) (xs : List Term) : Bool :=
  if isAnd then xs.all (ev · env) else xs.any (ev · env)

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

/-- The closure `&{op, &2, &1}` that `walk/1` folds the kept elements with. -/
def opFun (op : Term) : Term :=
  .function false "Elixir.Crux.Expression.RewriteRule.IdempotentLaw" "-walk/1-fun-0-" 2 #[op]

theorem foldl_spec (D : Dispatcher) (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (isAnd : Bool) (env : Term) (rest : List Term) : ∀ acc, ∃ r,
    Elixir.Enum.«-reduce/2-lists^foldl/2-/3» D (Term.list rest) acc (opFun (opAtom isAnd)) = .ok r ∧
      ev r env = opL isAnd env (acc :: rest) := by
  induction rest with
  | nil =>
    intro acc
    refine ⟨acc, ?_, (opL_singleton _ _ _).symm⟩
    rw [Elixir.Enum.«-reduce/2-lists^foldl/2-/3».eq_def]
    simp [opFun, Erlang.erlang.«is_function/2»]
  | cons h t ih =>
    intro acc
    obtain ⟨r, hr, er⟩ := ih (.tuple #[opAtom isAnd, acc, h])
    refine ⟨r, ?_, ?_⟩
    · rw [Elixir.Enum.«-reduce/2-lists^foldl/2-/3».eq_def]
      simp only [hW, bind, Except.bind]
      exact hr
    · rw [er]
      have := ev_op isAnd acc h env
      cases isAnd <;> simp_all [opL, Bool.and_assoc, Bool.or_assoc] <;> rfl

theorem reduce_spec (D : Dispatcher) (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a]))
    (isAnd : Bool) (env h : Term) (t : List Term) : ∃ r,
    Elixir.Enum.«reduce/2» D (Term.list (h :: t)) (opFun (opAtom isAnd)) = .ok r ∧
      ev r env = opL isAnd env (h :: t) := by
  obtain ⟨r, hr, er⟩ := foldl_spec D hW isAnd env t h
  refine ⟨r, ?_, er⟩
  rw [Elixir.Enum.«reduce/2».eq_def]
  simp only [is_list_list, Lynx.Except.guard_ok, Term.true]
  exact hr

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

set_option hygiene false in
/-- `walk` on `{op, l, r}` once `op` is known to be `opAtom isAnd`. -/
macro "idempotent_core" : tactic => `(tactic| (
  obtain ⟨xs, hx, nx, ex⟩ := gather_spec env l (opAtom isAnd) isAnd rfl
  obtain ⟨ys, hy, ny, ey⟩ := gather_spec env r (opAtom isAnd) isAnd rfl
  obtain ⟨us, hu, sub, cov⟩ := uniq_spec D hU (xs ++ ys)
  have sem : opL isAnd env us = ev (.tuple ⟨[opAtom isAnd, l, r]⟩) env := by
    rw [opL_congr isAnd env sub cov, opL_append, ex, ey, ev_op]
  simp only [hx, hy, concat_spec, hu, count_spec, bind, Except.bind]
  rcases us with _ | ⟨s, _ | ⟨s2, t⟩⟩
  · exfalso
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs nx
    obtain ⟨y, hy, -⟩ := cov x (List.mem_append_left _ hx)
    simp at hy
  · exact ⟨s, rfl, by rw [← sem, opL_singleton]⟩
  · obtain ⟨w, hw, ew⟩ := reduce_spec D hW isAnd env s (s2 :: t)
    simp only [Term.list_cons, bind, Except.bind, Erlang.erlang.«==/2_integers»] at hw ⊢
    split
    · exact ⟨w, by simpa [opFun, pure, Except.pure] using hw, by rw [ew, sem]⟩
    · exact ⟨_, rfl, rfl⟩
    · exfalso
      rename_i hfalse htrue
      split at hfalse <;> simp_all [Term.true, Term.false]))

theorem idempotent_sound (D : Dispatcher) (hU : ∀ x, D.pure uniqFun #[x] = .ok x)
    (hW : ∀ op a b, D.pure (opFun op) #[a, b] = .ok (.tuple #[op, b, a])) (e env : Term) :
    ∃ w, IdempotentLaw.«walk/1» D e = .ok w ∧ ev w env = ev e env := by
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

/-- The law at every call depth: both closures are pure table entries, so
calling them consumes none. -/
theorem idempotent_law_holds (expr env : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «idempotent_law:ensures/2» Erlang.program.fun_table depth expr env =
        .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  exact law_of (idempotent_sound _
    (fun x => Erlang.program.«Elixir.Enum:-uniq/1-fun-0-/1».pure depth x)
    (fun op a b => Erlang.program.«Elixir.Crux.Expression.RewriteRule.IdempotentLaw:-walk/1-fun-0-/2».pure depth op a b)
    expr env)

end Elixir.Crux.Laws.RewriteRuleLawsTest
