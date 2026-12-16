-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Cnf
public import Elixir.Crux.Laws.RewriteRuleLawsTest
public import Erlang.program

/-!
`balance/1` means what its input means, one pass is enough, and the order of
an operation's operands does not matter.

`CommutativityLaw.walk/1` sorts an `and` or `or`'s two operands into term order
(`fCom`). Lynx models `:lists.sort/1` as a stable merge sort, which on two terms
swaps them only when the first sorts after the second (`sort_pair`). Swapping
operands keeps the meaning, since `and` and `or` are commutative.

`balance/1` is one `postwalk/3` pass of that walker (`balance_eq`), as the rule
asks for no rerun. A second pass changes nothing (`pw_com_idem`): the pass
sorts each node after its children, and sorting a sorted pair keeps it.

Swapping the operands at the root gives the same result under Erlang's `==`
(`fCom_swap`). Operands that sort both ways compare equal, as `1` and `1.0` do,
and the sort keeps their order, so the results differ only by swapping them,
which `==` does not see (`equal_T3_swap`).
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Laws.Reference
open Elixir.Crux.Expression.RewriteRule

/-! ## `CommutativityLaw` -/

/-- What `CommutativityLaw.walk/1` returns: an operation's operands in term order. -/
def fCom : Term → Term
  | .tuple ⟨[.atom "and", l, r]⟩ => if Term.sortLE l r then T3 "and" l r else T3 "and" r l
  | .tuple ⟨[.atom "or", l, r]⟩ => if Term.sortLE l r then T3 "or" l r else T3 "or" r l
  | x => x

theorem sort_pair (l r : Term) :
    Elixir.Enum.«sort/1» (Term.list [l, r]) =
      .ok (if Term.sortLE l r then Term.list [l, r] else Term.list [r, l]) := by
  simp only [Elixir.Enum.«sort/1», Lynx.Except.guard, Erlang.erlang.«is_list/1», Erlang.lists.«sort/1»]
  have hp : (Term.list [l, r]).properList? = some [l, r] := by simp [Term.properList?]
  simp only [hp, Term.sort]
  simp only [Term.sortLevels, Term.mergeAscending_eq, List.length, List.take, List.drop]
  simp only [List.cons_merge_cons, List.merge_right, List.nil_merge]
  split <;> simp

theorem com_walk (x : Term) : CommutativityLaw.«walk/1» x = .ok (fCom x) := by
  unfold CommutativityLaw.«walk/1»
  split
  · rename_i l r
    rw [sort_pair]
    by_cases h : Term.sortLE l r = true <;> simp [h, fCom, Term.list] <;> rfl
  · rename_i l r
    rw [sort_pair]
    by_cases h : Term.sortLE l r = true <;> simp [h, fCom, Term.list] <;> rfl
  · rename_i h1 h2
    unfold fCom
    split
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _ _)
    · rfl

theorem fCom_not (e : Term) : fCom (T2 e) = T2 e := by simp [fCom]

theorem fCom_ev (x env : Term) : ev (fCom x) env = ev x env := by
  unfold fCom
  split
  · split
    · rfl
    · simp only [ev_and]; exact Bool.and_comm _ _
  · split
    · rfl
    · simp only [ev_or]; exact Bool.or_comm _ _
  · rfl

theorem commutativity_sound (x env : Term) : Sound (CommutativityLaw.«walk/1» x) x env :=
  ⟨_, com_walk x, fCom_ev x env⟩

/-! ## `balance/1` -/

theorem pw_ev {f : Term → Term} (hf : ∀ x env, ev (f x) env = ev x env) (e env : Term) :
    ev (pw f e) env = ev e env := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr => simp only [pw]; rw [hf, ev_and, ev_and, ihl, ihr]
  | case2 l r ihl ihr => simp only [pw]; rw [hf, ev_or, ev_or, ihl, ihr]
  | case3 e ih => simp only [pw]; rw [hf, ev_not, ev_not, ih]
  | case4 => simp only [pw]; exact hf _ _
  | case5 => simp only [pw]; exact hf _ _
  | case6 v h1 h2 h3 h4 h5 =>
    have : pw f v = f v := by
      unfold pw
      split
      · exact absurd rfl (h1 _ _)
      · exact absurd rfl (h2 _ _)
      · exact absurd rfl (h3 _)
      · rfl
    rw [this]; exact hf v env

def COM : Term := .atom "Elixir.Crux.Expression.RewriteRule.CommutativityLaw"

/-- The accumulator map `apply/2` starts `balance/1` with. -/
def AC : Term := .map [(COM, .atom "nil")]

theorem walker_com (k : Nat) (x : Term) :
    (DT (k + 1)).pure (W0 COM) #[x, AC] = .ok (.tuple #[fCom x, AC]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.CommutativityLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.CommutativityLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, COM, List.length, r]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.CommutativityLaw:walk_stateful/2»,
    CommutativityLaw.«walk_stateful/2», com_walk, Erlang.erlang.«is_map/1», AC, COM, Erlang.maps.«put/3»,
    Term.mapPut, Elixir.Map.«get/2», Elixir.Map.«get/3», Term.getMapKeys]

set_option maxRecDepth 100000 in
theorem chunk_com (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 1)) (Term.list [COM]) (.tuple #[x, AC]) =
      Elixir.Crux.Expression.Walk.«postwalk/3» (DT (k + 1)) x AC (W0 COM) := by
  rfl

set_option maxRecDepth 100000 in
theorem needs_com (k : Nat) : «chunk_needs_reapplication?/1» (DT (k + 2)) (Term.list [COM]) = .ok Term.false := by
  rfl

set_option maxRecDepth 100000 in
/-- `balance/1` is one `postwalk/3` pass of `CommutativityLaw`. -/
theorem balance_eq (k : Nat) (e : Term) :
    Elixir.Crux.Expression.«balance/1» (DT (k + 4)) e = .ok (pw fCom e) := by
  have h := reapply_once (by rw [chunk_com]; exact postwalk_eq (walker_com (k + 1)) e) (needs_com k)
  unfold Elixir.Crux.Expression.«balance/1» «apply/2»
  have i : «initialize_accumulator_map/1» (DT (k + 4)) (Term.list [COM]) = .ok AC := by rfl
  have c : «chunk_rules/1» (DT (k + 4)) (Term.list [COM]) = .ok (Term.list [Term.list [COM]]) := by rfl
  simp only [COM] at i c h
  simp only [bind, Except.bind, i, c]
  simp only [DT] at h
  simp [Elixir.Enum.«reduce/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
    Erlang.program.«Elixir.Crux.Expression.RewriteRule:apply_chunk_with_reapplication/2».pure, h,
    Erlang.erlang.«is_list/1», Erlang.erlang.«is_function/2»]

theorem balance_law (expr env : Term) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «balance_preserves_meaning:ensures/2» Erlang.program.fun_table depth expr env = .ok Term.true := by
  refine ⟨4, fun depth hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, depth = k + 4 := ⟨depth - 4, by omega⟩
  exact law_of ⟨_, balance_eq k expr, pw_ev fCom_ev expr env⟩

/-! ## One pass is enough -/

theorem sortLE_of_not {a b : Term} (h : ¬ Term.sortLE a b = true) : Term.sortLE b a = true := by
  have := Term.sortLE_total a b
  simp_all

theorem pw_com_var {v : Term} (h1 : ∀ l r, v ≠ T3 "and" l r) (h2 : ∀ l r, v ≠ T3 "or" l r)
    (h3 : ∀ e, v ≠ T2 e) : pw fCom v = v := by
  have hf : fCom v = v := by
    unfold fCom
    split
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _ _)
    · rfl
  unfold pw
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · exact absurd rfl (h3 _)
  · exact hf

theorem pw_com_idem (e : Term) : pw fCom (pw fCom e) = pw fCom e := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    simp only [pw, fCom]
    split
    · simp only [pw, fCom, *, ite_true]
    · rename_i h
      simp only [pw, fCom, ihl, ihr, sortLE_of_not h, ite_true]
  | case2 l r ihl ihr =>
    simp only [pw, fCom]
    split
    · simp only [pw, fCom, *, ite_true]
    · rename_i h
      simp only [pw, fCom, ihl, ihr, sortLE_of_not h, ite_true]
  | case3 e ih => simp only [pw, fCom_not, ih]
  | case4 => simp [pw, fCom]
  | case5 => simp [pw, fCom]
  | case6 v h1 h2 h3 h4 h5 => rw [pw_com_var h1 h2 h3, pw_com_var h1 h2 h3]

theorem balance_idempotent_law (expr : Term) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «balance_is_idempotent:ensures/1» Erlang.program.fun_table depth expr = .ok Term.true := by
  refine ⟨4, fun depth hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, depth = k + 4 := ⟨depth - 4, by omega⟩
  show (do
    let x ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) expr
    let y ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) x
    let z ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) expr
    Erlang.erlang.«==/2» y z) = _
  simp only [balance_eq, bind, Except.bind, pw_com_idem]
  simp [Erlang.erlang.«==/2»]

/-! ## Operand order does not matter -/

theorem equal_of_fuel {n : Nat} {a b : Term} (hn : Term.fuel a b ≤ n) (h : Term.equal (Term.fuel a b) a b = true) :
    Term.equal n a b = true := by
  rw [Term.equal_iff] at h ⊢
  rwa [Term.compare_fuel hn]

/-- Sorted both ways, two terms compare equal, as `1` and `1.0` do. -/
theorem compare_eq_of_sortLE {a b : Term} (ab : Term.sortLE a b = true) (ba : Term.sortLE b a = true) :
    Term.compare (Term.fuel a b) a b = .eq := by
  simp only [Term.sortLE] at ab ba
  cases h : Term.compare (Term.fuel a b) a b
  · rw [Term.compare_gt_of_lt h] at ba; simp at ba
  · rfl
  · rw [h] at ab; simp at ab

/-- Swapping operands that compare equal leaves an operation equal under `==`. -/
theorem equal_T3_swap (s : String) {a b : Term} (h : Term.compare (Term.fuel a b) a b = .eq) :
    Term.equal (Term.fuel (T3 s a b) (T3 s b a)) (T3 s a b) (T3 s b a) = true := by
  have hf : Term.fuel (T3 s a b) (T3 s b a) = Term.fuel a b + 1 := by
    simp only [Term.fuel, nesting_T3]; omega
  have ab : Term.equal (Term.fuel a b + 0) a b = true :=
    equal_of_fuel (by omega) ((Term.equal_iff _ a b).2 h)
  have ba : Term.equal (Term.fuel a b + 0) b a = true :=
    equal_of_fuel (by simp only [Term.fuel]; omega) ((Term.equal_iff _ b a).2 (Term.compare_eq_symm h))
  have ss : Term.equal (Term.fuel a b + 0) (.atom s) (.atom s) = true :=
    equal_of_fuel (by simp only [Term.fuel, Term.nesting]; omega) (equal_self' _)
  rw [hf]
  simp only [Nat.add_zero] at ab ba ss
  simp only [Term.equal, Term.Compare.equalStep, Term.Compare.equalLists, ab, ba, ss, Bool.and_true]

theorem fCom_T3 {s : String} (hs : s = "and" ∨ s = "or") (a b : Term) :
    fCom (T3 s a b) = if Term.sortLE a b then T3 s a b else T3 s b a := by
  rcases hs with rfl | rfl <;> rfl

theorem fCom_swap {s : String} (hs : s = "and" ∨ s = "or") (a b : Term) :
    Term.equal (Term.fuel (fCom (T3 s a b)) (fCom (T3 s b a))) (fCom (T3 s a b)) (fCom (T3 s b a)) = true := by
  rw [fCom_T3 hs, fCom_T3 hs]
  by_cases ab : Term.sortLE a b = true
  · by_cases ba : Term.sortLE b a = true
    · simp only [ab, ba, ite_true]
      exact equal_T3_swap s (compare_eq_of_sortLE ab ba)
    · simp only [ab, ba, ite_true, ite_false, Bool.false_eq_true]
      exact equal_self' _
  · simp only [ab, sortLE_of_not ab, ite_true, ite_false, Bool.false_eq_true]
    exact equal_self' _

theorem balance_swap_law (left right : Term) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «balance_ignores_operand_order:ensures/2» Erlang.program.fun_table depth left right =
      .ok Term.true := by
  refine ⟨4, fun depth hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, depth = k + 4 := ⟨depth - 4, by omega⟩
  show (do
    let x ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) (T3 "and" left right)
    let y ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) (T3 "and" right left)
    Lynx.Except.andAlso (Erlang.erlang.«==/2» x y) do
      let x ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) (T3 "or" left right)
      let y ← Elixir.Crux.Expression.«balance/1» (DT (k + 4)) (T3 "or" right left)
      Erlang.erlang.«==/2» x y) = _
  have ha := fCom_swap (s := "and") (.inl rfl) (pw fCom left) (pw fCom right)
  have ho := fCom_swap (s := "or") (.inr rfl) (pw fCom left) (pw fCom right)
  simp only [balance_eq, bind, Except.bind, pw]
  simp only [Erlang.erlang.«==/2», ha, ho, Lynx.Except.andAlso, ite_true, bind, Except.bind]
  rfl

end Elixir.Crux.Laws.RewriteRuleLawsTest
