-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Rules
public import Elixir.Crux.Laws.RewriteRuleLawsTest
public import Erlang.program

/-!
`to_cnf/1` returns for every term, and means what its input means.

`RewriteRule.apply/2` splits `to_cnf/1`'s rules into three chunks: negation,
De Morgan's (rerun until nothing changes), and negation with distribution
(rerun until nothing changes). Each chunk is a `postwalk/3` pass (`pw`) whose
walker computes the rules' `walk/1`, so it means what its input means
(`pw_good`, from the rule laws in `Rules.lean`). A rerun chunk is `loop`, and it
stops because every pass that changes the expression shrinks a measure: `mDM`
for De Morgan's and `mND` for negation and distribution. The measures also
bound the call depth the reruns use.

The plumbing of `apply/2` on this fixed rule list (the accumulator map, the
chunks, which walker each chunk uses) is evaluated by `rfl`.
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.RewriteRuleLawsTest

open Elixir.Crux.Laws.Reference
open Elixir.Crux.Expression.RewriteRule

/-! ## Measures -/

/-- Decreases with every De Morgan rewrite. -/
def mDM : Term → Nat
  | .tuple ⟨[.atom "and", l, r]⟩ => mDM l + mDM r + 1
  | .tuple ⟨[.atom "or", l, r]⟩ => mDM l + mDM r + 1
  | .tuple ⟨[.atom "not", e]⟩ => 3 * mDM e
  | _ => 1

/-- Decreases with every negation and distributive rewrite. -/
def mND : Term → Nat
  | .tuple ⟨[.atom "and", l, r]⟩ => mND l + mND r + 1
  | .tuple ⟨[.atom "or", l, r]⟩ => mND l * mND r
  | .tuple ⟨[.atom "not", e]⟩ => mND e + 1
  | _ => 2

theorem mDM_pos (t : Term) : 1 ≤ mDM t := by
  induction t using «eval/2».induct <;> simp_all [mDM] <;> omega

theorem mND_two (t : Term) : 2 ≤ mND t := by
  induction t using «eval/2».induct with
  | case2 l r ihl ihr =>
    simp only [mND]
    have := Nat.mul_le_mul ihl ihr
    omega
  | _ => simp_all [mND] <;> omega

theorem de_morgans_shrinks (x : Term) :
    ∃ w, DeMorgansLaw.«walk/1» x = .ok w ∧ (w = x ∨ mDM w < mDM x) := by
  rw [DeMorgansLaw.«walk/1».eq_def]
  split
  · exact ⟨_, rfl, .inr (by simp [mDM]; omega)⟩
  · exact ⟨_, rfl, .inr (by simp [mDM]; omega)⟩
  · exact ⟨_, rfl, .inl rfl⟩


theorem negation_shrinks (x : Term) :
    ∃ w, NegationLaw.«walk/1» x = .ok w ∧ (w = x ∨ mND w < mND x) := by
  rw [NegationLaw.«walk/1».eq_def]
  split
  · exact ⟨_, rfl, .inr (by simp [mND])⟩
  · exact ⟨_, rfl, .inr (by simp [mND])⟩
  · exact ⟨_, rfl, .inr (by simp [mND]; omega)⟩
  · exact ⟨_, rfl, .inl rfl⟩

theorem distributive_shrinks (x : Term) :
    ∃ w, DistributiveLaw.«walk/1» x = .ok w ∧ (w = x ∨ mND w < mND x) := by
  rw [DistributiveLaw.«walk/1».eq_def]
  split
  · rename_i a b c
    have := mND_two a
    refine ⟨_, rfl, .inr ?_⟩
    simp only [mND, Nat.mul_add, Nat.mul_one]
    omega
  · rename_i a b c _
    have := mND_two c
    refine ⟨_, rfl, .inr ?_⟩
    simp only [mND, Nat.add_mul, Nat.one_mul]
    omega
  · exact ⟨_, rfl, .inl rfl⟩


/-! ## Passes -/

/-- `y` is `x`, or smaller than `x`. -/
def Shr (μ : Term → Nat) (x y : Term) : Prop := y = x ∨ μ y < μ x

theorem Shr.refl (μ : Term → Nat) (x : Term) : Shr μ x x := .inl rfl

theorem Shr.trans {μ : Term → Nat} {x y z : Term} (a : Shr μ x y) (b : Shr μ y z) : Shr μ x z := by
  rcases a with rfl | a <;> rcases b with rfl | b
  · exact .inl rfl
  · exact .inr b
  · exact .inr a
  · exact .inr (by omega)

/-- `y` means what `x` means and is no larger. -/
def Good (μ : Term → Nat) (x y : Term) : Prop := (∀ env, ev y env = ev x env) ∧ Shr μ x y

theorem Good.trans {μ : Term → Nat} {x y z : Term} (a : Good μ x y) (b : Good μ y z) : Good μ x z :=
  ⟨fun env => (b.1 env).trans (a.1 env), a.2.trans b.2⟩

abbrev T3 (op : String) (l r : Term) : Term := .tuple ⟨[.atom op, l, r]⟩
abbrev T2 (e : Term) : Term := .tuple ⟨[.atom "not", e]⟩

/-- The measure grows with each child, strictly when a child does. -/
structure Mono (μ : Term → Nat) : Prop where
  and_ : ∀ l r l' r', Shr μ l l' → Shr μ r r' → Shr μ (T3 "and" l r) (T3 "and" l' r')
  or_ : ∀ l r l' r', Shr μ l l' → Shr μ r r' → Shr μ (T3 "or" l r) (T3 "or" l' r')
  not_ : ∀ e e', Shr μ e e' → Shr μ (T2 e) (T2 e')

/-- A post-order pass applying `f` at every node, as `postwalk/3` does. -/
def pw (f : Term → Term) : Term → Term
  | .tuple ⟨[.atom "and", l, r]⟩ => f (T3 "and" (pw f l) (pw f r))
  | .tuple ⟨[.atom "or", l, r]⟩ => f (T3 "or" (pw f l) (pw f r))
  | .tuple ⟨[.atom "not", e]⟩ => f (T2 (pw f e))
  | x => f x

theorem postwalk_eq {D : Dispatcher} {W A : Term} {f : Term → Term}
    (hW : ∀ x, D.pure W #[x, A] = .ok (.tuple #[f x, A])) (e : Term) :
    Elixir.Crux.Expression.Walk.«postwalk/3» D e A W = .ok (.tuple #[pw f e, A]) := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    rw [Elixir.Crux.Expression.Walk.«postwalk/3».eq_def]
    simp only [ihl, ihr, bind, Except.bind]
    rw [hW]; simp [pw]
  | case2 l r ihl ihr =>
    rw [Elixir.Crux.Expression.Walk.«postwalk/3».eq_def]
    simp only [ihl, ihr, bind, Except.bind]
    rw [hW]; simp [pw]
  | case3 e ih =>
    rw [Elixir.Crux.Expression.Walk.«postwalk/3».eq_def]
    simp only [ih, bind, Except.bind]
    rw [hW]; simp [pw]
  | case4 => rw [Elixir.Crux.Expression.Walk.«postwalk/3».eq_def]; exact (hW _).trans (by simp [pw])
  | case5 => rw [Elixir.Crux.Expression.Walk.«postwalk/3».eq_def]; exact (hW _).trans (by simp [pw])
  | case6 v h1 h2 h3 h4 h5 =>
    rw [Elixir.Crux.Expression.Walk.«postwalk/3».eq_def]
    split
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _ _)
    · exact absurd rfl (h3 _)
    · rw [hW]
      congr 2
      unfold pw
      split
      · exact absurd rfl (h1 _ _)
      · exact absurd rfl (h2 _ _)
      · exact absurd rfl (h3 _)
      · rfl

theorem pw_good {μ : Term → Nat} (mono : Mono μ) {f : Term → Term} (hf : ∀ x, Good μ x (f x)) (e : Term) :
    Good μ e (pw f e) := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    simp only [pw]
    exact Good.trans ⟨fun env => by rw [ev_and, ev_and, ihl.1, ihr.1], mono.and_ l r _ _ ihl.2 ihr.2⟩ (hf _)
  | case2 l r ihl ihr =>
    simp only [pw]
    exact Good.trans ⟨fun env => by rw [ev_or, ev_or, ihl.1, ihr.1], mono.or_ l r _ _ ihl.2 ihr.2⟩ (hf _)
  | case3 e ih =>
    simp only [pw]
    exact Good.trans ⟨fun env => by rw [ev_not, ev_not, ih.1], mono.not_ e _ ih.2⟩ (hf _)
  | case4 => simp only [pw]; exact hf _
  | case5 => simp only [pw]; exact hf _
  | case6 v h1 h2 h3 h4 h5 =>
    have : pw f v = f v := by
      unfold pw
      split
      · exact absurd rfl (h1 _ _)
      · exact absurd rfl (h2 _ _)
      · exact absurd rfl (h3 _)
      · rfl
    rw [this]; exact hf v

theorem mDM_mono : Mono mDM where
  and_ l r l' r' a b := by
    rcases a with rfl | a <;> rcases b with rfl | b
    · exact .inl rfl
    all_goals exact .inr (by simp only [mDM]; omega)
  or_ l r l' r' a b := by
    rcases a with rfl | a <;> rcases b with rfl | b
    · exact .inl rfl
    all_goals exact .inr (by simp only [mDM]; omega)
  not_ e e' a := by
    rcases a with rfl | a
    · exact .inl rfl
    · exact .inr (by simp only [mDM]; omega)

theorem mND_mono : Mono mND where
  and_ l r l' r' a b := by
    rcases a with rfl | a <;> rcases b with rfl | b
    · exact .inl rfl
    all_goals exact .inr (by simp only [mND]; omega)
  or_ l r l' r' a b := by
    have hl := mND_two l; have hr := mND_two r; have hl' := mND_two l'; have hr' := mND_two r'
    rcases a with rfl | a <;> rcases b with rfl | b
    · exact .inl rfl
    · exact .inr (by simp only [mND]; exact Nat.mul_lt_mul_of_pos_left b (by omega))
    · exact .inr (by simp only [mND]; exact Nat.mul_lt_mul_of_pos_right a (by omega))
    · exact .inr (by simp only [mND]; exact Nat.mul_lt_mul_of_lt_of_lt a b)
  not_ e e' a := by
    rcases a with rfl | a
    · exact .inl rfl
    · exact .inr (by simp only [mND]; omega)


/-! ## Rerunning a chunk until nothing changes -/

abbrev DT (depth : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table depth

theorem ne_self (x : Term) : Erlang.erlang.«/=/2» x x = .ok Term.false := by
  simp [Erlang.erlang.«/=/2»]

theorem ne_bool (y x : Term) : ∃ b, Erlang.erlang.«/=/2» y x = .ok (B b) := by
  unfold Erlang.erlang.«/=/2»
  split
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem DT_succ (d : Nat) : DT (d + 1) = Dispatcher.step Erlang.program.fun_table (some (DT d)) := rfl

theorem reapply_stop {d : Nat} {chunk x y A : Term}
    (hy : «apply_chunk/2» (DT d) chunk (.tuple #[x, A]) = .ok (.tuple #[y, A]))
    (hb : Erlang.erlang.«/=/2» y x = .ok Term.false) :
    «apply_chunk_with_reapplication/2» (DT (d + 1)) chunk (.tuple #[x, A]) = .ok (.tuple #[y, A]) := by
  rw [«apply_chunk_with_reapplication/2».eq_def, DT_succ]
  simp only [Dispatcher.step]
  simp [hy, hb, Lynx.Except.andAlso]

theorem reapply_continue {d : Nat} {chunk x y A : Term}
    (hy : «apply_chunk/2» (DT d) chunk (.tuple #[x, A]) = .ok (.tuple #[y, A]))
    (hb : Erlang.erlang.«/=/2» y x = .ok Term.true)
    (hn : «chunk_needs_reapplication?/1» (DT d) chunk = .ok Term.true) :
    «apply_chunk_with_reapplication/2» (DT (d + 1)) chunk (.tuple #[x, A]) =
      «apply_chunk_with_reapplication/2» (DT d) chunk (.tuple #[y, A]) := by
  rw [«apply_chunk_with_reapplication/2».eq_def (DT (d + 1)), DT_succ]
  simp only [Dispatcher.step]
  simp [hy, hb, hn, Lynx.Except.andAlso]

/-- The chunk loop: one more pass while Erlang's `/=` says the pass changed something. -/
def loop (g : Term → Term) : Nat → Term → Term
  | 0, x => g x
  | n + 1, x => if Term.equal (Term.fuel (g x) x) (g x) x then g x else loop g n (g x)

theorem ne_of_equal {y x : Term} (h : Term.equal (Term.fuel y x) y x = true) :
    Erlang.erlang.«/=/2» y x = .ok Term.false := by
  simp only [Erlang.erlang.«/=/2»]; rw [ite_eq_left h]

theorem ne_of_not_equal {y x : Term} (h : ¬ Term.equal (Term.fuel y x) y x = true) :
    Erlang.erlang.«/=/2» y x = .ok Term.true := by
  simp only [Erlang.erlang.«/=/2»]; rw [ite_eq_right h]

theorem equal_self' (x : Term) : Term.equal (Term.fuel x x) x x = true := by simp

/-- A chunk whose passes shrink returns `loop g (μ x) x`, within its measure. -/
theorem reapply_eq {chunk A : Term} {μ : Term → Nat} {c : Nat} {g : Term → Term}
    (hchunk : ∀ d, c ≤ d → ∀ x, «apply_chunk/2» (DT d) chunk (.tuple #[x, A]) = .ok (.tuple #[g x, A]))
    (hshr : ∀ x, Shr μ x (g x))
    (hneeds : ∀ d, c ≤ d → «chunk_needs_reapplication?/1» (DT d) chunk = .ok Term.true) :
    ∀ n x d, μ x ≤ n → n + c ≤ d →
      «apply_chunk_with_reapplication/2» (DT (d + 1)) chunk (.tuple #[x, A]) = .ok (.tuple #[loop g n x, A]) := by
  intro n
  induction n with
  | zero =>
    intro x d hx hd
    have hy := hchunk d (by omega) x
    rcases hshr x with h | h
    · rw [reapply_stop hy (ne_of_equal (by rw [h]; exact equal_self' x))]; rfl
    · omega
  | succ n ih =>
    intro x d hx hd
    have hy := hchunk d (by omega) x
    by_cases he : Term.equal (Term.fuel (g x) x) (g x) x = true
    · rw [reapply_stop hy (ne_of_equal he), loop, ite_eq_left he]
    · rcases hshr x with h | h
      · exact absurd (by rw [h]; exact equal_self' x) he
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [reapply_continue hy (ne_of_not_equal he) (hneeds _ (by omega)), ih (g x) d' (by omega) (by omega),
          loop, ite_eq_right he]

theorem reapply_once {d : Nat} {chunk x y A : Term}
    (hy : «apply_chunk/2» (DT d) chunk (.tuple #[x, A]) = .ok (.tuple #[y, A]))
    (hn : «chunk_needs_reapplication?/1» (DT d) chunk = .ok Term.false) :
    «apply_chunk_with_reapplication/2» (DT (d + 1)) chunk (.tuple #[x, A]) = .ok (.tuple #[y, A]) := by
  rw [«apply_chunk_with_reapplication/2».eq_def, DT_succ]
  simp only [Dispatcher.step]
  obtain ⟨b, hb⟩ := ne_bool y x
  cases b <;> simp [hy, hb, hn, B, Lynx.Except.andAlso]

theorem loop_ev {g : Term → Term} (hg : ∀ x env, ev (g x) env = ev x env) :
    ∀ n x env, ev (loop g n x) env = ev x env := by
  intro n
  induction n with
  | zero => intro x env; exact hg x env
  | succ n ih =>
    intro x env
    simp only [loop]
    split
    · exact hg x env
    · rw [ih, hg]

/-! ## The walker closures -/

def NEG : Term := .atom "Elixir.Crux.Expression.RewriteRule.NegationLaw"
def DEM : Term := .atom "Elixir.Crux.Expression.RewriteRule.DeMorgansLaw"
def DIS : Term := .atom "Elixir.Crux.Expression.RewriteRule.DistributiveLaw"

/-- The accumulator map `apply/2` starts `to_cnf/1` with: every rule's accumulator is `nil`. -/
def A0 : Term := .map [(NEG, .atom "nil"), (DEM, .atom "nil"), (DIS, .atom "nil")]

/-- The walker `create_walker_function/2` makes for a rule module. -/
def W0 (mod : Term) : Term :=
  .function false "Elixir.Crux.Expression.RewriteRule" "-create_walker_function/2-fun-0-" 2 #[mod, mod]

theorem A0_get (mod : Term) (h : mod = NEG ∨ mod = DEM ∨ mod = DIS) :
    Elixir.Map.«get/2» A0 mod = .ok (.atom "nil") := by
  rcases h with rfl | rfl | rfl <;>
    simp [A0, NEG, DEM, DIS, Elixir.Map.«get/2», Elixir.Map.«get/3», Term.getMapKeys]

theorem A0_put (mod : Term) (h : mod = NEG ∨ mod = DEM ∨ mod = DIS) :
    Erlang.maps.«put/3» mod (.atom "nil") A0 = .ok A0 := by
  rcases h with rfl | rfl | rfl <;> simp [A0, NEG, DEM, DIS, Erlang.maps.«put/3», Term.mapPut]

theorem walker_neg (k : Nat) (x w : Term) (hw : NegationLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 NEG) #[x, A0] = .ok (.tuple #[w, A0]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.NegationLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, NEG, List.length, r,
    A0_get (.atom "Elixir.Crux.Expression.RewriteRule.NegationLaw") (by simp [NEG, DEM, DIS]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.NegationLaw:walk_stateful/2», NegationLaw.«walk_stateful/2»,
    hw, Erlang.erlang.«is_map/1», A0, NEG, DEM, DIS, Erlang.maps.«put/3», Term.mapPut]

theorem walker_dem (k : Nat) (x w : Term) (hw : DeMorgansLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 DEM) #[x, A0] = .ok (.tuple #[w, A0]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.DeMorgansLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.DeMorgansLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, DEM, List.length, r,
    A0_get (.atom "Elixir.Crux.Expression.RewriteRule.DeMorgansLaw") (by simp [NEG, DEM, DIS]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.DeMorgansLaw:walk_stateful/2», DeMorgansLaw.«walk_stateful/2»,
    hw, Erlang.erlang.«is_map/1», A0, NEG, DEM, DIS, Erlang.maps.«put/3», Term.mapPut]

theorem walker_dis (k : Nat) (x w : Term) (hw : DistributiveLaw.«walk/1» x = .ok w) :
    (DT (k + 1)).pure (W0 DIS) #[x, A0] = .ok (.tuple #[w, A0]) := by
  simp only [DT, W0, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-create_walker_function/2-fun-0-/2».pure]
  unfold «-create_walker_function/2-fun-0-/4»
  have r : (DT k).resolve (.atom "Elixir.Crux.Expression.RewriteRule.DistributiveLaw") (.atom "walk_stateful") 2 =
      some (.function true "Elixir.Crux.Expression.RewriteRule.DistributiveLaw" "walk_stateful" 2 #[]) := by
    cases k <;> rfl
  simp only [DT] at r
  simp only [Erlang.erlang.«apply/3», Term.properList?, bind, Except.bind, Option.map, DIS, List.length, r,
    A0_get (.atom "Elixir.Crux.Expression.RewriteRule.DistributiveLaw") (by simp [NEG, DEM, DIS]),
    ]
  simp [Elixir.Crux.Expression.RewriteRule.«Elixir.Crux.Expression.RewriteRule.DistributiveLaw:walk_stateful/2», DistributiveLaw.«walk_stateful/2»,
    hw, Erlang.erlang.«is_map/1», A0, NEG, DEM, DIS, Erlang.maps.«put/3», Term.mapPut]


/-! ## The rules `to_cnf/1` applies -/

def RULES : Term := Term.list [NEG, DEM, NEG, DIS]

set_option maxRecDepth 100000 in
theorem init_acc (k : Nat) : «initialize_accumulator_map/1» (DT (k + 1)) RULES = .ok A0 := by
  rfl

set_option maxRecDepth 100000 in
theorem chunks (k : Nat) : «chunk_rules/1» (DT (k + 3)) RULES =
    .ok (Term.list [Term.list [NEG], Term.list [DEM], Term.list [NEG, DIS]]) := by
  rfl


/-- The walker `compose_walker/1` makes for the third chunk. -/
def WC : Term :=
  .function false "Elixir.Crux.Expression.RewriteRule" "-compose_walker/1-fun-1-" 2 #[Term.list [W0 NEG, W0 DIS]]

set_option maxRecDepth 100000 in
theorem chunk_neg (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 1)) (Term.list [NEG]) (.tuple #[x, A0]) =
      Elixir.Crux.Expression.Walk.«postwalk/3» (DT (k + 1)) x A0 (W0 NEG) := by
  rfl

set_option maxRecDepth 100000 in
theorem chunk_dem (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 1)) (Term.list [DEM]) (.tuple #[x, A0]) =
      Elixir.Crux.Expression.Walk.«postwalk/3» (DT (k + 1)) x A0 (W0 DEM) := by
  rfl

set_option maxRecDepth 100000 in
theorem chunk_nd (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 2)) (Term.list [NEG, DIS]) (.tuple #[x, A0]) =
      Elixir.Crux.Expression.Walk.«postwalk/3» (DT (k + 1)) x A0 WC := by
  rfl

set_option maxRecDepth 100000 in
theorem needs_neg (k : Nat) : «chunk_needs_reapplication?/1» (DT (k + 2)) (Term.list [NEG]) = .ok Term.false := by
  rfl

set_option maxRecDepth 100000 in
theorem needs_dem (k : Nat) : «chunk_needs_reapplication?/1» (DT (k + 2)) (Term.list [DEM]) = .ok Term.true := by
  rfl

set_option maxRecDepth 100000 in
theorem needs_nd (k : Nat) : «chunk_needs_reapplication?/1» (DT (k + 2)) (Term.list [NEG, DIS]) = .ok Term.true := by
  rfl


theorem wc_eq {k : Nat} {x y z : Term}
    (hN : (DT (k + 1)).pure (W0 NEG) #[x, A0] = .ok (.tuple #[y, A0]))
    (hD : (DT (k + 1)).pure (W0 DIS) #[y, A0] = .ok (.tuple #[z, A0])) :
    (DT (k + 3)).pure WC #[x, A0] = .ok (.tuple #[z, A0]) := by
  simp only [DT, WC, Erlang.program.«Elixir.Crux.Expression.RewriteRule:-compose_walker/1-fun-1-/2».pure]
  unfold «-compose_walker/1-fun-1-/3»
  simp only [DT] at hN hD
  simp [Elixir.Enum.«reduce/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
    Erlang.program.«Elixir.Crux.Expression.RewriteRule:-compose_walker/1-fun-0-/2».pure,
    «-compose_walker/1-fun-0-/2», hN, hD, Erlang.erlang.«is_list/1», Erlang.erlang.«is_function/2»]


/-! ## What each chunk computes -/

noncomputable def fNeg (x : Term) : Term := Classical.choose (negation_shrinks x)
noncomputable def fDem (x : Term) : Term := Classical.choose (de_morgans_shrinks x)
noncomputable def fDis (x : Term) : Term := Classical.choose (distributive_shrinks x)
noncomputable def fND (x : Term) : Term := fDis (fNeg x)

theorem fNeg_spec (x : Term) : NegationLaw.«walk/1» x = .ok (fNeg x) ∧ Shr mND x (fNeg x) :=
  Classical.choose_spec (negation_shrinks x)
theorem fDem_spec (x : Term) : DeMorgansLaw.«walk/1» x = .ok (fDem x) ∧ Shr mDM x (fDem x) :=
  Classical.choose_spec (de_morgans_shrinks x)
theorem fDis_spec (x : Term) : DistributiveLaw.«walk/1» x = .ok (fDis x) ∧ Shr mND x (fDis x) :=
  Classical.choose_spec (distributive_shrinks x)

theorem ev_of_sound {walk : Term → Except Exception Term} {x w : Term} (hw : walk x = .ok w)
    (h : ∀ env, Sound (walk x) x env) (env : Term) : ev w env = ev x env := by
  obtain ⟨w', hw', e⟩ := h env
  rw [hw] at hw'; cases hw'; exact e

theorem fNeg_good (x : Term) : Good mND x (fNeg x) :=
  ⟨ev_of_sound (fNeg_spec x).1 (negation_sound x), (fNeg_spec x).2⟩
theorem fDem_good (x : Term) : Good mDM x (fDem x) :=
  ⟨ev_of_sound (fDem_spec x).1 (de_morgans_sound x), (fDem_spec x).2⟩
theorem fDis_good (x : Term) : Good mND x (fDis x) :=
  ⟨ev_of_sound (fDis_spec x).1 (distributive_sound x), (fDis_spec x).2⟩
theorem fND_good (x : Term) : Good mND x (fND x) := (fNeg_good x).trans (fDis_good _)

theorem apply_neg (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 1)) (Term.list [NEG]) (.tuple #[x, A0]) = .ok (.tuple #[pw fNeg x, A0]) := by
  rw [chunk_neg]; exact postwalk_eq (fun y => walker_neg k y _ (fNeg_spec y).1) x

theorem apply_dem (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 1)) (Term.list [DEM]) (.tuple #[x, A0]) = .ok (.tuple #[pw fDem x, A0]) := by
  rw [chunk_dem]; exact postwalk_eq (fun y => walker_dem k y _ (fDem_spec y).1) x

theorem apply_nd (k : Nat) (x : Term) :
    «apply_chunk/2» (DT (k + 4)) (Term.list [NEG, DIS]) (.tuple #[x, A0]) = .ok (.tuple #[pw fND x, A0]) := by
  rw [show k + 4 = (k + 2) + 2 from rfl, chunk_nd]
  exact postwalk_eq (f := fND) (fun y => wc_eq (walker_neg k y _ (fNeg_spec y).1)
    (walker_dis k _ _ (fDis_spec (fNeg y)).1)) x

/-! ## `to_cnf/1` -/

set_option maxRecDepth 100000 in
theorem to_cnf_of {k : Nat} {e s1 s2 r A : Term}
    (h1 : «apply_chunk_with_reapplication/2» (DT (k + 3)) (Term.list [NEG]) (.tuple #[e, A0]) = .ok s1)
    (h2 : «apply_chunk_with_reapplication/2» (DT (k + 3)) (Term.list [DEM]) s1 = .ok s2)
    (h3 : «apply_chunk_with_reapplication/2» (DT (k + 3)) (Term.list [NEG, DIS]) s2 = .ok (.tuple #[r, A])) :
    Elixir.Crux.Expression.«to_cnf/1» (DT (k + 4)) e = .ok r := by
  unfold Elixir.Crux.Expression.«to_cnf/1» «apply/2»
  have i := init_acc (k + 3)
  have c := chunks (k + 1)
  simp only [RULES, NEG, DEM, DIS] at i c h1 h2 h3
  simp only [bind, Except.bind, i, c]
  simp only [DT] at h1 h2 h3
  simp [Elixir.Enum.«reduce/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
    Erlang.program.«Elixir.Crux.Expression.RewriteRule:apply_chunk_with_reapplication/2».pure, h1, h2, h3,
    Erlang.erlang.«is_list/1», Erlang.erlang.«is_function/2»]


/-- What `to_cnf/1` returns: a negation pass, then De Morgan's and then
negation with distribution, each rerun until nothing changes. -/
noncomputable def cnfOf (e : Term) : Term :=
  let e1 := pw fNeg e
  let e2 := loop (pw fDem) (mDM e1) e1
  loop (pw fND) (mND e2) e2

/-- `to_cnf/1` returns `cnfOf`, at any depth past a bound set by its input. -/
theorem to_cnf_eq (e : Term) : ∃ bound, ∀ depth, bound ≤ depth →
    Elixir.Crux.Expression.«to_cnf/1» (DT depth) e = .ok (cnfOf e) := by
  let e1 := pw fNeg e
  let e2 := loop (pw fDem) (mDM e1) e1
  refine ⟨mDM e1 + mND e2 + 6, fun depth hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, depth = k + 4 := ⟨depth - 4, by omega⟩
  refine to_cnf_of (s1 := .tuple #[e1, A0]) (s2 := .tuple #[e2, A0]) (A := A0) ?_ ?_ ?_
  · exact reapply_once (apply_neg (k + 1) e) (needs_neg k)
  · exact reapply_eq (c := 2) (fun d hd x => by
        obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
        exact apply_dem j x)
      (fun x => (pw_good mDM_mono fDem_good x).2)
      (fun d hd => by obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩; exact needs_dem j)
      (mDM e1) e1 (k + 2) (Nat.le_refl _) (by omega)
  · exact reapply_eq (c := 4) (fun d hd x => by
        obtain ⟨j, rfl⟩ : ∃ j, d = j + 4 := ⟨d - 4, by omega⟩
        exact apply_nd j x)
      (fun x => (pw_good mND_mono fND_good x).2)
      (fun d hd => by obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩; exact needs_nd j)
      (mND e2) e2 (k + 2) (Nat.le_refl _) (by omega)

/-- `to_cnf/1` returns, at any depth past a bound set by its input, and means
what its input means. -/
theorem to_cnf_sound (e : Term) : ∃ bound, ∀ depth, bound ≤ depth →
    ∃ r, Elixir.Crux.Expression.«to_cnf/1» (DT depth) e = .ok r ∧ ∀ env, ev r env = ev e env := by
  obtain ⟨bound, h⟩ := to_cnf_eq e
  refine ⟨bound, fun depth hd => ⟨cnfOf e, h depth hd, fun env => ?_⟩⟩
  show ev (loop (pw fND) _ _) env = ev e env
  rw [loop_ev (fun x env => (pw_good mND_mono fND_good x).1 env)]
  show ev (loop (pw fDem) _ _) env = ev e env
  rw [loop_ev (fun x env => (pw_good mDM_mono fDem_good x).1 env)]
  exact (pw_good mND_mono fNeg_good e).1 env

theorem to_cnf_law (expr env : Term) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «to_cnf_preserves_meaning:ensures/2» Erlang.program.fun_table depth expr env = .ok Term.true := by
  obtain ⟨bound, h⟩ := to_cnf_sound expr
  refine ⟨bound, fun depth hd => ?_⟩
  obtain ⟨r, hr, he⟩ := h depth hd
  exact law_of ⟨r, hr, he env⟩

end Elixir.Crux.Laws.RewriteRuleLawsTest
