-- SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
--
-- SPDX-License-Identifier: MIT

module

public import Eval
public import Elixir.Crux.Laws.TseitinLawsTest
public import Erlang.program

/-!
The Tseitin encoding is equisatisfiable with its expression.

`encode/2` threads a five-key state map, which keeps its shape as
`maps:update/3` replaces keys in place, so it is `St` throughout.
`encode_spec` follows `encode/2` and the reference `witness/3` together, by
induction on the expression, and shows:

* `Inv`: ids are allocated upwards from 1, and every variable
  `reverse_bindings` knows has an id that `bindings` maps back to it;
* `Sem`: any model of the definitions so far that agrees with the bindings
  gives the returned literal the expression's value (soundness);
* `WI`: the witness model satisfies every definition so far, agrees with the
  bindings, and holds no unallocated id (completeness).
-/

@[expose] public section

open Lynx

namespace Elixir.Crux.Laws.TseitinLawsTest

open Elixir.Crux.Laws.Reference
open Elixir.Crux.Formula.Tseitin

/-- `Tseitin`'s state, whose five keys keep their order as `maps:update/3` replaces them in place. -/
def St (b r a d : Term) (n : Int) : Term :=
  .map [(.atom "bindings", b), (.atom "reverse_bindings", r), (.atom "auxiliaries", a),
    (.atom "definitions", d), (.atom "next_id", .integer n)]

def MS (es : List (Term × Term)) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.MapSet"), (.atom "map", .map es)]

section St
variable (b r a d : Term) (n : Int) (x : Term)
@[simp] theorem St_bindings : Term.getMapKeys [.atom "bindings"] (St b r a d n) = [b] := by simp [St, Term.getMapKeys]
@[simp] theorem St_reverse : Term.getMapKeys [.atom "reverse_bindings"] (St b r a d n) = [r] := by simp [St, Term.getMapKeys]
@[simp] theorem St_aux : Term.getMapKeys [.atom "auxiliaries"] (St b r a d n) = [a] := by simp [St, Term.getMapKeys]
@[simp] theorem St_defs : Term.getMapKeys [.atom "definitions"] (St b r a d n) = [d] := by simp [St, Term.getMapKeys]
@[simp] theorem St_is_map : Erlang.erlang.«is_map/1» (St b r a d n) = .ok Term.true := rfl
@[simp] theorem St_upd_bindings : Erlang.maps.«update/3» (.atom "bindings") x (St b r a d n) = .ok (St x r a d n) := by
  simp [St, Erlang.maps.«update/3», Term.mapPut]
@[simp] theorem St_upd_reverse : Erlang.maps.«update/3» (.atom "reverse_bindings") x (St b r a d n) = .ok (St b x a d n) := by
  simp [St, Erlang.maps.«update/3», Term.mapPut]
@[simp] theorem St_upd_aux : Erlang.maps.«update/3» (.atom "auxiliaries") x (St b r a d n) = .ok (St b r x d n) := by
  simp [St, Erlang.maps.«update/3», Term.mapPut]
@[simp] theorem St_upd_defs : Erlang.maps.«update/3» (.atom "definitions") x (St b r a d n) = .ok (St b r a x n) := by
  simp [St, Erlang.maps.«update/3», Term.mapPut]
end St

theorem next_id_St (b r a d : Term) (n : Int) :
    «next_id/1» (St b r a d n) = .ok (.tuple #[.integer n, St b r a d (n + 1)]) := by
  simp [«next_id/1», St, Lynx.Term.getMapKeys, Erlang.maps.«update/3», Term.mapPut,
    Erlang.erlang.«is_map/1»]


theorem is_list_list (xs : List Term) : Erlang.erlang.«is_list/1» (Term.list xs) = .ok Term.true := by
  cases xs <;> rfl

theorem to_list_list (D : Dispatcher) (xs : List Term) :
    Elixir.Enum.«to_list/1» D (Term.list xs) = .ok (Term.list xs) := by
  rw [Elixir.Enum.«to_list/1».eq_def]
  simp []

theorem reverse2_list (D : Dispatcher) (xs ys : List Term) :
    Elixir.Enum.«reverse/2» D (Term.list xs) (Term.list ys) = .ok (Term.list (xs.reverse ++ ys)) := by
  rw [Elixir.Enum.«reverse/2».eq_def]
  simp [to_list_list]

theorem reverse1_list (D : Dispatcher) (xs : List Term) :
    Elixir.Enum.«reverse/1» D (Term.list xs) = .ok (Term.list xs.reverse) := by
  rw [Elixir.Enum.«reverse/1».eq_def]
  match xs with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    show Erlang.lists.«reverse/2» (Term.list (c :: rest)) (Term.list [b, a]) = _
    rw [Erlang.lists.«reverse/2_lists»]; simp

theorem empty_auxiliaries (D : Dispatcher) :
    Elixir.Crux.Formula.«empty_auxiliaries/0» D = .ok (MS []) := by
  simp [Elixir.Crux.Formula.«empty_auxiliaries/0», Elixir.MapSet.«new/1», Lynx.Term.getMapKeys,
    MS, Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», Term.mapPutAll]
  rw [show (Term.nil) = Term.list [] from rfl, to_list_list]
  rfl

theorem mapset_put (es : List (Term × Term)) (v : Term) :
    Elixir.MapSet.«put/2» (MS es) v = .ok (MS (Term.mapPut v .nil es)) := by
  simp [Elixir.MapSet.«put/2», MS, Lynx.Term.getMapKeys, Erlang.sets.«add_element/2»,
    Erlang.maps.«update/3», Term.mapPut, Erlang.erlang.«is_map/1»]

theorem fresh_aux_St (b r d : Term) (es : List (Term × Term)) (n : Int) :
    «fresh_aux/1» (St b r (MS es) d n) =
      .ok (.tuple #[.integer n, St b r (MS (Term.mapPut (.integer n) .nil es)) d (n + 1)]) := by
  rw [«fresh_aux/1», next_id_St]
  simp [St, Lynx.Term.getMapKeys, mapset_put, Erlang.maps.«update/3»,
    Term.mapPut, Erlang.erlang.«is_map/1»]

/-- A clause or literal list as `Tseitin` builds it. -/
def clT (c : List Int) : Term := Term.list (c.map Term.integer)
def dsT (ds : List (List Int)) : Term := Term.list (ds.map clT)

theorem add_definitions_St (D : Dispatcher) (b r a : Term) (ds cs : List (List Int)) (n : Int) :
    «add_definitions/2» D (St b r a (dsT ds) n) (dsT cs) = .ok (St b r a (dsT (cs.reverse ++ ds)) n) := by
  simp [«add_definitions/2», St, Lynx.Term.getMapKeys, dsT, reverse2_list, Erlang.maps.«update/3»,
    Term.mapPut, Erlang.erlang.«is_map/1», List.map_reverse]


/-! ## Truth of literals, clauses, CNFs, and agreement -/

/-- The boolean `member?/2` returns. -/
noncomputable def mem (v m : Term) : Bool := Classical.choose (member_bool v m)

theorem member_eq (v m : Term) : «member?/2» v m = .ok (B (mem v m)) :=
  Classical.choose_spec (member_bool v m)

theorem mem_of {v m : Term} {b : Bool} (h : «member?/2» v m = .ok (B b)) : mem v m = b := by
  rw [member_eq] at h; exact B_inj (Except.ok.inj h)

theorem mem_cons (q x t : Term) :
    mem q (.cons x t) = (decide (Term.compareExact (Term.fuel x q) x q = .eq) || mem q t) := by
  apply mem_of
  rw [member_cons]
  simp only [Term.equalExact_eq_decide]
  by_cases h : Term.compareExact (Term.fuel x q) x q = .eq
  · simp [h]
  · simp [h, member_eq]

theorem mem_congr {x y : Term} (m : Term) (h : CE x y) : mem x m = mem y m := by
  apply mem_of; rw [member_congr x y m h, member_eq]

theorem CE_integers {a b : Int} : CE (.integer a) (.integer b) ↔ a = b := by
  simp only [CE, Term.compareExact_integers]
  exact Int.compare_eq_eq

/-- The truth of a literal: `l` when `l` is true, `-l` when it is not. -/
noncomputable def lt (l : Int) (m : Term) : Bool :=
  if 0 < l then mem (.integer l) m else !mem (.integer (-l)) m

theorem lt_neg {l : Int} (m : Term) (h : l ≠ 0) : lt (-l) m = !lt l m := by
  unfold lt
  by_cases p : 0 < l
  · simp only [p, show ¬ (0 < -l) by omega, ite_true, ite_false, Int.neg_neg]
  · simp only [p, show 0 < -l by omega, ite_true, ite_false, Bool.not_not]

theorem literal_true (l : Int) (m : Term) : «literal_true?/2» (.integer l) m = .ok (B (lt l m)) := by
  unfold «literal_true?/2» lt
  by_cases p : 0 < l
  · simp [Erlang.erlang.«>/2», Int.compare_eq_gt.mpr p, p, member_eq]
  · have : compare l 0 ≠ .gt := fun h => p (Int.compare_eq_gt.mp h)
    simp [Erlang.erlang.«>/2», this, p, member_eq, Erlang.erlang.«not/1»]
    cases mem (.integer (-l)) m <;> rfl

noncomputable def sat (ds : List (List Int)) (m : Term) : Bool := ds.all fun c => c.any fun l => lt l m

theorem clause_true (c : List Int) (m : Term) : «clause_true?/2» (clT c) m = .ok (B (c.any fun l => lt l m)) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    unfold clT at ih ⊢
    rw [List.map_cons, Term.list_cons, «clause_true?/2».eq_def]
    simp only [literal_true, ih, List.any_cons]
    cases lt l m <;> cases (c.any fun l => lt l m) <;> rfl

theorem satisfies (ds : List (List Int)) (m : Term) : «satisfies?/2» (dsT ds) m = .ok (B (sat ds m)) := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    unfold dsT sat at *
    rw [List.map_cons, Term.list_cons, «satisfies?/2».eq_def]
    simp only [clause_true, ih, List.all_cons]
    cases (c.any fun l => lt l m) <;> cases (ds.all fun c => c.any fun l => lt l m) <;> rfl

/-- The model gives every bound id the value `env` gives its variable. -/
def AGL (be : List (Term × Term)) (m env : Term) : Prop :=
  ∀ k v, Term.mapLookup be k = some v → mem k m = mem v env

theorem agrees_on (es : List (Term × Term)) (m env : Term) :
    «agrees_on?/3» (Term.list (es.map fun e => .tuple #[e.1, e.2])) m env =
      .ok (B (es.all fun e => mem e.1 m == mem e.2 env)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, Term.list_cons, «agrees_on?/3».eq_def]
    simp only [member_eq, ih, List.all_cons]
    cases mem e.1 m <;> cases mem e.2 env <;> cases (es.all fun e => mem e.1 m == mem e.2 env) <;> rfl

theorem agrees (be : List (Term × Term)) (m env : Term) :
    «agrees?/3» (.map be) m env = .ok (B ((Term.mapEntries be).all fun e => mem e.1 m == mem e.2 env)) := by
  simp [«agrees?/3», Erlang.maps.«to_list/1», agrees_on]

theorem agrees_iff (be : List (Term × Term)) (m env : Term) :
    ((Term.mapEntries be).all fun e => mem e.1 m == mem e.2 env) = true ↔ AGL be m env := by
  constructor
  · intro h k v hk
    rw [← Term.mapLookup_mapEntries] at hk
    simp only [Term.mapLookup, Option.map_eq_some_iff] at hk
    obtain ⟨e, he, rfl⟩ := hk
    have mem_e := List.mem_of_find?_eq_some he
    have ce := List.find?_some he
    simp only [Term.equalExact_eq_decide, decide_eq_true_eq] at ce
    have := List.all_eq_true.mp h e mem_e
    rw [mem_congr m (show CE k e.1 from ce)]
    simpa using this
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    simpa using h e.1 e.2 (Term.mapLookup_of_mem_mapEntries he)


/-! ## The invariants of `encode/2` -/

/-- A literal of an id below `n`. -/
def Lit (l n : Int) : Prop := l ≠ 0 ∧ -n < l ∧ l < n

/-- Ids are allocated from 1 upwards; every literal of the definitions is
below `n`; every bound id is below `n`; and every variable `reverse_bindings`
knows has an id that `bindings` maps back to it. -/
structure Inv (be re : List (Term × Term)) (ds : List (List Int)) (n : Int) : Prop where
  one : 1 ≤ n
  lits : ∀ c ∈ ds, ∀ l ∈ c, Lit l n
  keys : ∀ q v, Term.mapLookup be q = some v → ∃ k, CE q (.integer k) ∧ k < n
  back : ∀ q id, Term.mapLookup re q = some id →
    ∃ k v, id = .integer k ∧ 0 < k ∧ k < n ∧ Term.mapLookup be (.integer k) = some v ∧ CE v q

/-- Any model of the definitions that agrees with the bindings gives the
literal the expression's value. -/
def Sem (e : Term) (lit : Int) (be : List (Term × Term)) (ds : List (List Int)) : Prop :=
  ∀ m env, sat ds m = true → AGL be m env → lt lit m = ev e env

/-- What the witness has built: a model of the definitions that agrees with
the bindings and holds no id from `n` on. -/
structure WI (be : List (Term × Term)) (ds : List (List Int)) (n : Int) (m env : Term) : Prop where
  sat : sat ds m = true
  agl : AGL be m env
  fresh : ∀ k, n ≤ k → mem (.integer k) m = false

def Grows (be be' : List (Term × Term)) (ds ds' : List (List Int)) : Prop :=
  (∀ k v, Term.mapLookup be k = some v → Term.mapLookup be' k = some v) ∧ ∀ c ∈ ds, c ∈ ds'

theorem sat_sub {ds ds' : List (List Int)} {m : Term} (sub : ∀ c ∈ ds, c ∈ ds') (h : sat ds' m = true) :
    sat ds m = true :=
  List.all_eq_true.mpr fun c hc => List.all_eq_true.mp h c (sub c hc)

theorem Sem.mono {e : Term} {lit : Int} {be be' : List (Term × Term)} {ds ds' : List (List Int)}
    (s : Sem e lit be ds) (g : Grows be be' ds ds') : Sem e lit be' ds' :=
  fun m env hs ha => s m env (sat_sub g.2 hs) (fun k v hk => ha k v (g.1 k v hk))

theorem Grows.trans {be1 be2 be3 : List (Term × Term)} {ds1 ds2 ds3 : List (List Int)}
    (a : Grows be1 be2 ds1 ds2) (b : Grows be2 be3 ds2 ds3) : Grows be1 be3 ds1 ds3 :=
  ⟨fun k v h => b.1 k v (a.1 k v h), fun c h => b.2 c (a.2 c h)⟩

theorem lt_cons_other {l n : Int} (m : Term) (hn : l ≠ n ∧ -l ≠ n) :
    lt l (.cons (.integer n) m) = lt l m := by
  unfold lt
  simp [mem_cons, show n ≠ l by omega, show n ≠ -l by omega]

/-- Adding a fresh id to a model changes no literal below it. -/
theorem sat_cons {ds : List (List Int)} {n : Int} (m : Term) (lits : ∀ c ∈ ds, ∀ l ∈ c, Lit l n) :
    sat ds (.cons (.integer n) m) = sat ds m := by
  unfold sat
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.any_eq_true]
  constructor
  · intro h c hc
    obtain ⟨l, hl, t⟩ := h c hc
    obtain ⟨h0, h1, h2⟩ := lits c hc l hl
    exact ⟨l, hl, by rwa [lt_cons_other m ⟨by omega, by omega⟩] at t⟩
  · intro h c hc
    obtain ⟨l, hl, t⟩ := h c hc
    obtain ⟨h0, h1, h2⟩ := lits c hc l hl
    exact ⟨l, hl, by rwa [lt_cons_other m ⟨by omega, by omega⟩]⟩

theorem agl_cons {be : List (Term × Term)} {n : Int} {m env : Term}
    (keys : ∀ q v, Term.mapLookup be q = some v → ∃ k, CE q (.integer k) ∧ k < n) (h : AGL be m env) :
    AGL be (.cons (.integer n) m) env := by
  intro q v hq
  obtain ⟨k, ck, kn⟩ := keys q v hq
  have : ¬ CE (.integer n) q := fun c => by
    have := CE_integers.mp (CE_trans c ck); omega
  rw [mem_cons]
  simp only [CE] at this
  simp [this, h q v hq]


/-! ## Variables -/

theorem encode_var_seen (D : Dispatcher) {v : Term} (hv : IsVar v) (be re es : List (Term × Term))
    (d : Term) (n : Int) (id : Term) (found : Term.mapLookup re v = some id) :
    «encode/2» D v (St (.map be) (.map re) (MS es) d n) =
      .ok (.tuple #[id, St (.map be) (.map re) (MS es) d n]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  rw [«encode/2».eq_def]
  split
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl (h3 _)
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · simp [Erlang.maps.«find/2», found]

theorem encode_var_new (D : Dispatcher) {v : Term} (hv : IsVar v) (be re es : List (Term × Term))
    (d : Term) (n : Int) (missing : Term.mapLookup re v = none) :
    «encode/2» D v (St (.map be) (.map re) (MS es) d n) =
      .ok (.tuple #[.integer n, St (.map (Term.mapPut (.integer n) v be)) (.map (Term.mapPut v (.integer n) re))
        (MS es) d (n + 1)]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  rw [«encode/2».eq_def]
  split
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl (h3 _)
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · simp [Erlang.maps.«find/2», missing, next_id_St, Erlang.maps.«put/3», Erlang.erlang.«is_map/1»]
    rfl

theorem witness_var_seen {v : Term} (hv : IsVar v) (env : Term) (re : List (Term × Term)) (n : Int)
    (m : Term) (found : (Term.mapLookup re v).isSome = true) :
    «witness/3» v env (.tuple #[.map re, .integer n, m]) =
      .ok (.tuple #[B (mem v env), .tuple #[.map re, .integer n, m]]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  rw [«witness/3».eq_def]
  split
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl (h3 _)
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · rename_i heq
    simp at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp [member_eq, Erlang.erlang.«is_map_key/2», found, Lynx.Term.isMember]
  · rename_i hne
    exact absurd rfl (hne _ _ _)


theorem allocate (b : Bool) (seen : Term) (n : Int) (m : Term) :
    «allocate/2» (B b) (.tuple #[seen, .integer n, m]) =
      .ok (.tuple #[B b, .tuple #[seen, .integer (n + 1), if b then .cons (.integer n) m else m]]) := by
  cases b <;> simp [«allocate/2», B, Lynx.Term.isMember]

theorem witness_var_new {v : Term} (hv : IsVar v) (env : Term) (re : List (Term × Term)) (n : Int)
    (m : Term) (missing : Term.mapLookup re v = none) :
    «witness/3» v env (.tuple #[.map re, .integer n, m]) =
      .ok (.tuple #[B (mem v env), .tuple #[.map (Term.mapPut v (.integer n) re), .integer (n + 1),
        if mem v env then .cons (.integer n) m else m]]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  rw [«witness/3».eq_def]
  split
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl (h3 _)
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · rename_i heq
    simp at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp [member_eq, Erlang.erlang.«is_map_key/2», missing, Lynx.Term.isMember,
      Erlang.erlang.«is_map/1», Erlang.maps.«put/3», allocate]
  · rename_i hne
    exact absurd rfl (hne _ _ _)

theorem witness_true (env st : Term) : «witness/3» (.atom "true") env st = «allocate/2» (.atom "true") st := by
  rw [«witness/3».eq_def]; rfl

theorem witness_false (env st : Term) : «witness/3» (.atom "false") env st = «allocate/2» (.atom "false") st := by
  rw [«witness/3».eq_def]; rfl

theorem witness_not {e env st st' : Term} {b : Bool} (h : «witness/3» e env st = .ok (.tuple #[B b, st'])) :
    «witness/3» (.tuple ⟨[.atom "not", e]⟩) env st = .ok (.tuple #[B !b, st']) := by
  rw [«witness/3».eq_def]
  simp [h]
  cases b <;> rfl

theorem witness_and {l r env st st1 seen m : Term} {a b : Bool} {n : Int}
    (hl : «witness/3» l env st = .ok (.tuple #[B a, st1]))
    (hr : «witness/3» r env st1 = .ok (.tuple #[B b, .tuple #[seen, .integer n, m]])) :
    «witness/3» (.tuple ⟨[.atom "and", l, r]⟩) env st =
      .ok (.tuple #[B (a && b), .tuple #[seen, .integer (n + 1), if a && b then .cons (.integer n) m else m]]) := by
  rw [«witness/3».eq_def]
  simp only [hl, hr, bind, Except.bind]
  rw [← allocate]
  cases a <;> cases b <;> rfl

theorem witness_or {l r env st st1 seen m : Term} {a b : Bool} {n : Int}
    (hl : «witness/3» l env st = .ok (.tuple #[B a, st1]))
    (hr : «witness/3» r env st1 = .ok (.tuple #[B b, .tuple #[seen, .integer n, m]])) :
    «witness/3» (.tuple ⟨[.atom "or", l, r]⟩) env st =
      .ok (.tuple #[B (a || b), .tuple #[seen, .integer (n + 1), if a || b then .cons (.integer n) m else m]]) := by
  rw [«witness/3».eq_def]
  simp only [hl, hr, bind, Except.bind]
  rw [← allocate]
  cases a <;> cases b <;> rfl

theorem encode_true (D : Dispatcher) (b r : Term) (es : List (Term × Term)) (ds : List (List Int)) (n : Int) :
    «encode/2» D (.atom "true") (St b r (MS es) (dsT ds) n) =
      .ok (.tuple #[.integer n, St b r (MS (Term.mapPut (.integer n) .nil es)) (dsT ([n] :: ds)) (n + 1)]) := by
  rw [«encode/2».eq_def]
  simp only [fresh_aux_St, bind, Except.bind]
  rw [show Term.list [Term.list [Term.integer n]] = dsT [[n]] from rfl, add_definitions_St]
  rfl

theorem encode_false (D : Dispatcher) (b r : Term) (es : List (Term × Term)) (ds : List (List Int)) (n : Int) :
    «encode/2» D (.atom "false") (St b r (MS es) (dsT ds) n) =
      .ok (.tuple #[.integer n, St b r (MS (Term.mapPut (.integer n) .nil es)) (dsT ([-n] :: ds)) (n + 1)]) := by
  rw [«encode/2».eq_def]
  simp only [fresh_aux_St, bind, Except.bind, Erlang.erlang.«-/1_integer»]
  rw [show Term.list [Term.list [Term.integer (-n)]] = dsT [[-n]] from rfl, add_definitions_St]
  rfl

theorem encode_not {D : Dispatcher} {e st st' : Term} {sl : Int}
    (h : «encode/2» D e st = .ok (.tuple #[.integer sl, st'])) :
    «encode/2» D (.tuple ⟨[.atom "not", e]⟩) st = .ok (.tuple #[.integer (-sl), st']) := by
  rw [«encode/2».eq_def]
  simp [h]

theorem encode_and {D : Dispatcher} {l r st st1 b2 r2 : Term} {es2 : List (Term × Term)}
    {ds2 : List (List Int)} {ll rl n2 : Int}
    (hl : «encode/2» D l st = .ok (.tuple #[.integer ll, st1]))
    (hr : «encode/2» D r st1 = .ok (.tuple #[.integer rl, St b2 r2 (MS es2) (dsT ds2) n2])) :
    «encode/2» D (.tuple ⟨[.atom "and", l, r]⟩) st =
      .ok (.tuple #[.integer n2, St b2 r2 (MS (Term.mapPut (.integer n2) .nil es2))
        (dsT ([-ll, -rl, n2] :: [-n2, rl] :: [-n2, ll] :: ds2)) (n2 + 1)]) := by
  rw [«encode/2».eq_def]
  simp only [hl, hr, fresh_aux_St, bind, Except.bind, Erlang.erlang.«-/1_integer», pure, Except.pure]
  rw [show Term.list [Term.list [Term.integer (-n2), Term.integer ll], Term.list [Term.integer (-n2), Term.integer rl],
      Term.list [Term.integer (-ll), Term.integer (-rl), Term.integer n2]] =
      dsT [[-n2, ll], [-n2, rl], [-ll, -rl, n2]] from rfl, add_definitions_St]
  rfl

theorem encode_or {D : Dispatcher} {l r st st1 b2 r2 : Term} {es2 : List (Term × Term)}
    {ds2 : List (List Int)} {ll rl n2 : Int}
    (hl : «encode/2» D l st = .ok (.tuple #[.integer ll, st1]))
    (hr : «encode/2» D r st1 = .ok (.tuple #[.integer rl, St b2 r2 (MS es2) (dsT ds2) n2])) :
    «encode/2» D (.tuple ⟨[.atom "or", l, r]⟩) st =
      .ok (.tuple #[.integer n2, St b2 r2 (MS (Term.mapPut (.integer n2) .nil es2))
        (dsT ([-rl, n2] :: [-ll, n2] :: [-n2, ll, rl] :: ds2)) (n2 + 1)]) := by
  rw [«encode/2».eq_def]
  simp only [hl, hr, fresh_aux_St, bind, Except.bind, Erlang.erlang.«-/1_integer», pure, Except.pure]
  rw [show Term.list [Term.list [Term.integer (-n2), Term.integer ll, Term.integer rl],
      Term.list [Term.integer (-ll), Term.integer n2], Term.list [Term.integer (-rl), Term.integer n2]] =
      dsT [[-n2, ll, rl], [-ll, n2], [-rl, n2]] from rfl, add_definitions_St]
  rfl


/-! ## Allocation -/

theorem Lit.mono {l n n' : Int} (h : Lit l n) (le : n ≤ n') : Lit l n' := ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
theorem Lit.neg {l n : Int} (h : Lit l n) : Lit (-l) n := ⟨by have := h.1; omega, by have := h.2.2; omega, by have := h.2.1; omega⟩
theorem Lit.top {n : Int} (h : 1 ≤ n) : Lit n (n + 1) := ⟨by omega, by omega, by omega⟩

/-- Allocating id `n` with value `v`, as `allocate/2` does to the witness's model. -/
abbrev alloc (v : Bool) (n : Int) (m : Term) : Term := if v then .cons (.integer n) m else m

theorem alloc_lt_self (v : Bool) {n : Int} (m : Term) (hn : 0 < n) (fresh : mem (.integer n) m = false) :
    lt n (alloc v n m) = v := by
  unfold lt; cases v <;> simp [alloc, hn, mem_cons, fresh]

theorem alloc_lt_old (v : Bool) {l n : Int} (m : Term) (h : Lit l n) : lt l (alloc v n m) = lt l m := by
  cases v
  · rfl
  · exact lt_cons_other m ⟨by have := h.2.2; omega, by have := h.2.1; omega⟩

theorem alloc_sat (v : Bool) {ds : List (List Int)} {n : Int} (m : Term) (lits : ∀ c ∈ ds, ∀ l ∈ c, Lit l n) :
    sat ds (alloc v n m) = sat ds m := by
  cases v
  · rfl
  · exact sat_cons m lits

theorem alloc_mem_other (v : Bool) {n : Int} {q : Term} (m : Term) (h : ¬ CE (.integer n) q) :
    mem q (alloc v n m) = mem q m := by
  cases v
  · rfl
  · unfold CE at h; simp [alloc, mem_cons, h]

theorem alloc_fresh (v : Bool) {n : Int} {m : Term} (fresh : ∀ k, n ≤ k → mem (.integer k) m = false) :
    ∀ k, n + 1 ≤ k → mem (.integer k) (alloc v n m) = false := by
  intro k hk
  rw [alloc_mem_other v m (fun c => by have := CE_integers.mp c; omega)]
  exact fresh k (by omega)

theorem keys_apart {be : List (Term × Term)} {n : Int}
    (keys : ∀ q v, Term.mapLookup be q = some v → ∃ k, CE q (.integer k) ∧ k < n)
    {q v : Term} (h : Term.mapLookup be q = some v) : ¬ CE (.integer n) q := fun c => by
  obtain ⟨k, ck, kn⟩ := keys q v h
  have := CE_integers.mp (CE_trans c ck); omega

/-- A new auxiliary `n` and its definition clauses keep the invariant. -/
theorem Inv.bump {be re : List (Term × Term)} {ds : List (List Int)} {n : Int} (inv : Inv be re ds n)
    (cs : List (List Int)) (new : ∀ c ∈ cs, ∀ l ∈ c, Lit l (n + 1)) : Inv be re (cs ++ ds) (n + 1) where
  one := by have := inv.one; omega
  lits := by
    intro c hc l hl
    rcases List.mem_append.mp hc with hc | hc
    · exact new c hc l hl
    · exact (inv.lits c hc l hl).mono (by omega)
  keys := fun q v h => by obtain ⟨k, ck, kn⟩ := inv.keys q v h; exact ⟨k, ck, by omega⟩
  back := fun q id h => by
    obtain ⟨k, v, rfl, k0, kn, hk, cv⟩ := inv.back q id h
    exact ⟨k, v, rfl, k0, by omega, hk, cv⟩

theorem alloc_WI {be re : List (Term × Term)} {ds : List (List Int)} {n : Int} {m env : Term}
    (inv : Inv be re ds n) (wi : WI be ds n m env) (v : Bool) (cs : List (List Int))
    (holds : ∀ c ∈ cs, (c.any fun l => lt l (alloc v n m)) = true) :
    WI be (cs ++ ds) (n + 1) (alloc v n m) env where
  sat := by
    have h2 : sat ds (alloc v n m) = true := by rw [alloc_sat v m inv.lits]; exact wi.sat
    unfold sat at h2 ⊢
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr holds, h2⟩
  agl := fun q w h => by rw [alloc_mem_other v m (keys_apart inv.keys h)]; exact wi.agl q w h
  fresh := alloc_fresh v wi.fresh

theorem grows_refl_cons {be : List (Term × Term)} {ds : List (List Int)} (cs : List (List Int)) :
    Grows be be ds (cs ++ ds) := ⟨fun _ _ h => h, fun _ h => List.mem_append_right cs h⟩

/-! ## `encode/2` and the witness -/

/-- What `encode/2` guarantees from a well-formed state, and what the
witness builds alongside it. -/
def Spec (D : Dispatcher) (e : Term) (be re es : List (Term × Term)) (ds : List (List Int)) (n : Int) : Prop :=
  ∃ lit be' re' es' ds' n',
    «encode/2» D e (St (.map be) (.map re) (MS es) (dsT ds) n) =
      .ok (.tuple #[.integer lit, St (.map be') (.map re') (MS es') (dsT ds') n']) ∧
    Inv be' re' ds' n' ∧ n ≤ n' ∧ Grows be be' ds ds' ∧ Lit lit n' ∧ Sem e lit be' ds' ∧
    ∀ env m, WI be ds n m env →
      ∃ m', «witness/3» e env (.tuple #[.map re, .integer n, m]) =
          .ok (.tuple #[B (ev e env), .tuple #[.map re', .integer n', m']]) ∧ WI be' ds' n' m' env

theorem encode_spec (D : Dispatcher) (e : Term) :
    ∀ be re es ds n, Inv be re ds n → Spec D e be re es ds n := by
  induction e using «eval/2».induct with
  | case1 l r ihl ihr =>
    intro be re es ds n inv
    obtain ⟨ll, be1, re1, es1, ds1, n1, el, inv1, le1, g1, lit1, sem1, w1⟩ := ihl be re es ds n inv
    obtain ⟨rl, be2, re2, es2, ds2, n2, er, inv2, le2, g2, lit2, sem2, w2⟩ := ihr be1 re1 es1 ds1 n1 inv1
    have n0 : 0 < n2 := by have := inv2.one; omega
    let cs := [[-ll, -rl, n2], [-n2, rl], [-n2, ll]]
    have g3 : Grows be2 be2 ds2 (cs ++ ds2) := grows_refl_cons cs
    have s1 := sem1.mono g2
    refine ⟨n2, be2, re2, _, cs ++ ds2, n2 + 1, encode_and el er, ?_, by omega, g1.trans (g2.trans g3),
      Lit.top inv2.one, ?_, ?_⟩
    · have l1 := lit1.mono le2
      exact inv2.bump cs (by
        simp only [cs, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l1.neg.mono (by omega), lit2.neg.mono (by omega), Lit.top inv2.one⟩,
          ⟨(Lit.top inv2.one).neg, lit2.mono (by omega)⟩, ⟨(Lit.top inv2.one).neg, l1.mono (by omega)⟩⟩)
    · intro m env hs ha
      have e1 := (s1.mono g3) m env hs ha
      have e2 := (sem2.mono g3) m env hs ha
      rw [ev_and, ← e1, ← e2]
      simp only [cs, sat, List.all_append, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, lt_neg m lit1.1, lt_neg m lit2.1, lt_neg m (show n2 ≠ 0 by omega)] at hs
      revert hs
      cases lt n2 m <;> cases lt ll m <;> cases lt rl m <;> simp
    · intro env m wi
      obtain ⟨m1, hw1, wi1⟩ := w1 env m wi
      obtain ⟨m2, hw2, wi2⟩ := w2 env m1 wi1
      have a := s1 m2 env wi2.sat wi2.agl
      have b := sem2 m2 env wi2.sat wi2.agl
      refine ⟨alloc (ev l env && ev r env) n2 m2, by rw [ev_and]; exact witness_and hw1 hw2, ?_⟩
      apply alloc_WI inv2 wi2
      simp only [cs, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, List.any_cons,
        List.any_nil, Bool.or_false]
      rw [lt_neg _ lit1.1, lt_neg _ lit2.1, lt_neg _ (show n2 ≠ 0 by omega), alloc_lt_old _ _ (lit1.mono le2),
        alloc_lt_old _ _ lit2, alloc_lt_self _ _ n0 (wi2.fresh n2 (Int.le_refl _)), a, b]
      cases ev l env <;> cases ev r env <;> simp
  | case2 l r ihl ihr =>
    intro be re es ds n inv
    obtain ⟨ll, be1, re1, es1, ds1, n1, el, inv1, le1, g1, lit1, sem1, w1⟩ := ihl be re es ds n inv
    obtain ⟨rl, be2, re2, es2, ds2, n2, er, inv2, le2, g2, lit2, sem2, w2⟩ := ihr be1 re1 es1 ds1 n1 inv1
    have n0 : 0 < n2 := by have := inv2.one; omega
    let cs := [[-rl, n2], [-ll, n2], [-n2, ll, rl]]
    have g3 : Grows be2 be2 ds2 (cs ++ ds2) := grows_refl_cons cs
    have s1 := sem1.mono g2
    refine ⟨n2, be2, re2, _, cs ++ ds2, n2 + 1, encode_or el er, ?_, by omega, g1.trans (g2.trans g3),
      Lit.top inv2.one, ?_, ?_⟩
    · have l1 := lit1.mono le2
      exact inv2.bump cs (by
        simp only [cs, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨lit2.neg.mono (by omega), Lit.top inv2.one⟩, ⟨l1.neg.mono (by omega), Lit.top inv2.one⟩,
          ⟨(Lit.top inv2.one).neg, l1.mono (by omega), lit2.mono (by omega)⟩⟩)
    · intro m env hs ha
      have e1 := (s1.mono g3) m env hs ha
      have e2 := (sem2.mono g3) m env hs ha
      rw [ev_or, ← e1, ← e2]
      simp only [cs, sat, List.all_append, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, lt_neg m lit1.1, lt_neg m lit2.1, lt_neg m (show n2 ≠ 0 by omega)] at hs
      revert hs
      cases lt n2 m <;> cases lt ll m <;> cases lt rl m <;> simp
    · intro env m wi
      obtain ⟨m1, hw1, wi1⟩ := w1 env m wi
      obtain ⟨m2, hw2, wi2⟩ := w2 env m1 wi1
      have a := s1 m2 env wi2.sat wi2.agl
      have b := sem2 m2 env wi2.sat wi2.agl
      refine ⟨alloc (ev l env || ev r env) n2 m2, by rw [ev_or]; exact witness_or hw1 hw2, ?_⟩
      apply alloc_WI inv2 wi2
      simp only [cs, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, List.any_cons,
        List.any_nil, Bool.or_false]
      rw [lt_neg _ lit1.1, lt_neg _ lit2.1, lt_neg _ (show n2 ≠ 0 by omega), alloc_lt_old _ _ (lit1.mono le2),
        alloc_lt_old _ _ lit2, alloc_lt_self _ _ n0 (wi2.fresh n2 (Int.le_refl _)), a, b]
      cases ev l env <;> cases ev r env <;> simp
  | case3 e ih =>
    intro be re es ds n inv
    obtain ⟨sl, be', re', es', ds', n', he, inv', le, g, lit, sem, w⟩ := ih be re es ds n inv
    refine ⟨-sl, be', re', es', ds', n', encode_not he, inv', le, g, lit.neg, ?_, ?_⟩
    · intro m env hs ha
      rw [ev_not, lt_neg m lit.1, sem m env hs ha]
    · intro env m wi
      obtain ⟨m', hw, wi'⟩ := w env m wi
      exact ⟨m', by rw [ev_not]; exact witness_not hw, wi'⟩
  | case4 =>
    intro be re es ds n inv
    have n0 : 0 < n := by have := inv.one; omega
    refine ⟨n, be, re, _, [[n]] ++ ds, n + 1, encode_true D _ _ es ds n,
      inv.bump [[n]] (by simpa using Lit.top inv.one), by omega, grows_refl_cons _, Lit.top inv.one, ?_, ?_⟩
    · intro m env hs _
      simp only [sat, List.all_append, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, Bool.and_eq_true] at hs
      rw [ev_true]; exact hs.1
    · intro env m wi
      refine ⟨alloc true n m, ?_, alloc_WI inv wi true [[n]] (by simp [alloc_lt_self true m n0 (wi.fresh n (Int.le_refl _))])⟩
      rw [witness_true, ev_true, show Term.atom "true" = B true from rfl, allocate]
  | case5 =>
    intro be re es ds n inv
    have n0 : 0 < n := by have := inv.one; omega
    refine ⟨n, be, re, _, [[-n]] ++ ds, n + 1, encode_false D _ _ es ds n,
      inv.bump [[-n]] (by simpa using (Lit.top inv.one).neg), by omega, grows_refl_cons _, Lit.top inv.one, ?_, ?_⟩
    · intro m env hs _
      simp only [sat, List.all_append, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, lt_neg m (show n ≠ 0 by omega), Bool.and_eq_true, Bool.not_eq_true'] at hs
      rw [ev_false]; exact hs.1
    · intro env m wi
      refine ⟨alloc false n m, ?_, alloc_WI inv wi false [[-n]] (by
        simp [lt_neg _ (show n ≠ 0 by omega), alloc_lt_self false m n0 (wi.fresh n (Int.le_refl _))])⟩
      rw [witness_false, ev_false, show Term.atom "false" = B false from rfl, allocate]
  | case6 v h1 h2 h3 h4 h5 =>
    have hv : IsVar v := ⟨fun l r e => h1 l r e, fun l r e => h2 l r e, fun e' e => h3 e' e, h4, h5⟩
    have ev_v : ∀ env, ev v env = mem v env := fun env => ev_of (by rw [eval_var env hv, member_eq])
    intro be re es ds n inv
    cases found : Term.mapLookup re v with
    | some id =>
      obtain ⟨k, v', rfl, k0, kn, hk, cv⟩ := inv.back v id found
      refine ⟨k, be, re, es, ds, n, encode_var_seen D hv be re es _ n _ found, inv, Int.le_refl _,
        ⟨fun _ _ h => h, fun _ h => h⟩, ⟨by omega, by omega, kn⟩, ?_, ?_⟩
      · intro m env _ ha
        unfold lt; simp only [k0, ite_true]
        rw [ha _ _ hk, mem_congr env cv, ev_v]
      · intro env m wi
        exact ⟨m, by rw [witness_var_seen hv env re n m (by simp [found]), ev_v], wi⟩
    | none =>
      have n0 : 0 < n := by have := inv.one; omega
      have self : Term.mapLookup (Term.mapPut (.integer n) v be) (.integer n) = some v := by
        simp [Term.mapLookup_mapPut]
      refine ⟨n, Term.mapPut (.integer n) v be, Term.mapPut v (.integer n) re, es, ds, n + 1,
        encode_var_new D hv be re es _ n found, ?_, by omega, ⟨fun q w h => ?_, fun _ h => h⟩,
        Lit.top inv.one, ?_, ?_⟩
      · exact {
          one := by omega
          lits := fun c hc l hl => (inv.lits c hc l hl).mono (by omega)
          keys := fun q w h => by
            rw [Term.mapLookup_mapPut] at h
            split at h
            · exact ⟨n, by assumption, by omega⟩
            · obtain ⟨k, ck, kn⟩ := inv.keys q w h; exact ⟨k, ck, by omega⟩
          back := fun q id h => by
            rw [Term.mapLookup_mapPut] at h
            split at h
            · rename_i c
              cases h
              exact ⟨n, v, rfl, n0, by omega, self, CE_symm c⟩
            · obtain ⟨k, w, rfl, k0, kn, hk, cw⟩ := inv.back q id h
              refine ⟨k, w, rfl, k0, by omega, ?_, cw⟩
              rw [Term.mapLookup_mapPut, ite_eq_right]
              · exact hk
              · exact fun c => by have := CE_integers.mp c; omega }
      · rw [Term.mapLookup_mapPut, ite_eq_right]
        · exact h
        · exact fun c => keys_apart inv.keys h (CE_symm c)
      · intro m env _ ha
        unfold lt; simp only [n0, ite_true]
        rw [ha _ _ self, ev_v]
      · intro env m wi
        refine ⟨alloc (mem v env) n m, by rw [witness_var_new hv env re n m found, ev_v], ?_⟩
        exact {
          sat := by rw [alloc_sat _ m inv.lits]; exact wi.sat
          agl := fun q w h => by
            rw [Term.mapLookup_mapPut] at h
            split at h
            · rename_i c
              cases h
              rw [mem_congr _ c]
              have := alloc_lt_self (mem v env) m n0 (wi.fresh n (Int.le_refl _))
              unfold lt at this; simpa [n0] using this
            · rw [alloc_mem_other _ m (keys_apart inv.keys h)]; exact wi.agl q w h
          fresh := alloc_fresh _ wi.fresh }


/-! ## `transform/1` and the laws -/

/-- The `%Crux.Formula{}` that `transform/1` returns. -/
def F (cnf defs b r a : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Crux.Formula"), (.atom "cnf", cnf), (.atom "definitions", defs),
    (.atom "bindings", b), (.atom "reverse_bindings", r), (.atom "auxiliaries", a)]

section F
variable (cnf defs b r a : Term)
@[simp] theorem F_cnf : Term.getMapKeys [.atom "cnf"] (F cnf defs b r a) = [cnf] := by simp [F, Term.getMapKeys]
@[simp] theorem F_defs : Term.getMapKeys [.atom "definitions"] (F cnf defs b r a) = [defs] := by simp [F, Term.getMapKeys]
@[simp] theorem F_bindings : Term.getMapKeys [.atom "bindings"] (F cnf defs b r a) = [b] := by simp [F, Term.getMapKeys]
end F

theorem Inv.init : Inv [] [] [] 1 where
  one := by omega
  lits := by simp
  keys := by simp [Term.mapLookup]
  back := by simp [Term.mapLookup]

theorem transform_spec (D : Dispatcher) (e : Term) :
    ∃ lit be' re' es' ds' n', Inv be' re' ds' n' ∧ Lit lit n' ∧ Sem e lit be' ds' ∧
      Elixir.Crux.Formula.Tseitin.«transform/1» D e =
        .ok (F (dsT ([lit] :: ds'.reverse)) (dsT ds'.reverse) (.map be') (.map re') (MS es')) ∧
      ∀ env, ∃ m', «witness/3» e env (.tuple #[.map [], .integer 1, .nil]) =
          .ok (.tuple #[B (ev e env), .tuple #[.map re', .integer n', m']]) ∧ WI be' ds' n' m' env := by
  obtain ⟨lit, be', re', es', ds', n', he, inv', -, -, lit', sem, w⟩ := encode_spec D e [] [] [] [] 1 Inv.init
  refine ⟨lit, be', re', es', ds', n', inv', lit', sem, ?_, fun env => w env .nil ?_⟩
  · rw [Elixir.Crux.Formula.Tseitin.«transform/1»]
    simp only [empty_auxiliaries, bind, Except.bind, pure, Except.pure]
    rw [show Term.map [(Term.atom "bindings", Term.map []), (Term.atom "reverse_bindings", Term.map []),
        (Term.atom "auxiliaries", MS []), (Term.atom "definitions", Term.nil), (Term.atom "next_id", Term.integer 1)] =
        St (.map []) (.map []) (MS []) (dsT []) 1 from rfl, he]
    simp [dsT, reverse1_list, List.map_reverse]
    rfl
  · exact {
      sat := rfl
      agl := by simp [AGL, Term.mapLookup]
      fresh := fun k _ => mem_of (by rw [«member?/2».eq_def]; rfl) }

theorem sat_reverse (ds : List (List Int)) (m : Term) : sat ds.reverse m = sat ds m := by
  simp [sat, List.all_reverse]

theorem models_satisfy (D : Dispatcher) (expr env model : Term) :
    «models_satisfy_the_expression:ensures/3» D expr env model = .ok Term.true := by
  obtain ⟨lit, be', re', es', ds', n', -, -, sem, ht, -⟩ := transform_spec D expr
  rw [«models_satisfy_the_expression:ensures/3»]
  simp only [ht, bind, Except.bind, F_cnf, F_bindings, satisfies, agrees, pure, Except.pure]
  cases hs : sat ([lit] :: ds'.reverse) model <;>
    cases ha : ((Term.mapEntries be').all fun e => mem e.1 model == mem e.2 env)
  · rfl
  · rfl
  · rfl
  · have := sem model env (by simpa [sat, sat_reverse] using (by simpa [sat] using hs : _ ∧ _).2)
      ((agrees_iff be' model env).mp ha)
    simp only [sat, List.all_cons, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at hs
    rw [this] at hs
    show «eval/2» expr env = _
    rw [eval_eq, hs.1]; rfl

theorem every_assignment (D : Dispatcher) (expr env : Term) :
    «every_assignment_extends:ensures/2» D expr env = .ok Term.true := by
  obtain ⟨lit, be', re', es', ds', n', -, -, sem, ht, w⟩ := transform_spec D expr
  obtain ⟨m', hw, wi⟩ := w env
  have root := sem m' env wi.sat wi.agl
  have ha := (agrees_iff be' m' env).mpr wi.agl
  rw [«every_assignment_extends:ensures/2»]
  simp only [ht, «witness/2», hw, bind, Except.bind, F_cnf, F_bindings, F_defs, satisfies, agrees, ha,
    sat_reverse, wi.sat, pure, Except.pure, eval_eq]
  simp only [sat, List.all_cons, List.any_cons, List.any_nil, Bool.or_false, root]
  have hr : (ds'.reverse.all fun c => c.any fun l => lt l m') = true := by
    have := wi.sat; rw [← sat_reverse] at this; exact this
  rw [hr]
  cases ev expr env <;> rfl

end Elixir.Crux.Laws.TseitinLawsTest
