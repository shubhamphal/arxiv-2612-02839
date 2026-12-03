module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Defs.Filter

@[expose] public section

namespace Arxiv261202839

noncomputable def activationState {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (sched : ℕ → Option V) : ℕ → V → Option ℕ
  | 0, _ => none
  | t + 1, v =>
    match activationState G w sched t v with
    | some s => some s
    | none =>
      @ite _ (sched (t + 1) = some v ∨
        ∃ u, G.Adj u v ∧ ∃ s, activationState G w sched t u = some s ∧ s + w u = t + 1)
        (Classical.propDecidable _) (some (t + 1)) none

def IsLegalSchedule {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (sched : ℕ → Option V) : Prop :=
  ∀ t v, sched (t + 1) = some v → activationState G w sched t v = none

def CompletesIn {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (B : ℕ) : Prop :=
  1 ≤ B ∧ ∃ sched : ℕ → Option V, IsLegalSchedule G w sched ∧
    ∀ v : V, (activationState G w sched B v).isSome

noncomputable def burningNumber {V : Type*} (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {B : ℕ | CompletesIn G w B}

def maxWeight {V : Type*} [Fintype V] [Nonempty V] (w : V → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty w

def walkInitWeight {V : Type*} {G : SimpleGraph V} (w : V → ℕ) :
    {u v : V} → G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons _ p => w u + walkInitWeight w p

def InWeightedBall {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (u : V) (k : ℕ) (v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ walkInitWeight w p ≤ k

def InGraphBall {V : Type*} (G : SimpleGraph V) (u : V) (r : ℕ) (v : V) : Prop :=
  ∃ p : G.Walk u v, p.length ≤ r

noncomputable def qActivationState {V : Type*} (G : SimpleGraph V)
    (qsched : ℕ → Finset V) : ℕ → V → Option ℕ
  | 0, _ => none
  | t + 1, v =>
    match qActivationState G qsched t v with
    | some s => some s
    | none =>
      @ite _ (v ∈ qsched (t + 1) ∨
        ∃ u, G.Adj u v ∧ qActivationState G qsched t u = some t)
        (Classical.propDecidable _) (some (t + 1)) none

def IsLegalQSchedule {V : Type*} (G : SimpleGraph V) (q : ℕ) (qsched : ℕ → Finset V) : Prop :=
  ∀ t, (qsched (t + 1)).card ≤ q ∧
    ∀ v ∈ qsched (t + 1), qActivationState G qsched t v = none

def QCompletesIn {V : Type*} (G : SimpleGraph V) (q T : ℕ) : Prop :=
  1 ≤ T ∧ ∃ qsched : ℕ → Finset V, IsLegalQSchedule G q qsched ∧
    ∀ v : V, (qActivationState G qsched T v).isSome

noncomputable def qBurningNumber {V : Type*} (G : SimpleGraph V) (q : ℕ) : ℕ :=
  sInf {T : ℕ | QCompletesIn G q T}

theorem completesIn_iff_weightedCover {V : Type*} [Nonempty V] (G : SimpleGraph V) (w : V → ℕ)
    (hw : ∀ v, 0 < w v) {B : ℕ} (hB : 1 ≤ B) :
    CompletesIn G w B ↔
      ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B, InWeightedBall G w (x i) (B - 1 - i.1) v := by
  sorry

theorem burningNumber_le_iff_weightedCover {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (w : V → ℕ) (hw : ∀ v, 0 < w v) {B : ℕ} (hB : 1 ≤ B) :
    burningNumber G w ≤ B ↔
      ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B, InWeightedBall G w (x i) (B - 1 - i.1) v := by
  sorry

theorem qBurningNumber_eq_ceil_div {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {q : ℕ} (hq : 0 < q) :
    qBurningNumber G q = (burningNumber G (fun _ => q) + q - 1) / q := by
  sorry

abbrev ChainVert (k : ℕ) : Type := Fin k × Fin 5

def chainAdjAux (k : ℕ) (u v : ChainVert k) : Prop :=
  (u.2.1 = 0 ∧ v.2.1 = 0 ∧ u.1.1 + 1 = v.1.1) ∨
  (u.1 = v.1 ∧ ((u.2.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 3)) ∨
    (u.2.1 = 1 ∧ v.2.1 = 2) ∨ (u.2.1 = 3 ∧ v.2.1 = 4)))

def chainTree (k : ℕ) : SimpleGraph (ChainVert k) where
  Adj u v := chainAdjAux k u v ∨ chainAdjAux k v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h =>
    let step : ¬ chainAdjAux k _ _ := fun h1 =>
      h1.elim (fun ⟨_, _, e⟩ => Nat.ne_of_lt (Nat.lt_succ_self _) e.symm)
        (fun ⟨_, e⟩ => e.elim
          (fun ⟨e0, e13⟩ => e13.elim (fun e1 => Nat.zero_ne_one (e0.symm.trans e1))
            (fun e3 => (Nat.succ_ne_zero 2).symm (e0.symm.trans e3)))
          (fun e24 => e24.elim
            (fun ⟨e1, e2⟩ => Nat.ne_of_lt (Nat.lt_succ_self 1) (e1.symm.trans e2))
            (fun ⟨e3, e4⟩ => Nat.ne_of_lt (Nat.lt_succ_self 3) (e3.symm.trans e4))))
    h.elim step step⟩

theorem chainTree_isTree_and_maxDeg {k : ℕ} (hk : 1 ≤ k) :
    (chainTree k).IsTree ∧ Fintype.card (ChainVert k) = 5 * k ∧
      ∀ v : ChainVert k, ((chainTree k).neighborSet v).ncard ≤ 4 := by
  sorry

theorem burningNumber_chainTree_infinite (m : ℕ) (hm : 1 ≤ m) :
    burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) = 8 * m + 3 ∧
      ⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ))⌉₊ ≤ 8 * m + 2 := by
  sorry

theorem burningNumber_chainTree_four :
    burningNumber (chainTree 4) (fun _ => 5) = 11 ∧
      ⌈Real.sqrt ((Fintype.card (ChainVert 4) : ℝ) *
        (maxWeight (fun _ : ChainVert 4 => 5) : ℝ))⌉₊ = 10 := by
  sorry

theorem not_arxiv_2612_02839 :
    ¬ (∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (w : Fin n → ℕ),
        G.Connected → (∀ v, 0 < w v) →
        burningNumber G w ≤ ⌈Real.sqrt ((n : ℝ) * (maxWeight w : ℝ))⌉₊) := by
  sorry

theorem unbounded_additive_gap :
    (∀ m : ℕ, 1 ≤ m →
      (8 - 2 * Real.sqrt 15) * (m : ℝ) - 1 ≤
        (burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) : ℝ) -
          (⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ))⌉₊ : ℝ)) ∧
    (∀ D : ℕ, ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ),
      G.IsTree ∧ (∀ v, (G.neighborSet v).ncard ≤ 4) ∧ (∀ v, 0 < w v) ∧
      ⌈Real.sqrt ((n : ℝ) * (maxWeight w : ℝ))⌉₊ + D ≤ burningNumber G w) := by
  sorry

theorem tendsto_burningNumber_ratio :
    1 < 4 / Real.sqrt 15 ∧
      Filter.Tendsto
        (fun m : ℕ =>
          (burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) : ℝ) /
            Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (4 / Real.sqrt 15)) := by
  sorry

theorem qBurningNumber_chainTree_gt_ceil_sqrt (m : ℕ) (hm : 1 ≤ m) :
    qBurningNumber (chainTree (3 * m + 1)) (4 * m + 1) = 3 ∧
      ⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ))⌉₊ = 2 := by
  sorry

theorem exists_maxDeg4_tree_counterexample_of_five_le (W : ℕ) (hW : 5 ≤ W) :
    ∃ (n : ℕ) (_ : NeZero n) (T : SimpleGraph (Fin n)),
      20 ≤ n ∧ T.IsTree ∧ (∀ v, (T.neighborSet v).ncard ≤ 4) ∧
      ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ < burningNumber T (fun _ => W) := by
  sorry

theorem two_phase_burning_upper_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v) {W B : ℕ} (hW : maxWeight w ≤ W)
    (hWB : W ≤ B) (hB2 : B ≤ 2 * W) (h1 : Fintype.card V ≤ 3 * B - 2 * W)
    (h2 : 4 * Fintype.card V ≤ 10 * B - 5 * W) :
    burningNumber G w ≤ B := by
  sorry

theorem burningNumber_le_two_mul_maxWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (hn : 4 * Fintype.card V ≤ 15 * maxWeight w) :
    burningNumber G w ≤ 2 * maxWeight w := by
  sorry

theorem two_phase_ratio_upper_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (hn : 4 * Fintype.card V ≤ 15 * maxWeight w) :
    (burningNumber G w : ℝ) <
      (4 / Real.sqrt 15) * Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ)) + 1 := by
  sorry

theorem burningNumber_le_ceil_sqrt_of_subcritical {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (hsub : (Fintype.card V : ℝ) ≤ ((15 + 5 * Real.sqrt 5) / 8) * (maxWeight w : ℝ)) :
    burningNumber G w ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ))⌉₊ := by
  sorry

theorem exists_chainTree_counterexample_near_ratio (lam eps : ℝ)
    (hlow : (15 + 5 * Real.sqrt 5) / 8 < lam) (hhigh : lam < 4) (heps : 0 < eps) :
    ∃ k W : ℕ, 1 ≤ k ∧ 5 ≤ W ∧ |((5 * k : ℕ) : ℝ) / (W : ℝ) - lam| < eps ∧
      ⌈Real.sqrt (((5 * k : ℕ) : ℝ) * (W : ℝ))⌉₊ < burningNumber (chainTree k) (fun _ => W) := by
  sorry

def IsGeneralizedSpider {V : Type*} [Fintype V] (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ {v : V | 3 ≤ (T.neighborSet v).ncard}.ncard ≤ 1

def IsSpider {V : Type*} [Fintype V] (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ {v : V | 3 ≤ (T.neighborSet v).ncard}.ncard = 1

def pathCapacity (W B : ℕ) : ℕ :=
  ∑ r ∈ Finset.range B, (2 * (r / W) + 1)

theorem generalizedSpider_burningNumber_le_of_le_pathCapacity {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hsp : IsGeneralizedSpider T) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    {W B : ℕ} (hW : maxWeight w ≤ W) (hB : 1 ≤ B) (hn : Fintype.card V ≤ pathCapacity W B) :
    burningNumber T w ≤ B := by
  sorry

theorem generalizedSpider_burningNumber_le_ceil_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hsp : IsGeneralizedSpider T) (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    burningNumber T w ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ))⌉₊ := by
  sorry

theorem spider_burningNumber_le_ceil_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hsp : IsSpider T) (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    burningNumber T w ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ))⌉₊ := by
  sorry

end Arxiv261202839

end
