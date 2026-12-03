module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Vertex-Weighted Graph Burning: Refutation, Sharp Two-Phase Bounds, and Spiders

This file resolves two open problems posed by Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun,
and Mohammad Reza Rahmani in *Vertex-Weighted Graph Burning: Bounds and Algorithms*
(`arXiv:2612.02839v1`, 2026):

1. **Disproof of Conjecture 3.3 (main conjecture)** (`not_arxiv_2612_02839`,
   `burningNumber_chainTree_four`, `burningNumber_chainTree_infinite`, `unbounded_additive_gap`,
   `tendsto_burningNumber_ratio`, `qBurningNumber_chainTree_gt_ceil_sqrt`,
   `exists_maxDeg4_tree_counterexample_of_five_le`):
   - The `20`-vertex `S(2, 2)`-chain tree `G_4` of maximum degree `4` with uniform delay `w = 5`
     has `b_w(G_4) = 11 > 10 = ceil(sqrt(20 * 5))`.
   - For every `m >= 1`, the `(15 m + 5)`-vertex tree `G_{3 m + 1}` of maximum degree `4` with
     uniform delay `W_m = 4 m + 1` satisfies `b_{W_m}(G_{3 m + 1}) = 8 m + 3` while
     `ceil(sqrt((15 m + 5) * (4 m + 1))) <= 8 m + 2`, producing both an unbounded linear additive
     excess `(8 - 2 * sqrt 15) m + O(1)` and a strict multiplicative limit `4 / sqrt 15 > 1`
     (showing that `w_max = o(n)` in Theorem 3.6 cannot be omitted), as well as
     `b_q(G_{3 m + 1}) = 3 > 2 = ceil(sqrt(n_m / q))` for `q = 4 m + 1` in `q`-burning.
   - For every integer `W >= 5`, there exists a finite tree of maximum degree `4` with uniform
     weight `W` violating `b_w(T) <= ceil(sqrt(|V(T)| * W))`.
2. **Matching universal two-phase upper bound and critical phase transition**
   (`two_phase_burning_upper_bound`, `burningNumber_le_two_mul_maxWeight`,
   `two_phase_ratio_upper_bound`, `burningNumber_le_ceil_sqrt_of_subcritical`,
   `exists_chainTree_counterexample_near_ratio`):
   - Via an atomic star-subdivision decomposition of finite trees, every finite nonempty connected
     graph `G` of order `n` with `w_max <= W` and `W <= B <= 2 W` satisfying `n <= 3 B - 2 W` and
     `4 n <= 10 B - 5 W` satisfies `b_w(G) <= B`. In particular, `4 n <= 15 w_max` implies
     `b_w(G) <= 2 w_max` and `b_w(G) < (4 / sqrt 15) * sqrt(n * w_max) + 1`, so `4 / sqrt 15` is
     asymptotically sharp across `4 n <= 15 w_max`, and Conjecture 3.3 holds whenever
     `n <= ((15 + 5 * sqrt 5) / 8) * w_max` and fails across `((15 + 5 * sqrt 5) / 8, 4)`.
3. **Affirmative resolution of the Section 5 weighted spider problem**
   (`generalizedSpider_burningNumber_le_of_le_pathCapacity`,
   `generalizedSpider_burningNumber_le_ceil_sqrt`, `spider_burningNumber_le_ceil_sqrt`):
   - Every finite spider `T` (with at most one, and in particular with exactly one, vertex of
     degree at least `3`) of order `n <= cap_W(B)` and `w_max <= W` satisfies `b_w(T) <= B`, and
     hence every vertex-weighted spider satisfies `b_w(T) <= ceil(sqrt(n * w_max))`.
-/

@[expose] public section

namespace Arxiv261202839

/-! ### Section 1. Vertex-weighted burning, weighted out-ball covers, and `q`-burning -/

/-- Round-by-round first-activation state for vertex-weighted burning (Definition 2.1): initially
(`t = 0`) all vertices are inactive (`none`); in round `t + 1 >= 1`, each already active vertex
retains its first activation round, while each inactive vertex `v` becomes active with first
activation round `some (t + 1)` if `v` is selected as the round-`(t + 1)` source or receives fire
from a neighbor `u` first activated in some round `s` with `s + w u = t + 1`. -/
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

/-- A burning schedule `sched : ℕ → Option V` is legal if, in every round `t + 1 >= 1`, any chosen
source vertex is inactive at the start of round `t + 1`. -/
def IsLegalSchedule {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (sched : ℕ → Option V) : Prop :=
  ∀ t v, sched (t + 1) = some v → activationState G w sched t v = none

/-- Vertex-weighted burning on `(G, w)` completes by round `B >= 1` if some legal schedule
activates every vertex of `G` by the end of round `B` (burning is not required for completion). -/
def CompletesIn {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (B : ℕ) : Prop :=
  1 ≤ B ∧ ∃ sched : ℕ → Option V, IsLegalSchedule G w sched ∧
    ∀ v : V, (activationState G w sched B v).isSome

/-- The vertex-weighted burning number `b_w(G)` (Definition 2.1): the least round `B >= 1` in
which all vertices of `G` can be activated by a legal burning schedule. -/
noncomputable def burningNumber {V : Type*} (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {B : ℕ | CompletesIn G w B}

/-- The maximum vertex weight `w_max = max_{v in V} w(v)` on a finite nonempty vertex type. -/
def maxWeight {V : Type*} [Fintype V] [Nonempty V] (w : V → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty w

/-- Directed walk weight summing vertex delays before the destination (Definition 2.2). -/
def walkInitWeight {V : Type*} {G : SimpleGraph V} (w : V → ℕ) :
    {u v : V} → G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons _ p => w u + walkInitWeight w p

/-- Membership in the directed weighted `k`-neighborhood `N_w(u, k)` (Definition 2.4): existence of
a simple path from `u` to `v` of directed weight at most `k`. -/
def InWeightedBall {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (u : V) (k : ℕ) (v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ walkInitWeight w p ≤ k

/-- Membership in the ordinary closed graph ball of radius `r` around `u`. -/
def InGraphBall {V : Type*} (G : SimpleGraph V) (u : V) (r : ℕ) (v : V) : Prop :=
  ∃ p : G.Walk u v, p.length ≤ r

/-- Round-by-round first-activation state for the `q`-burning process of Mondal, Rajasingh,
Parthiban, and Rajasingh, where up to `q` inactive sources are activated per round and every active
vertex transmits to its neighbors in the very next round. -/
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

/-- A `q`-burning schedule is legal if each round `t + 1 >= 1` selects at most `q` vertices, all
inactive at the start of round `t + 1`. -/
def IsLegalQSchedule {V : Type*} (G : SimpleGraph V) (q : ℕ) (qsched : ℕ → Finset V) : Prop :=
  ∀ t, (qsched (t + 1)).card ≤ q ∧
    ∀ v ∈ qsched (t + 1), qActivationState G qsched t v = none

/-- The `q`-burning process completes by round `T >= 1` if some legal `q`-schedule activates every
vertex by the end of round `T`. -/
def QCompletesIn {V : Type*} (G : SimpleGraph V) (q T : ℕ) : Prop :=
  1 ≤ T ∧ ∃ qsched : ℕ → Finset V, IsLegalQSchedule G q qsched ∧
    ∀ v : V, (qActivationState G qsched T v).isSome

/-- The `q`-burning number `b_q(G)`. -/
noncomputable def qBurningNumber {V : Type*} (G : SimpleGraph V) (q : ℕ) : ℕ :=
  sInf {T : ℕ | QCompletesIn G q T}

private lemma le_maxWeight {V : Type*} [Fintype V] [Nonempty V] (w : V → ℕ) (v : V) :
    w v ≤ maxWeight w :=
  Finset.le_sup' w (Finset.mem_univ v)

private lemma maxWeight_pos {V : Type*} [Fintype V] [Nonempty V] {w : V → ℕ}
    (hw : ∀ v, 0 < w v) : 0 < maxWeight w :=
  lt_of_lt_of_le (hw (Classical.arbitrary V)) (le_maxWeight w _)

private lemma maxWeight_const {V : Type*} [Fintype V] [Nonempty V] (W : ℕ) :
    maxWeight (fun _ : V => W) = W := by
  unfold maxWeight
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
    (Finset.le_sup' (fun _ : V => W) (Finset.mem_univ (Classical.arbitrary V)))

private lemma ceil_sqrt_nat_le_iff (M B : ℕ) :
    ⌈Real.sqrt (M : ℝ)⌉₊ ≤ B ↔ M ≤ B ^ 2 := by
  constructor
  · intro h
    have h1 : Real.sqrt (M : ℝ) ≤ (B : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h2 : (M : ℝ) ≤ (B : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M), Real.sqrt_nonneg (M : ℝ)]
    exact_mod_cast h2
  · intro h
    exact Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg B, by exact_mod_cast h⟩)

private lemma lt_ceil_sqrt_nat_iff (M B : ℕ) :
    B < ⌈Real.sqrt (M : ℝ)⌉₊ ↔ B ^ 2 < M := by
  rw [← not_le, ceil_sqrt_nat_le_iff, not_le]

private lemma ceil_sqrt_mul_le_iff (n W B : ℕ) :
    ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ ≤ B ↔ n * W ≤ B ^ 2 := by
  rw [← Nat.cast_mul, ceil_sqrt_nat_le_iff]

private lemma lt_ceil_sqrt_mul_iff (n W B : ℕ) :
    B < ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ ↔ B ^ 2 < n * W := by
  rw [← Nat.cast_mul, lt_ceil_sqrt_nat_iff]

private lemma mul_le_sq_ceil_sqrt (n W : ℕ) :
    n * W ≤ ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ ^ 2 :=
  (ceil_sqrt_mul_le_iff n W _).mp le_rfl

private lemma ceil_sqrt_div_le_iff (n q B : ℕ) (hq : 0 < q) :
    ⌈Real.sqrt ((n : ℝ) / (q : ℝ))⌉₊ ≤ B ↔ n ≤ B ^ 2 * q := by
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  constructor
  · intro h
    have h1 : Real.sqrt ((n : ℝ) / (q : ℝ)) ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h2 : (n : ℝ) / (q : ℝ) ≤ (B : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg (α := ℝ) n) hqr.le),
        Real.sqrt_nonneg ((n : ℝ) / (q : ℝ))]
    have h3 : (n : ℝ) ≤ (B : ℝ) ^ 2 * (q : ℝ) := (div_le_iff₀ hqr).mp h2
    exact_mod_cast h3
  · intro h
    refine Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg B, ?_⟩)
    rw [div_le_iff₀ hqr]
    exact_mod_cast h

private lemma activationState_pos_le {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {sched : ℕ → Option V} :
    ∀ {t : ℕ} {v : V} {s : ℕ}, activationState G w sched t v = some s → 1 ≤ s ∧ s ≤ t
  | 0, _, _, h => by simp [activationState] at h
  | t + 1, v, s, h => by
    simp only [activationState] at h
    cases hprev : activationState G w sched t v with
    | some s₀ =>
      rw [hprev] at h; injection h with hs
      obtain ⟨h1, h2⟩ := activationState_pos_le hprev
      omega
    | none =>
      rw [hprev] at h
      split_ifs at h
      injection h with hs; omega

private lemma activationState_mono {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {sched : ℕ → Option V} {v : V} {s : ℕ} :
    ∀ {t t' : ℕ}, t ≤ t' → activationState G w sched t v = some s →
      activationState G w sched t' v = some s
  | t, t', hle, h => by
    induction hle with
    | refl => exact h
    | @step m _ ih => simp only [activationState, ih]

private lemma activationState_event {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {sched : ℕ → Option V} :
    ∀ {t : ℕ} {v : V} {s : ℕ}, activationState G w sched t v = some s →
      ∃ r : ℕ, s = r + 1 ∧ activationState G w sched r v = none ∧
        (sched (r + 1) = some v ∨
          ∃ u, G.Adj u v ∧ ∃ a, activationState G w sched r u = some a ∧ a + w u = r + 1)
  | 0, _, _, h => by simp [activationState] at h
  | t + 1, v, s, h => by
    simp only [activationState] at h
    cases hprev : activationState G w sched t v with
    | some s₀ =>
      rw [hprev] at h; injection h with hs; subst hs
      exact activationState_event hprev
    | none =>
      rw [hprev] at h
      split_ifs at h with hev
      injection h with hs; exact ⟨t, hs.symm, hprev, hev⟩

private lemma activationState_le_of_source {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {sched : ℕ → Option V} {t : ℕ} {v : V} (h : sched (t + 1) = some v) :
    ∃ s ≤ t + 1, activationState G w sched (t + 1) v = some s := by
  simp only [activationState]
  cases hprev : activationState G w sched t v with
  | some s₀ => exact ⟨s₀, by have := (activationState_pos_le hprev).2; omega, rfl⟩
  | none =>
    have hev : sched (t + 1) = some v ∨
        ∃ u, G.Adj u v ∧ ∃ s, activationState G w sched t u = some s ∧ s + w u = t + 1 :=
      Or.inl h
    rw [if_pos hev]; exact ⟨t + 1, le_rfl, rfl⟩

private lemma activationState_le_of_adj {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {sched : ℕ → Option V} {u v : V} {t s : ℕ} (hw : 0 < w u) (hadj : G.Adj u v)
    (hu : activationState G w sched t u = some s) :
    ∃ s' ≤ s + w u, activationState G w sched (s + w u) v = some s' := by
  obtain ⟨hs1, hst⟩ := activationState_pos_le hu
  obtain ⟨r, hr⟩ : ∃ r, s + w u = r + 1 := ⟨s + w u - 1, by omega⟩
  have hus : activationState G w sched s u = some s := by
    obtain ⟨r₀, rfl, _, hev⟩ := activationState_event hu
    simp only [activationState]
    cases hp : activationState G w sched r₀ u with
    | some a =>
      have := (activationState_mono (by omega : r₀ + 1 ≤ t)
        (by simp [activationState, hp] : activationState G w sched (r₀ + 1) u = some a))
      have hle := (activationState_pos_le hp).2
      rw [hu] at this; injection this with ha; omega
    | none => rw [if_pos hev]
  have hur : activationState G w sched r u = some s :=
    activationState_mono (by omega) hus
  rw [hr]; simp only [activationState]
  cases hpv : activationState G w sched r v with
  | some s₀ => exact ⟨s₀, by have := (activationState_pos_le hpv).2; omega, rfl⟩
  | none =>
    have hev : sched (r + 1) = some v ∨
        ∃ u', G.Adj u' v ∧ ∃ a, activationState G w sched r u' = some a ∧ a + w u' = r + 1 :=
      Or.inr ⟨u, hadj, s, hur, hr⟩
    rw [if_pos hev]; exact ⟨r + 1, le_rfl, rfl⟩

private noncomputable def greedyPair {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (f : ℕ → V) :
    ℕ → (V → Option ℕ) × Option V
  | 0 => (fun _ => none, none)
  | t + 1 =>
    let st := (greedyPair G w f t).1
    let src : Option V := @ite _ (st (f t) = none) (Classical.propDecidable _) (some (f t)) none
    let st' : V → Option ℕ := fun v =>
      match st v with
      | some s => some s
      | none =>
        @ite _ (src = some v ∨ ∃ u, G.Adj u v ∧ ∃ s, st u = some s ∧ s + w u = t + 1)
          (Classical.propDecidable _) (some (t + 1)) none
    (st', src)

private noncomputable def greedySched {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (f : ℕ → V)
    (t : ℕ) : Option V :=
  (greedyPair G w f t).2

private lemma activationState_greedySched {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (f : ℕ → V) : ∀ t, activationState G w (greedySched G w f) t = (greedyPair G w f t).1
  | 0 => rfl
  | t + 1 => by
    funext v
    have ih := activationState_greedySched G w f t
    dsimp only [activationState, greedySched, greedyPair]
    rw [ih]
    cases (greedyPair G w f t).1 v <;> rfl

private lemma isLegalSchedule_greedySched {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (f : ℕ → V) : IsLegalSchedule G w (greedySched G w f) := by
  intro t v h
  rw [activationState_greedySched]
  simp only [greedySched, greedyPair] at h
  split_ifs at h with hnone
  injection h with hv; exact hv ▸ hnone

private lemma greedySched_activates {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (f : ℕ → V)
    (t : ℕ) : ∃ s ≤ t + 1, activationState G w (greedySched G w f) (t + 1) (f t) = some s := by
  cases h : activationState G w (greedySched G w f) t (f t) with
  | some s =>
    exact ⟨s, by have := (activationState_pos_le h).2; omega,
      activationState_mono (Nat.le_succ t) h⟩
  | none =>
    have hsrc : greedySched G w f (t + 1) = some (f t) := by
      rw [activationState_greedySched] at h
      simp only [greedySched, greedyPair, if_pos h]
    exact activationState_le_of_source hsrc

private lemma walkInitWeight_append {V : Type*} {G : SimpleGraph V} (w : V → ℕ)
    {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    walkInitWeight w (p.append q) = walkInitWeight w p + walkInitWeight w q := by
  induction p with
  | nil => simp [walkInitWeight]
  | cons h p ih => simp [walkInitWeight, ih, Nat.add_assoc]

private lemma walkInitWeight_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (w : V → ℕ) :
    ∀ {u v : V} (p : G.Walk u v), walkInitWeight w p.bypass ≤ walkInitWeight w p
  | _, _, .nil => le_rfl
  | _, _, .cons h p => by
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hmem
    · have h2 : p.bypass = (p.bypass.takeUntil _ hmem).append (p.bypass.dropUntil _ hmem) :=
        (SimpleGraph.Walk.take_spec p.bypass hmem).symm
      have h1' := walkInitWeight_bypass_le w p
      rw [h2, walkInitWeight_append] at h1'
      have h3 : walkInitWeight w (p.bypass.dropUntil _ hmem) ≤ walkInitWeight w p := by omega
      simp only [walkInitWeight]; omega
    · simp only [walkInitWeight]
      exact Nat.add_le_add_left (walkInitWeight_bypass_le w p) _

private lemma inWeightedBall_iff_walk {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (u : V) (k : ℕ) (v : V) :
    InWeightedBall G w u k v ↔ ∃ p : G.Walk u v, walkInitWeight w p ≤ k := by
  classical
  refine ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p.bypass, p.bypass_isPath, ?_⟩⟩
  exact (walkInitWeight_bypass_le w p).trans hp

private lemma walkInitWeight_const {V : Type*} {G : SimpleGraph V} (W : ℕ) :
    ∀ {u v : V} (p : G.Walk u v), walkInitWeight (fun _ => W) p = W * p.length
  | _, _, .nil => by simp [walkInitWeight]
  | _, _, .cons _ p => by
    simp only [walkInitWeight, SimpleGraph.Walk.length_cons, walkInitWeight_const W p]
    ring

private lemma activationState_le_of_walk {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {sched : ℕ → Option V} (hw : ∀ v, 0 < w v) :
    ∀ {u v : V} (p : G.Walk u v) {t s : ℕ},
      activationState G w sched t u = some s →
      ∃ s' ≤ s + walkInitWeight w p,
        activationState G w sched (max t (s + walkInitWeight w p)) v = some s'
  | _, _, .nil, t, s, hu => ⟨s, by simp [walkInitWeight], by
      simpa [walkInitWeight, Nat.max_eq_left (activationState_pos_le hu).2] using hu⟩
  | u, _, .cons h p, t, s, hu => by
    obtain ⟨s₁, hs₁, hu₁⟩ := activationState_le_of_adj (hw u) h hu
    obtain ⟨s₂, hs₂, hu₂⟩ := activationState_le_of_walk hw p hu₁
    refine ⟨s₂, by simp only [walkInitWeight]; omega, ?_⟩
    exact activationState_mono (by simp only [walkInitWeight]; omega) hu₂

/-- Out-ball covering characterization of vertex-weighted burning (Lemma 2.5): for any nonempty
graph `G`, positive vertex weights `w`, and horizon `B >= 1`, `CompletesIn G w B` holds if and only
if `V` is covered by the directed weighted neighborhoods `N_w(x_i, B - 1 - i)` for `i : Fin B`. -/
theorem completesIn_iff_weightedCover {V : Type*} [Nonempty V] (G : SimpleGraph V) (w : V → ℕ)
    (hw : ∀ v, 0 < w v) {B : ℕ} (hB : 1 ≤ B) :
    CompletesIn G w B ↔
      ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B, InWeightedBall G w (x i) (B - 1 - i.1) v := by
  constructor
  · rintro ⟨_, sched, _, hdone⟩
    let d : V := Classical.arbitrary V
    let x : Fin B → V := fun i => (sched (i.1 + 1)).getD d
    refine ⟨x, fun v => ?_⟩
    have hreach : ∀ s : ℕ, ∀ u t, activationState G w sched t u = some s → s ≤ B →
        ∃ i : Fin B, ∃ p : G.Walk (x i) u, i.1 + 1 + walkInitWeight w p ≤ s := by
      intro s
      induction s using Nat.strong_induction_on with
      | h s ih =>
        intro u t hu hsB
        obtain ⟨r, rfl, _, hev⟩ := activationState_event hu
        rcases hev with hsrc | ⟨u', hadj, a, hu', ha⟩
        · have hx : x ⟨r, by omega⟩ = u := by simp [x, hsrc]
          refine ⟨⟨r, by omega⟩, SimpleGraph.Walk.nil.copy hx.symm rfl, ?_⟩
          cases hx; simp [walkInitWeight]
        · have ha_lt : a < r + 1 := by have := hw u'; omega
          obtain ⟨i, p, hp⟩ := ih a ha_lt u' r hu' (by omega)
          refine ⟨i, p.append (.cons hadj .nil), ?_⟩
          rw [walkInitWeight_append]
          simp only [walkInitWeight]; omega
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hdone v)
    obtain ⟨i, p, hp⟩ := hreach s v B hs (activationState_pos_le hs).2
    refine ⟨i, (inWeightedBall_iff_walk G w (x i) _ v).mpr ⟨p, ?_⟩⟩
    have := i.2; have := (activationState_pos_le hs).2; omega
  · rintro ⟨x, hcov⟩
    let d : V := Classical.arbitrary V
    let f : ℕ → V := fun t => if h : t < B then x ⟨t, h⟩ else d
    refine ⟨hB, greedySched G w f, isLegalSchedule_greedySched G w f, fun v => ?_⟩
    obtain ⟨i, p, _, hp⟩ := hcov v
    obtain ⟨s, hs, hact⟩ := greedySched_activates G w f i.1
    have hfi : f i.1 = x i := dif_pos i.2
    rw [hfi] at hact
    obtain ⟨s', _, hv⟩ := activationState_le_of_walk hw p hact
    exact Option.isSome_iff_exists.mpr ⟨s', activationState_mono (by omega) hv⟩

private lemma completesIn_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {w : V → ℕ} (hw : ∀ v, 0 < w v) : CompletesIn G w (Fintype.card V) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [completesIn_iff_weightedCover G w hw hpos]
  let e := (Fintype.equivFin V).symm
  refine ⟨e, fun v => ⟨e.symm v, ?_⟩⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp [walkInitWeight]⟩

private lemma burningNumber_le_iff {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    {w : V → ℕ} (hw : ∀ v, 0 < w v) {B : ℕ} :
    burningNumber G w ≤ B ↔ ∃ B' ≤ B, CompletesIn G w B' := by
  cases nonempty_fintype V
  constructor
  · intro h
    have hmem : burningNumber G w ∈ {B' : ℕ | CompletesIn G w B'} :=
      Nat.sInf_mem ⟨Fintype.card V, completesIn_card G hw⟩
    exact ⟨burningNumber G w, h, hmem⟩
  · rintro ⟨B', hle, hB'⟩
    exact (Nat.sInf_le hB').trans hle

private lemma completesIn_mono_horizon {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {w : V → ℕ} (hw : ∀ v, 0 < w v) {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) (h : CompletesIn G w B₁) :
    CompletesIn G w B₂ := by
  have hB₁ : 1 ≤ B₁ := h.1
  rw [completesIn_iff_weightedCover G w hw hB₁] at h
  rw [completesIn_iff_weightedCover G w hw (by omega)]
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => if hi : i.1 < B₁ then x ⟨i.1, hi⟩ else Classical.arbitrary V, fun v => ?_⟩
  obtain ⟨i, p, hp, hwle⟩ := hx v
  refine ⟨⟨i.1, by omega⟩, ?_⟩
  simp only [dif_pos i.2]
  exact ⟨p, hp, by omega⟩

/-- Equivalent out-ball covering criterion for `burningNumber G w <= B` on a finite nonempty
vertex-weighted graph (Lemma 2.5). -/
theorem burningNumber_le_iff_weightedCover {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (w : V → ℕ) (hw : ∀ v, 0 < w v) {B : ℕ} (hB : 1 ≤ B) :
    burningNumber G w ≤ B ↔
      ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B, InWeightedBall G w (x i) (B - 1 - i.1) v := by
  rw [← completesIn_iff_weightedCover G w hw hB, burningNumber_le_iff hw]
  exact ⟨fun ⟨B', hle, h'⟩ => completesIn_mono_horizon hw hle h', fun h => ⟨B, le_rfl, h⟩⟩

private lemma burningNumber_pos_and_le_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {w : V → ℕ} (hw : ∀ v, 0 < w v) :
    1 ≤ burningNumber G w ∧ burningNumber G w ≤ Fintype.card V := by
  have hmem : burningNumber G w ∈ {B : ℕ | CompletesIn G w B} :=
    Nat.sInf_mem ⟨Fintype.card V, completesIn_card G hw⟩
  exact ⟨hmem.1, Nat.sInf_le (completesIn_card G hw)⟩

private lemma burningNumber_le_iff_const_cover {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {W B : ℕ} (hW : 0 < W) (hB : 1 ≤ B) :
    burningNumber G (fun _ => W) ≤ B ↔
      ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B, InGraphBall G (x i) ((B - 1 - i.1) / W) v := by
  rw [burningNumber_le_iff_weightedCover G (fun _ => W) (fun _ => hW) hB]
  have hball : ∀ u k v, InWeightedBall G (fun _ => W) u k v ↔ InGraphBall G u (k / W) v := by
    intro u k v
    rw [inWeightedBall_iff_walk, InGraphBall]
    refine exists_congr fun p => ?_
    rw [walkInitWeight_const, Nat.le_div_iff_mul_le hW, Nat.mul_comm]
  simp only [hball]

private lemma burningNumber_mono_graph_weight {V : Type*} [Finite V] [Nonempty V]
    {H G : SimpleGraph V} (hHG : H ≤ G) {w₁ w₂ : V → ℕ} (hw₁ : ∀ v, 0 < w₁ v)
    (hw₂ : ∀ v, 0 < w₂ v) (hw : ∀ v, w₁ v ≤ w₂ v) :
    burningNumber G w₁ ≤ burningNumber H w₂ := by
  cases nonempty_fintype V
  have hB : 1 ≤ burningNumber H w₂ := (burningNumber_pos_and_le_card H hw₂).1
  obtain ⟨x, hx⟩ := (burningNumber_le_iff_weightedCover H w₂ hw₂ hB).mp le_rfl
  rw [burningNumber_le_iff_weightedCover G w₁ hw₁ hB]
  refine ⟨x, fun v => ?_⟩
  obtain ⟨i, p, _, hp⟩ := hx v
  refine ⟨i, (inWeightedBall_iff_walk G w₁ _ _ v).mpr ⟨p.mapLe hHG, ?_⟩⟩
  have hle : ∀ {a b : V} (q : H.Walk a b),
      walkInitWeight w₁ (q.mapLe hHG) ≤ walkInitWeight w₂ q := by
    intro a b q
    induction q with
    | nil => simp [walkInitWeight]
    | cons h q ih => simp only [SimpleGraph.Walk.mapLe, walkInitWeight]; exact add_le_add (hw _) ih
  exact (hle p).trans hp

private lemma burningNumber_comap_equiv {V U : Type*} [Finite V] [Finite U]
    [Nonempty V] [Nonempty U] (G : SimpleGraph V) (e : U ≃ V) {w : V → ℕ}
    (hw : ∀ v, 0 < w v) :
    burningNumber (G.comap e) (w ∘ e) = burningNumber G w := by
  cases nonempty_fintype V; cases nonempty_fintype U
  have hmap : ∀ (H₁ : SimpleGraph V) (H₂ : SimpleGraph U) (f : V ≃ U)
      (_ : ∀ a b, H₁.Adj a b → H₂.Adj (f a) (f b)) (u₁ : V → ℕ) (u₂ : U → ℕ)
      (_ : ∀ v, 0 < u₁ v) (_ : ∀ v, 0 < u₂ v) (_ : ∀ a, u₂ (f a) = u₁ a),
      burningNumber H₂ u₂ ≤ burningNumber H₁ u₁ := by
    intro H₁ H₂ f hf u₁ u₂ hu₁ hu₂ hu
    have hB := (burningNumber_pos_and_le_card H₁ hu₁).1
    obtain ⟨x, hx⟩ := (burningNumber_le_iff_weightedCover H₁ u₁ hu₁ hB).mp le_rfl
    rw [burningNumber_le_iff_weightedCover H₂ u₂ hu₂ hB]
    refine ⟨fun i => f (x i), fun v => ?_⟩
    obtain ⟨i, p, _, hp⟩ := hx (f.symm v)
    have hlift : ∀ {a b} (q : H₁.Walk a b),
        ∃ q' : H₂.Walk (f a) (f b), walkInitWeight u₂ q' = walkInitWeight u₁ q := by
      intro a b q
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons a _ _ h q ih =>
        obtain ⟨q', hq'⟩ := ih
        exact ⟨.cons (hf _ _ h) q', by simp [walkInitWeight, hu a, hq']⟩
    obtain ⟨q', hq'⟩ := hlift p
    refine ⟨i, (inWeightedBall_iff_walk H₂ u₂ _ _ v).mpr ?_⟩
    refine ⟨q'.copy rfl (f.apply_symm_apply v), ?_⟩
    have hcw : ∀ {a b a' b'} (r : H₂.Walk a b) (h1 : a = a') (h2 : b = b'),
        walkInitWeight u₂ (r.copy h1 h2) = walkInitWeight u₂ r := by
      intro _ _ _ _ r h1 h2; subst h1 h2; rfl
    rw [hcw, hq']; exact hp
  refine le_antisymm ?_ ?_
  · exact hmap G (G.comap e) e.symm (fun a b h => by simpa using h) w (w ∘ e) hw
      (fun u => hw (e u)) (fun a => by simp)
  · have hB := (burningNumber_pos_and_le_card (G.comap e) (fun u => hw (e u))).1
    obtain ⟨x, hx⟩ := (burningNumber_le_iff_weightedCover (G.comap e) (w ∘ e)
      (fun u => hw (e u)) hB).mp le_rfl
    change burningNumber G w ≤ burningNumber (G.comap e) (fun u => w (e u))
    rw [burningNumber_le_iff_weightedCover G w hw hB]
    refine ⟨fun i => e (x i), fun v => ?_⟩
    obtain ⟨i, q₀, _, hp⟩ := hx (e.symm v)
    have hlift : ∀ {a b} (q : (G.comap e).Walk a b),
        ∃ q' : G.Walk (e a) (e b), walkInitWeight w q' = walkInitWeight (w ∘ e) q := by
      intro a b q; induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | cons h q ih =>
        obtain ⟨q', hq'⟩ := ih
        exact ⟨.cons h q', by simp [walkInitWeight, hq']⟩
    obtain ⟨q', hq'⟩ := hlift q₀
    refine ⟨i, (inWeightedBall_iff_walk G w _ _ v).mpr
      ⟨q'.copy rfl (e.apply_symm_apply v), ?_⟩⟩
    have hcw : ∀ {a b a' b'} (r : G.Walk a b) (h1 : a = a') (h2 : b = b'),
        walkInitWeight w (r.copy h1 h2) = walkInitWeight w r := by
      intro _ _ _ _ r h1 h2; subst h1 h2; rfl
    rw [hcw, hq']; exact hp

private lemma qActivationState_pos_le {V : Type*} {G : SimpleGraph V}
    {qsched : ℕ → Finset V} :
    ∀ {t : ℕ} {v : V} {s : ℕ}, qActivationState G qsched t v = some s → 1 ≤ s ∧ s ≤ t
  | 0, _, _, h => by simp [qActivationState] at h
  | t + 1, v, s, h => by
    simp only [qActivationState] at h
    cases hp : qActivationState G qsched t v with
    | some s₀ =>
      rw [hp] at h; injection h with hs
      obtain ⟨h1, h2⟩ := qActivationState_pos_le hp; omega
    | none =>
      rw [hp] at h; split_ifs at h
      injection h with hs; omega

private lemma qActivationState_mono {V : Type*} {G : SimpleGraph V}
    {qsched : ℕ → Finset V} {v : V} {s : ℕ} {t t' : ℕ} (hle : t ≤ t')
    (h : qActivationState G qsched t v = some s) :
    qActivationState G qsched t' v = some s := by
  induction hle with
  | refl => exact h
  | step _ ih => simp only [qActivationState, ih]

private lemma qActivationState_event {V : Type*} {G : SimpleGraph V}
    {qsched : ℕ → Finset V} :
    ∀ {t : ℕ} {v : V} {s : ℕ}, qActivationState G qsched t v = some s →
      ∃ r : ℕ, s = r + 1 ∧
        (v ∈ qsched (r + 1) ∨ ∃ u, G.Adj u v ∧ qActivationState G qsched r u = some r)
  | 0, _, _, h => by simp [qActivationState] at h
  | t + 1, v, s, h => by
    simp only [qActivationState] at h
    cases hp : qActivationState G qsched t v with
    | some s₀ =>
      rw [hp] at h; injection h with hs; subst hs; exact qActivationState_event hp
    | none =>
      rw [hp] at h; split_ifs at h with hev
      injection h with hs; exact ⟨t, hs.symm, hev⟩

private noncomputable def greedyQPair {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (F : ℕ → Finset V) : ℕ → (V → Option ℕ) × Finset V
  | 0 => (fun _ => none, ∅)
  | t + 1 =>
    let st := (greedyQPair G F t).1
    let src := (F t).filter fun v => @decide (st v = none) (Classical.propDecidable _)
    let st' : V → Option ℕ := fun v =>
      match st v with
      | some s => some s
      | none =>
        @ite _ (v ∈ src ∨ ∃ u, G.Adj u v ∧ st u = some t)
          (Classical.propDecidable _) (some (t + 1)) none
    (st', src)

private lemma qCompletesIn_iff_const_completesIn {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {q T : ℕ} (hq : 0 < q) (hT : 1 ≤ T) :
    QCompletesIn G q T ↔ burningNumber G (fun _ => q) ≤ q * T := by
  classical
  have hqT : 1 ≤ q * T := Nat.mul_pos hq hT
  rw [burningNumber_le_iff_const_cover G hq hqT]
  constructor
  · rintro ⟨_, qsched, hleg, hdone⟩
    have hlist : ∀ r : Fin T, ∃ g : Fin q → V, ∀ v ∈ qsched (r.1 + 1), ∃ j : Fin q, g j = v := by
      intro r
      have hcard := (hleg r.1).1
      let L := (qsched (r.1 + 1)).toList
      refine ⟨fun j => if hj : j.1 < L.length then L[j.1] else Classical.arbitrary V,
        fun v hv => ?_⟩
      have hmem : v ∈ L := Finset.mem_toList.mpr hv
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hlt : idx < q := lt_of_lt_of_le hidx (by simpa [L] using hcard)
      exact ⟨⟨idx, hlt⟩, by simp [dif_pos hidx, hget]⟩
    choose g hg using hlist
    let x : Fin (q * T) → V := fun i =>
      g ⟨i.1 / q, Nat.div_lt_of_lt_mul i.2⟩ ⟨i.1 % q, Nat.mod_lt _ hq⟩
    refine ⟨x, fun v => ?_⟩
    have hreach : ∀ s u t, qActivationState G qsched t u = some s → s ≤ T →
        ∃ r : Fin T, ∃ j : Fin q, ∃ p : G.Walk (g r j) u, r.1 + 1 + p.length ≤ s := by
      intro s
      induction s using Nat.strong_induction_on with
      | h s ih =>
        intro u t hu hsT
        obtain ⟨r, rfl, hev⟩ := qActivationState_event hu
        rcases hev with hmem | ⟨u', hadj, hu'⟩
        · obtain ⟨j, hj⟩ := hg ⟨r, by omega⟩ u hmem
          exact ⟨⟨r, by omega⟩, j, SimpleGraph.Walk.nil.copy hj.symm rfl, by simp⟩
        · have hr1 : 1 ≤ r := (qActivationState_pos_le hu').1
          obtain ⟨r₀, j, p, hp⟩ := ih r (Nat.lt_succ_self r) u' r hu' (by omega)
          exact ⟨r₀, j, p.append (.cons hadj .nil), by simp; omega⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hdone v)
    obtain ⟨r, j, p, hp⟩ := hreach s v T hs (qActivationState_pos_le hs).2
    have hi_lt : r.1 * q + j.1 < q * T := by
      have : (r.1 + 1) * q ≤ T * q := Nat.mul_le_mul_right q r.2
      linarith [j.2]
    refine ⟨⟨r.1 * q + j.1, hi_lt⟩, ?_⟩
    have hdiv : (r.1 * q + j.1) / q = r.1 := by
      rw [Nat.mul_comm r.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt j.2, Nat.add_zero]
    have hmod : (r.1 * q + j.1) % q = j.1 := by
      rw [Nat.mul_comm r.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hx_eq : x ⟨r.1 * q + j.1, hi_lt⟩ = g r j := by
      simp only [x]; congr 1 <;> exact Fin.ext (by assumption)
    have hrad : T - 1 - r.1 ≤ (q * T - 1 - (r.1 * q + j.1)) / q := by
      rw [Nat.le_div_iff_mul_le hq]
      have : (r.1 + 1) * q ≤ T * q := Nat.mul_le_mul_right q r.2
      have hsub : (T - 1 - r.1) * q + (r.1 + 1) * q = T * q := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul : (r.1 + 1) * q = r.1 * q + q := Nat.succ_mul r.1 q
      have hj2 := j.2; rw [Nat.mul_comm q T]; omega
    refine ⟨p.copy hx_eq.symm rfl, ?_⟩
    rw [SimpleGraph.Walk.length_copy]
    have hsT : s ≤ T := (qActivationState_pos_le hs).2
    have hrp : r.1 + 1 + p.length ≤ s := hp
    exact le_trans (by omega : p.length ≤ T - 1 - r.1) hrad
  · rintro ⟨x, hcov⟩
    let F : ℕ → Finset V := fun r =>
      if hr : r < T then
        Finset.univ.image fun j : Fin q =>
          x ⟨r * q + j.1, by have := Nat.mul_le_mul_right q hr; linarith [j.2]⟩
      else ∅
    let qsched : ℕ → Finset V := fun t => (greedyQPair G F t).2
    have hst : ∀ t, qActivationState G qsched t = (greedyQPair G F t).1 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        funext v
        dsimp only [qActivationState, qsched, greedyQPair]
        rw [ih]
        cases (greedyQPair G F t).1 v <;> rfl
    have hleg : IsLegalQSchedule G q qsched := by
      intro t
      refine ⟨?_, ?_⟩
      · refine (Finset.card_filter_le _ _).trans ?_
        simp only [F]; split_ifs with ht
        · exact Finset.card_image_le.trans (by simp)
        · simp
      · intro v hv
        rw [hst]; simp only [qsched, greedyQPair, Finset.mem_filter] at hv
        exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hv.2
    have hsrc : ∀ t v, v ∈ F t → ∃ s ≤ t + 1, qActivationState G qsched (t + 1) v = some s := by
      intro t v hv
      cases hp : qActivationState G qsched t v with
      | some s =>
        exact ⟨s, by have := (qActivationState_pos_le hp).2; omega,
          qActivationState_mono (Nat.le_succ t) hp⟩
      | none =>
        refine ⟨t + 1, le_rfl, ?_⟩
        simp only [qActivationState, hp]
        have hmem : v ∈ qsched (t + 1) := by
          rw [hst] at hp
          simp only [qsched, greedyQPair, Finset.mem_filter]
          exact ⟨hv, @decide_eq_true _ (Classical.propDecidable _) hp⟩
        rw [if_pos (Or.inl hmem)]
    have hstep : ∀ {u v t s}, G.Adj u v → qActivationState G qsched t u = some s →
        ∃ s' ≤ s + 1, qActivationState G qsched (max t (s + 1)) v = some s' := by
      intro u v t s hadj hu
      have hus : qActivationState G qsched s u = some s := by
        obtain ⟨r, rfl, hev⟩ := qActivationState_event hu
        cases hp : qActivationState G qsched r u with
        | some a =>
          have h1 : qActivationState G qsched (r + 1) u = some a := by simp [qActivationState, hp]
          have h2 := qActivationState_mono (by have := (qActivationState_pos_le hu).2; omega) h1
          rw [hu] at h2; exact h2 ▸ h1
        | none => simp only [qActivationState, hp, if_pos hev]
      have h1 : ∃ s' ≤ s + 1, qActivationState G qsched (s + 1) v = some s' := by
        simp only [qActivationState]
        cases hpv : qActivationState G qsched s v with
        | some a => exact ⟨a, by have := (qActivationState_pos_le hpv).2; omega, rfl⟩
        | none =>
          have hev : v ∈ qsched (s + 1) ∨
              ∃ u', G.Adj u' v ∧ qActivationState G qsched s u' = some s :=
            Or.inr ⟨u, hadj, hus⟩
          rw [if_pos hev]; exact ⟨s + 1, le_rfl, rfl⟩
      obtain ⟨s', hs', hv⟩ := h1
      exact ⟨s', hs', qActivationState_mono (Nat.le_max_right _ _) hv⟩
    have hwalk : ∀ {a b} (p : G.Walk a b) {t s}, qActivationState G qsched t a = some s →
        ∃ s' ≤ s + p.length, qActivationState G qsched (max t (s + p.length)) b = some s' := by
      intro a b p
      induction p with
      | nil => intro t s ha; exact ⟨s, le_rfl, by
          simpa [Nat.max_eq_left (qActivationState_pos_le ha).2] using ha⟩
      | cons h p ih =>
        intro t s ha
        obtain ⟨s₁, hs₁, h₁⟩ := hstep h ha
        obtain ⟨s₂, hs₂, h₂⟩ := ih h₁
        exact ⟨s₂, by simp; omega, qActivationState_mono (by simp; omega) h₂⟩
    refine ⟨hT, qsched, hleg, fun v => ?_⟩
    obtain ⟨i, p, hp⟩ := hcov v
    let r : ℕ := i.1 / q
    let j : Fin q := ⟨i.1 % q, Nat.mod_lt _ hq⟩
    have hr : r < T := Nat.div_lt_of_lt_mul i.2
    have hmem : x i ∈ F r := by
      simp only [F, dif_pos hr, Finset.mem_image]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      congr 1; exact Fin.ext (by dsimp [r, j]; rw [Nat.mul_comm, Nat.div_add_mod])
    obtain ⟨s, hs, hact⟩ := hsrc r (x i) hmem
    obtain ⟨s', _, hv⟩ := hwalk p hact
    have hrad : (q * T - 1 - i.1) / q ≤ T - 1 - r := by
      rw [Nat.div_le_iff_le_mul_add_pred hq]
      have hdiv : q * r + j.1 = i.1 := Nat.div_add_mod i.1 q
      have hsub : q * (T - 1 - r) + (q * r + q) = q * T := by
        rw [show q * r + q = q * (r + 1) by ring, ← Nat.mul_add]; congr 1; omega
      have hj2 : j.1 < q := j.2; have hi2 : i.1 < q * T := i.2
      omega
    exact Option.isSome_iff_exists.mpr ⟨s', qActivationState_mono (by omega) hv⟩

/-- Block-grouping relation between uniform-weight burning and `q`-burning (Theorem 2.6): for every
finite nonempty graph `G` and every integer `q >= 1`, `b_q(G) = ceil(b_q^{wt}(G) / q)`. -/
theorem qBurningNumber_eq_ceil_div {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {q : ℕ} (hq : 0 < q) :
    qBurningNumber G q = (burningNumber G (fun _ => q) + q - 1) / q := by
  cases nonempty_fintype V
  set B := burningNumber G (fun _ => q)
  have hB : 1 ≤ B := (burningNumber_pos_and_le_card G (fun _ => hq)).1
  set T₀ := (B + q - 1) / q
  have hT₀ : 1 ≤ T₀ := by
    rw [Nat.le_div_iff_mul_le hq]; omega
  have hB_le : B ≤ q * T₀ := by
    have h1 : B + q - 1 < q * T₀ + q := by
      have hmod := Nat.mod_lt (B + q - 1) hq
      have hdm := Nat.div_add_mod (B + q - 1) q
      change q * T₀ + (B + q - 1) % q = B + q - 1 at hdm
      omega
    omega
  have hcomp : QCompletesIn G q T₀ :=
    (qCompletesIn_iff_const_completesIn G hq hT₀).mpr hB_le
  refine le_antisymm (Nat.sInf_le hcomp) ?_
  have hmem : qBurningNumber G q ∈ {T : ℕ | QCompletesIn G q T} := Nat.sInf_mem ⟨T₀, hcomp⟩
  have hle : B ≤ q * qBurningNumber G q :=
    (qCompletesIn_iff_const_completesIn G hq hmem.1).mp hmem
  change (B + q - 1) / q ≤ qBurningNumber G q
  rw [Nat.div_le_iff_le_mul_add_pred hq]
  have : q * qBurningNumber G q = qBurningNumber G q * q := Nat.mul_comm _ _
  omega

/-! ### Section 2. `S(2, 2)`-chain trees and disproof of Conjecture 3.3 -/

/-- Vertex set of the `k`-block `S(2, 2)`-chain tree `G_k`: block `i : Fin k` consists of the hub
`(i, 0)` together with two pendant two-edge paths `(i, 0) - (i, 1) - (i, 2)` and
`(i, 0) - (i, 3) - (i, 4)`. -/
abbrev ChainVert (k : ℕ) : Type := Fin k × Fin 5

/-- Directed generating adjacency of the `k`-block `S(2, 2)`-chain tree `G_k`: spine edges
`(i, 0) - (i + 1, 0)` and internal block edges `(i, 0) - (i, 1) - (i, 2)` and
`(i, 0) - (i, 3) - (i, 4)`. -/
def chainAdjAux (k : ℕ) (u v : ChainVert k) : Prop :=
  (u.2.1 = 0 ∧ v.2.1 = 0 ∧ u.1.1 + 1 = v.1.1) ∨
  (u.1 = v.1 ∧ ((u.2.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 3)) ∨
    (u.2.1 = 1 ∧ v.2.1 = 2) ∨ (u.2.1 = 3 ∧ v.2.1 = 4)))

/-- The `k`-block `S(2, 2)`-chain tree `G_k` on `5 k` vertices (maximum degree `<= 4`). -/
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

private lemma isAcyclic_of_depth_parent {V : Type*} {G : SimpleGraph V} (depth : V → ℕ)
    (parent : V → V)
    (hstep : ∀ u v, G.Adj u v →
      (depth u = depth v + 1 ∧ v = parent u) ∨ (depth v = depth u + 1 ∧ u = parent v)) :
    G.IsAcyclic := by
  classical
  intro v₀ c hcyc
  have hne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := c.support.toFinset.exists_max_image depth hne
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let c' : G.Walk u u := c.rotate u hu
  have hcyc' : c'.IsCycle := hcyc.rotate hu
  have hmax : ∀ z ∈ c'.support.tail, depth z ≤ depth u := fun z hz => by
    obtain ⟨n, hn⟩ := c.support_rotate u hu
    have hzt : z ∈ c.support.tail := hn ▸ List.mem_rotate.mpr hz
    exact hu_max z (List.mem_toFinset.mpr (List.mem_of_mem_tail hzt))
  have hlen : 3 ≤ c'.length := hcyc'.three_le_length
  have hnd0 : c'.support.tail.Nodup := hcyc'.support_nodup
  rcases hc' : c' with _ | @⟨_, w₁, _, h₁, p⟩
  · rw [hc'] at hlen; simp at hlen
  · rcases hp : p with _ | @⟨_, w₂, _, h₂, q⟩
    · rw [hc', hp] at hlen; simp at hlen
    · rw [hc', hp] at hmax hnd0
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hmax hnd0
      have hw₁_le : depth w₁ ≤ depth u := hmax w₁ (List.mem_cons_self ..)
      have hw₁_eq : w₁ = parent u := by
        rcases hstep u w₁ h₁ with ⟨_, hw⟩ | ⟨hd, _⟩
        · exact hw
        · omega
      let r : G.Walk u w₁ := (SimpleGraph.Walk.cons h₂ q).reverse
      rcases hr : r with _ | @⟨_, wlast, _, hadj_last, rrest⟩
      · have := congrArg SimpleGraph.Walk.length hr; simp [r] at this
      · have hwlast_mem : wlast ∈ (SimpleGraph.Walk.cons h₂ q).support := by
          have hm : wlast ∈ r.support := by rw [hr]; simp
          dsimp only [r] at hm
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
        have hwlast_le : depth wlast ≤ depth u := hmax wlast hwlast_mem
        have hwlast_eq : wlast = parent u := by
          rcases hstep u wlast hadj_last with ⟨_, hw⟩ | ⟨hd, _⟩
          · exact hw
          · omega
        have hw_eq : wlast = w₁ := hwlast_eq.trans hw₁_eq.symm
        have hwlast_q : wlast ∈ q.support := by
          have hne_r : rrest.support ≠ [] := SimpleGraph.Walk.support_ne_nil rrest
          have hlen_r : 2 ≤ r.length := by
            dsimp only [r]; rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
            have : 1 ≤ q.length := by
              rw [hc', hp] at hlen
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            omega
          have hsup := congrArg SimpleGraph.Walk.support hr
          dsimp only [r] at hsup
          have hrr : rrest.support = wlast :: rrest.support.tail := by cases rrest <;> rfl
          rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_cons, hrr, List.reverse_cons] at hsup
          cases hqr : q.support.reverse with
          | nil => exact absurd (congrArg List.length hqr) (by simp)
          | cons a as =>
            cases as with
            | nil =>
              have h1 : q.support.reverse.length = 1 := by rw [hqr]; rfl
              rw [List.length_reverse, SimpleGraph.Walk.length_support] at h1
              rw [hc', hp] at hlen
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            | cons b bs =>
              rw [hqr, List.cons_append, List.cons_append] at hsup
              have hbw : b = wlast := (List.cons.inj (List.cons.inj hsup).2).1
              rw [← List.mem_reverse, hqr, ← hbw]
              exact List.mem_cons_of_mem a (List.mem_cons_self ..)
        exact (List.nodup_cons.mp hnd0).1 (hw_eq ▸ hwlast_q)

private def chainDepth {k : ℕ} (v : ChainVert k) : ℕ :=
  v.1.1 + if v.2.1 = 0 then 0 else if v.2.1 = 1 ∨ v.2.1 = 3 then 1 else 2

private def chainParent {k : ℕ} (v : ChainVert k) : ChainVert k :=
  if v.2.1 = 0 then (⟨v.1.1 - 1, by omega⟩, ⟨0, by omega⟩)
  else if v.2.1 = 2 then (v.1, ⟨1, by omega⟩)
  else if v.2.1 = 4 then (v.1, ⟨3, by omega⟩)
  else (v.1, ⟨0, by omega⟩)

private lemma chainTree_depth_parent {k : ℕ} (u v : ChainVert k)
    (h : (chainTree k).Adj u v) :
    (chainDepth u = chainDepth v + 1 ∧ v = chainParent u) ∨
      (chainDepth v = chainDepth u + 1 ∧ u = chainParent v) := by
  have haux : ∀ a b : ChainVert k, chainAdjAux k a b →
      chainDepth b = chainDepth a + 1 ∧ a = chainParent b := by
    rintro ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ ⟨⟨j, hj⟩, ⟨s, hs⟩⟩ hab
    rcases hab with ⟨hr0, hs0, hij⟩ | ⟨hij, hrs⟩
    · simp only [chainDepth, chainParent] at *
      refine ⟨by split_ifs; omega, ?_⟩
      rw [if_pos hs0]; ext <;> simp <;> omega
    · have hij' : i = j := Fin.mk.inj hij
      subst hij'
      simp only [chainDepth, chainParent] at *
      refine ⟨by split_ifs <;> omega, ?_⟩
      split_ifs <;> (ext <;> simp <;> omega)
  rcases h with h | h
  · exact Or.inr (haux u v h)
  · exact Or.inl (haux v u h)

private lemma chainTree_connected {k : ℕ} (hk : 1 ≤ k) : (chainTree k).Connected := by
  have : Nonempty (ChainVert k) := ⟨(⟨0, hk⟩, 0)⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have htoHub : ∀ a : ChainVert k, (chainTree k).Reachable (a.1, 0) a := by
    rintro ⟨i, ⟨r, hr⟩⟩
    match r with
    | 0 => exact .refl _
    | 1 => exact ((show (chainTree k).Adj (i, 0) (i, ⟨1, hr⟩) from
        Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩))).reachable
    | 2 =>
      exact ((show (chainTree k).Adj (i, 0) (i, ⟨1, by omega⟩) from
        Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩))).reachable.trans
        ((show (chainTree k).Adj (i, ⟨1, by omega⟩) (i, ⟨2, hr⟩) from
          Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))).reachable
    | 3 => exact ((show (chainTree k).Adj (i, 0) (i, ⟨3, hr⟩) from
        Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩))).reachable
    | 4 =>
      exact ((show (chainTree k).Adj (i, 0) (i, ⟨3, by omega⟩) from
        Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩))).reachable.trans
        ((show (chainTree k).Adj (i, ⟨3, by omega⟩) (i, ⟨4, hr⟩) from
          Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))).reachable
    | r + 5 => omega
  have hspine : ∀ m (hm : m < k), (chainTree k).Reachable (⟨0, hk⟩, 0) (⟨m, hm⟩, 0) := by
    intro m; induction m with
    | zero => intro _; exact .refl _
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans
        ((show (chainTree k).Adj (⟨m, by omega⟩, 0) (⟨m + 1, hm⟩, 0) from
          Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))).reachable
  exact (htoHub u).symm.trans
    ((hspine u.1.1 u.1.2).symm.trans ((hspine v.1.1 v.1.2).trans (htoHub v)))

/-- For every `k >= 1`, `chainTree k` is a tree of order `5 k` and maximum degree at most `4`. -/
theorem chainTree_isTree_and_maxDeg {k : ℕ} (hk : 1 ≤ k) :
    (chainTree k).IsTree ∧ Fintype.card (ChainVert k) = 5 * k ∧
      ∀ v : ChainVert k, ((chainTree k).neighborSet v).ncard ≤ 4 := by
  classical
  refine ⟨⟨chainTree_connected hk, isAcyclic_of_depth_parent chainDepth chainParent
    chainTree_depth_parent⟩, by simp [Nat.mul_comm], fun v => ?_⟩
  classical
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  let cand : Finset (ChainVert k) :=
    if v.2.1 = 0 then
      {(v.1, ⟨1, by omega⟩), (v.1, ⟨3, by omega⟩),
        (⟨v.1.1 - 1, by omega⟩, ⟨0, by omega⟩),
        (⟨min (v.1.1 + 1) (k - 1), by omega⟩, ⟨0, by omega⟩)}
    else if v.2.1 = 1 then {(v.1, ⟨0, by omega⟩), (v.1, ⟨2, by omega⟩)}
    else if v.2.1 = 2 then {(v.1, ⟨1, by omega⟩)}
    else if v.2.1 = 3 then {(v.1, ⟨0, by omega⟩), (v.1, ⟨4, by omega⟩)}
    else {(v.1, ⟨3, by omega⟩)}
  have hsub : (chainTree k).neighborFinset v ⊆ cand := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rcases v with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
    rcases u with ⟨⟨j, hj⟩, ⟨s, hs⟩⟩
    dsimp only [cand, chainTree, chainAdjAux] at hu ⊢
    have hcases : (r = 0 ∧ s = 0 ∧ (i + 1 = j ∨ j + 1 = i)) ∨
        (i = j ∧ ((r = 0 ∧ (s = 1 ∨ s = 3)) ∨ (s = 0 ∧ (r = 1 ∨ r = 3)) ∨
          (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) ∨ (r = 3 ∧ s = 4) ∨ (r = 4 ∧ s = 3))) := by
      rcases hu with (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2, Or.inl h3⟩
      · exact Or.inr ⟨Fin.mk.inj h1, by omega⟩
      · exact Or.inl ⟨h2, h1, Or.inr h3⟩
      · exact Or.inr ⟨(Fin.mk.inj h1).symm, by omega⟩
    split_ifs with h0 h1 h2 h3
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
      rcases hcases with ⟨_, hs0, hij | hij⟩ | ⟨hij, hrs⟩
      · right; right; right; exact ⟨by omega, hs0⟩
      · right; right; left; exact ⟨by omega, hs0⟩
      · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]; omega
    · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]; omega
    · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]; omega
  refine (Finset.card_le_card hsub).trans ?_
  dsimp only [cand]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

private lemma inGraphBall_one_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    InGraphBall G u 1 v ↔ u = v ∨ G.Adj u v := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h q =>
      cases q with
      | nil => exact Or.inr h
      | cons _ _ => simp at hp
  · rintro (rfl | h)
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h .nil, by simp⟩

private lemma chainTree_leg_ball_le_two {k : ℕ} (v : ChainVert k) :
    (Finset.univ.filter fun u : ChainVert k =>
      @decide (u.2.1 ≠ 0 ∧ (v = u ∨ (chainTree k).Adj v u))
        (Classical.propDecidable _)).card ≤ 2 := by
  let pair : Finset (ChainVert k) :=
    if v.2.1 = 0 then {(v.1, ⟨1, by omega⟩), (v.1, ⟨3, by omega⟩)}
    else if v.2.1 = 1 ∨ v.2.1 = 2 then {(v.1, ⟨1, by omega⟩), (v.1, ⟨2, by omega⟩)}
    else {(v.1, ⟨3, by omega⟩), (v.1, ⟨4, by omega⟩)}
  have hsub : (Finset.univ.filter fun u : ChainVert k =>
      @decide (u.2.1 ≠ 0 ∧ (v = u ∨ (chainTree k).Adj v u))
        (Classical.propDecidable _)) ⊆ pair := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hu
    rcases v with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
    rcases u with ⟨⟨j, hj⟩, ⟨s, hs⟩⟩
    dsimp only [pair]
    rcases hu with ⟨hs0, heq | hadj⟩
    · injection heq with h1 h2
      have hij : i = j := Fin.mk.inj h1
      have hrs : r = s := Fin.mk.inj h2
      subst hij hrs
      have hs0' : r ≠ 0 := hs0
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;>
        simp
    · dsimp only [chainTree, chainAdjAux] at hadj
      rcases hadj with (⟨_, hs0', _⟩ | ⟨h1, h2⟩) | (⟨hs0', _, _⟩ | ⟨h1, h2⟩)
      · exact (hs0 hs0').elim
      · have hij : i = j := Fin.mk.inj h1
        split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Fin.mk.injEq] <;> omega
      · exact (hs0 hs0').elim
      · have hij : j = i := Fin.mk.inj h1
        have hs0' : s ≠ 0 := hs0
        split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Fin.mk.injEq] <;> omega
  refine (Finset.card_le_card hsub).trans ?_
  dsimp only [pair]; split_ifs <;> exact (Finset.card_insert_le _ _).trans (by simp)

/-- General two-phase counting lower bound: if `V` contains a hub set `H` such that every vertex
has at most `2` non-hub vertices in its closed neighborhood (with at most one exceptional vertex
having at most `3`), then under uniform weight `W >= 1` no horizon `B` with `W <= B <= 2 W` and
`|H| + ex + 2 B < |V| + W` suffices to burn `G`. -/
private lemma two_phase_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (isHub : V → Bool) (extra : Option V)
    (hleg : ∀ v : V,
      (Finset.univ.filter fun u : V =>
        @decide (isHub u = false ∧ (v = u ∨ G.Adj v u))
          (Classical.propDecidable _)).card ≤
        2 + if extra = some v then 1 else 0)
    {W B : ℕ} (hW : 1 ≤ W) (hWB : W ≤ B) (hB2 : B ≤ 2 * W)
    (hsmall : (Finset.univ.filter fun u : V => isHub u = true).card +
      (if extra.isSome then 1 else 0) + 2 * B < Fintype.card V + W) :
    B + 1 ≤ burningNumber G (fun _ => W) := by
  by_contra hlt
  have hle : burningNumber G (fun _ => W) ≤ B := by omega
  obtain ⟨x, hcov⟩ := (burningNumber_le_iff_const_cover G hW (by omega)).mp hle
  let I₁ : Finset (Fin B) := Finset.univ.filter fun i : Fin B => i.1 < B - W
  let I₂ : Finset (Fin B) := Finset.univ.filter fun i : Fin B => B - W ≤ i.1
  let S₁ : Finset V := I₁.image x
  let S₂ : Finset V := I₂.image x
  let H : Finset V := Finset.univ.filter fun u : V => isHub u = true
  let N₁ : Finset V := S₁.biUnion fun v =>
    Finset.univ.filter fun u : V =>
      @decide (isHub u = false ∧ (v = u ∨ G.Adj v u)) (Classical.propDecidable _)
  have hsub : (Finset.univ : Finset V) ⊆ H ∪ N₁ ∪ S₂ := by
    intro u _
    by_cases hh : isHub u = true
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [H, hh]))
    · have hhf : isHub u = false := Bool.eq_false_iff.mpr hh
      obtain ⟨i, hi⟩ := hcov u
      by_cases hi1 : i.1 < B - W
      · have hrad : (B - 1 - i.1) / W ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hW]; omega
        obtain ⟨p, hp⟩ := hi
        have h1 : x i = u ∨ G.Adj (x i) u :=
          (inGraphBall_one_iff G (x i) u).mp ⟨p, hp.trans hrad⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr
          ⟨x i, Finset.mem_image_of_mem x (by simp [I₁, hi1]), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact @decide_eq_true _ (Classical.propDecidable _) ⟨hhf, h1⟩⟩
      · have hrad : (B - 1 - i.1) / W = 0 := Nat.div_eq_of_lt (by omega)
        obtain ⟨p, hp⟩ := hi
        rw [hrad, Nat.le_zero, SimpleGraph.Walk.length_eq_zero_iff] at hp
        refine Finset.mem_union_right _ ?_
        obtain rfl := hp.eq; exact Finset.mem_image_of_mem x (by simp [I₂]; omega)
  have hcard_I₁ : I₁.card = B - W := by
    have : I₁ = (Finset.range (B - W)).attach.map
        ⟨fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩,
          fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
      ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and]
      exact ⟨fun h => ⟨⟨i.1, Finset.mem_range.mpr h⟩, rfl⟩,
        fun ⟨a, ha⟩ => ha ▸ Finset.mem_range.mp a.2⟩
    rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_I₂ : I₂.card = W := by
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : I₁ ∪ I₂ = Finset.univ := by
      ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => lt_or_ge _ _⟩
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_I₁] at this
    omega
  have hS₁ : S₁.card ≤ B - W := Finset.card_image_le.trans hcard_I₁.le
  have hS₂ : S₂.card ≤ W := Finset.card_image_le.trans hcard_I₂.le
  have hex_sum : ∑ v ∈ S₁, (if extra = some v then 1 else 0) ≤
      if extra.isSome then 1 else 0 := by
    cases extra with
    | none => simp
    | some v₀ =>
      simp only [Option.isSome_some, ↓reduceIte, Option.some_inj]
      by_cases hm : v₀ ∈ S₁
      · rw [Finset.sum_eq_single v₀ (fun b _ hb => if_neg hb.symm) (fun h => (h hm).elim),
          if_pos rfl]
      · rw [Finset.sum_eq_zero fun b hb => if_neg (fun h : v₀ = b => hm (h ▸ hb))]; omega
  have hN₁ : N₁.card ≤ 2 * S₁.card + if extra.isSome then 1 else 0 := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun v _ => hleg v).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    exact Nat.add_le_add_left hex_sum _
  have htot : Fintype.card V ≤ H.card + N₁.card + S₂.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    exact h1.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hS1c : S₁.card ≤ B - W := hS₁
  have hS2c : S₂.card ≤ W := hS₂
  cases extra with
  | none =>
    have hN₁' : N₁.card ≤ 2 * S₁.card := by simpa using hN₁
    have hsm' : H.card + 2 * B < Fintype.card V + W := by simpa using hsmall
    omega
  | some _ =>
    have hN₁' : N₁.card ≤ 2 * S₁.card + 1 := by simpa using hN₁
    have hsm' : H.card + 1 + 2 * B < Fintype.card V + W := by simpa using hsmall
    omega

private lemma chainTree_lower_bound {k W B : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W) (hWB : W ≤ B)
    (hB2 : B ≤ 2 * W) (hsmall : 2 * B < 4 * k + W) :
    B + 1 ≤ burningNumber (chainTree k) (fun _ => W) := by
  have : Nonempty (ChainVert k) := ⟨(⟨0, hk⟩, 0)⟩
  have hhub : (Finset.univ.filter fun u : ChainVert k => decide (u.2.1 = 0) = true).card = k := by
    have : (Finset.univ.filter fun u : ChainVert k => decide (u.2.1 = 0) = true) =
        Finset.univ.map ⟨fun i : Fin k => (i, (0 : Fin 5)),
          fun a b h => (Prod.mk.inj h).1⟩ := by
      ext ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map]
      exact ⟨fun h => ⟨⟨i, hi⟩, Prod.ext rfl (Fin.ext h.symm)⟩,
        fun ⟨_, hj⟩ => (congrArg (fun p : ChainVert k => p.2.1) hj).symm⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine two_phase_lower_bound (chainTree k) (fun u => decide (u.2.1 = 0)) none
    (fun v => ?_) hW hWB hB2 ?_
  · change _ ≤ 2 + 0
    refine le_of_eq_of_le (congrArg Finset.card ?_) (chainTree_leg_ball_le_two v)
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _), decide_eq_false_iff_not]
  · rw [hhub]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Fintype.card_prod, Fintype.card_fin]; omega

/-- Exact burning number of the infinite family `G_{3 m + 1}` with uniform weight `4 m + 1`
(`m >= 1`): `b_{4 m + 1}(G_{3 m + 1}) = 8 m + 3`, strictly exceeding
`ceil(sqrt((15 m + 5) * (4 m + 1))) <= 8 m + 2`. -/
theorem burningNumber_chainTree_infinite (m : ℕ) (hm : 1 ≤ m) :
    burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) = 8 * m + 3 ∧
      ⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ))⌉₊ ≤ 8 * m + 2 := by
  set k := 3 * m + 1
  set W := 4 * m + 1
  have hk : 1 ≤ k := by omega
  have hW : 1 ≤ W := by omega
  have : Nonempty (ChainVert k) := ⟨(⟨0, hk⟩, 0)⟩
  have hlb : 8 * m + 3 ≤ burningNumber (chainTree k) (fun _ => W) :=
    chainTree_lower_bound hk hW (by omega) (by omega) (by omega)
  have hub : burningNumber (chainTree k) (fun _ => W) ≤ 8 * m + 3 := by
    rw [burningNumber_le_iff_const_cover (chainTree k) hW (by omega)]
    let x : Fin (8 * m + 3) → ChainVert k := fun idx =>
      if h0 : idx.1 = 0 then (⟨0, hk⟩, ⟨0, by omega⟩)
      else if h1 : idx.1 ≤ 3 * m then (⟨idx.1, by omega⟩, ⟨1, by omega⟩)
      else if h2 : idx.1 ≤ 4 * m + 1 then (⟨idx.1 - 3 * m, by omega⟩, ⟨3, by omega⟩)
      else if h3 : idx.1 ≤ 6 * m then (⟨idx.1 - 3 * m, by omega⟩, ⟨3, by omega⟩)
      else if h4 : idx.1 ≤ 8 * m - 1 then (⟨idx.1 - (5 * m - 1), by omega⟩, ⟨4, by omega⟩)
      else (⟨0, hk⟩, ⟨0, by omega⟩)
    refine ⟨x, fun ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨⟨0, by omega⟩, ?_⟩
      have hx0 : x ⟨0, by omega⟩ = (⟨0, hk⟩, 0) := by simp [x]
      have hrad : 2 ≤ (8 * m + 3 - 1 - 0) / W := by
        rw [Nat.le_div_iff_mul_le hW]; omega
      rw [hx0]
      have hadj01 : (chainTree k).Adj (⟨0, hk⟩, 0) (⟨0, hk⟩, ⟨1, by omega⟩) :=
        Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
      have hadj03 : (chainTree k).Adj (⟨0, hk⟩, 0) (⟨0, hk⟩, ⟨3, by omega⟩) :=
        Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons hadj01 .nil, by
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
          exact le_trans (by omega) hrad⟩
      · have h12 : (chainTree k).Adj (⟨0, hk⟩, ⟨1, by omega⟩) (⟨0, hk⟩, ⟨2, hr⟩) :=
          Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        exact ⟨SimpleGraph.Walk.cons hadj01 (.cons h12 .nil), by
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
          omega⟩
      · exact ⟨SimpleGraph.Walk.cons hadj03 .nil, by
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
          exact le_trans (by omega) hrad⟩
      · have h34 : (chainTree k).Adj (⟨0, hk⟩, ⟨3, by omega⟩) (⟨0, hk⟩, ⟨4, hr⟩) :=
          Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
        exact ⟨SimpleGraph.Walk.cons hadj03 (.cons h34 .nil), by
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
          omega⟩
    · have hi1 : 1 ≤ i ∧ i ≤ 3 * m := by omega
      have hrad1 : ∀ t (ht : t < 8 * m + 3), 1 ≤ t → t ≤ 4 * m + 1 →
          1 ≤ (8 * m + 3 - 1 - t) / W := by
        intro t _ _ _; rw [Nat.le_div_iff_mul_le hW]; omega
      by_cases hr12 : r = 0 ∨ r = 1 ∨ r = 2
      · refine ⟨⟨i, by omega⟩, ?_⟩
        have hxi : x ⟨i, by omega⟩ = (⟨i, hi⟩, ⟨1, by omega⟩) := by
          simp only [x, dif_neg (by omega : i ≠ 0), dif_pos hi1.2]
        rw [hxi]
        have hr1 := hrad1 i (by omega) hi1.1 (by omega)
        rcases hr12 with rfl | rfl | rfl
        · have h10 : (chainTree k).Adj (⟨i, hi⟩, ⟨1, by omega⟩) (⟨i, hi⟩, ⟨0, hr⟩) :=
            Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
          exact ⟨SimpleGraph.Walk.cons h10 .nil, by
            rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
            omega⟩
        · exact ⟨.nil, by simp⟩
        · have h12 : (chainTree k).Adj (⟨i, hi⟩, ⟨1, by omega⟩) (⟨i, hi⟩, ⟨2, hr⟩) :=
            Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
          exact ⟨SimpleGraph.Walk.cons h12 .nil, by
            rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
            omega⟩
      · have hr34 : r = 3 ∨ r = 4 := by omega
        by_cases hlow : i ≤ m + 1
        · refine ⟨⟨3 * m + i, by omega⟩, ?_⟩
          have hxi : x ⟨3 * m + i, by omega⟩ = (⟨i, hi⟩, ⟨3, by omega⟩) := by
            simp only [x, dif_neg (by omega : 3 * m + i ≠ 0),
              dif_neg (by omega : ¬ 3 * m + i ≤ 3 * m),
              dif_pos (by omega : 3 * m + i ≤ 4 * m + 1)]
            ext <;> simp
          rw [hxi]
          have hr1 := hrad1 (3 * m + i) (by omega) (by omega) (by omega)
          rcases hr34 with rfl | rfl
          · exact ⟨.nil, by simp⟩
          · have h34 : (chainTree k).Adj (⟨i, hi⟩, ⟨3, by omega⟩) (⟨i, hi⟩, ⟨4, hr⟩) :=
              Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
            exact ⟨SimpleGraph.Walk.cons h34 .nil, by
            rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
            omega⟩
        · rcases hr34 with rfl | rfl
          · refine ⟨⟨3 * m + i, by omega⟩, ?_⟩
            have hxi : x ⟨3 * m + i, by omega⟩ = (⟨i, hi⟩, ⟨3, by omega⟩) := by
              simp only [x, dif_neg (by omega : 3 * m + i ≠ 0),
                dif_neg (by omega : ¬ 3 * m + i ≤ 3 * m),
                dif_neg (by omega : ¬ 3 * m + i ≤ 4 * m + 1),
                dif_pos (by omega : 3 * m + i ≤ 6 * m)]
              ext <;> simp
            rw [hxi]; exact ⟨.nil, by simp⟩
          · refine ⟨⟨5 * m - 1 + i, by omega⟩, ?_⟩
            have hxi : x ⟨5 * m - 1 + i, by omega⟩ = (⟨i, hi⟩, ⟨4, by omega⟩) := by
              simp only [x, dif_neg (by omega : 5 * m - 1 + i ≠ 0),
                dif_neg (by omega : ¬ 5 * m - 1 + i ≤ 3 * m),
                dif_neg (by omega : ¬ 5 * m - 1 + i ≤ 4 * m + 1),
                dif_neg (by omega : ¬ 5 * m - 1 + i ≤ 6 * m),
                dif_pos (by omega : 5 * m - 1 + i ≤ 8 * m - 1)]
              ext <;> simp
            rw [hxi]; exact ⟨.nil, by simp⟩
  refine ⟨le_antisymm hub hlb, ?_⟩
  rw [ceil_sqrt_mul_le_iff]
  dsimp only [k, W]; nlinarith

/-- Smallest counterexample from the `S(2, 2)`-chain family (`m = 1`): the `20`-vertex tree `G_4`
of maximum degree `4` with uniform delay `w = 5` satisfies `b_w(G_4) = 11 > 10 = ceil(sqrt(100))`.
-/
theorem burningNumber_chainTree_four :
    burningNumber (chainTree 4) (fun _ => 5) = 11 ∧
      ⌈Real.sqrt ((Fintype.card (ChainVert 4) : ℝ) *
        (maxWeight (fun _ : ChainVert 4 => 5) : ℝ))⌉₊ = 10 := by
  have h1 := (burningNumber_chainTree_infinite 1 le_rfl).1
  refine ⟨h1, ?_⟩
  have : Nonempty (ChainVert 4) := ⟨(0, 0)⟩
  rw [maxWeight_const]
  have hcard : Fintype.card (ChainVert 4) = 20 := by simp
  rw [hcard]
  exact le_antisymm ((ceil_sqrt_mul_le_iff 20 5 10).mpr (by norm_num))
    (Nat.succ_le_of_lt ((lt_ceil_sqrt_mul_iff 20 5 9).mpr (by norm_num)))

/-- Disproof of Conjecture 3.3 of Abdoli Masinan, Ataiy, Mehrabiun, and Rahmani
(`arXiv:2612.02839v1`):
it is false that every finite nonempty connected simple graph `G` of order `n` with positive integer
vertex weights `w` satisfies `b_w(G) <= ceil(sqrt(n * w_max))`. -/
theorem not_arxiv_2612_02839 :
    ¬ (∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (w : Fin n → ℕ),
        G.Connected → (∀ v, 0 < w v) →
        burningNumber G w ≤ ⌈Real.sqrt ((n : ℝ) * (maxWeight w : ℝ))⌉₊) := by
  intro hconj
  have : Nonempty (ChainVert 4) := ⟨(0, 0)⟩
  have hcard : Fintype.card (ChainVert 4) = 20 := by simp
  let e : Fin 20 ≃ ChainVert 4 := (Fintype.equivFinOfCardEq hcard).symm
  let G : SimpleGraph (Fin 20) := (chainTree 4).comap e
  have hconn : G.Connected := by
    have hc := chainTree_connected (k := 4) (by omega)
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨p⟩ := hc (e a) (e b)
    have hlift : ∀ {x y} (q : (chainTree 4).Walk x y), G.Reachable (e.symm x) (e.symm y) := by
      intro x y q; induction q with
      | nil => exact .refl _
      | cons h _ ih =>
        exact (SimpleGraph.Adj.reachable (by simpa [G] using h)).trans ih
    simpa using hlift p
  have hbn : burningNumber G (fun _ => 5) = 11 :=
    (burningNumber_comap_equiv (chainTree 4) e (w := fun _ => 5) (fun _ => by omega)).trans
      burningNumber_chainTree_four.1
  have hle := hconj 20 G (fun _ => 5) hconn (fun _ => by omega)
  have hmw : maxWeight (fun _ : Fin 20 => 5) = 5 := maxWeight_const 5
  rw [hmw] at hle
  rw [hbn] at hle
  have hceil : ⌈Real.sqrt ((20 : ℕ) * (5 : ℕ))⌉₊ ≤ 10 :=
    (ceil_sqrt_mul_le_iff 20 5 10).mpr (by norm_num)
  omega

/-- Arbitrarily large (linearly growing) additive violation of Conjecture 3.3 on trees of maximum
degree at most `4`. -/
theorem unbounded_additive_gap :
    (∀ m : ℕ, 1 ≤ m →
      (8 - 2 * Real.sqrt 15) * (m : ℝ) - 1 ≤
        (burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) : ℝ) -
          (⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ))⌉₊ : ℝ)) ∧
    (∀ D : ℕ, ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ),
      G.IsTree ∧ (∀ v, (G.neighborSet v).ncard ≤ 4) ∧ (∀ v, 0 < w v) ∧
      ⌈Real.sqrt ((n : ℝ) * (maxWeight w : ℝ))⌉₊ + D ≤ burningNumber G w) := by
  have hgap : (0 : ℝ) < 8 - 2 * Real.sqrt 15 := by
    have : Real.sqrt 15 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hlin : ∀ m : ℕ, 1 ≤ m →
      (8 - 2 * Real.sqrt 15) * (m : ℝ) - 1 ≤
        (burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) : ℝ) -
          (⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ))⌉₊ : ℝ) := by
    intro m hm
    rw [(burningNumber_chainTree_infinite m hm).1]
    set M : ℝ := ((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ)
    have hM_le : M ≤ (2 * Real.sqrt 15 * (m : ℝ) + 3) ^ 2 := by
      have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h15 : (3.8 : ℝ) < Real.sqrt 15 := by
        rw [lt_iff_not_ge]; intro h
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg 15]) h
        nlinarith [hsq]
      have hMeq : M = (15 * (m : ℝ) + 5) * (4 * (m : ℝ) + 1) := by
        dsimp [M]; push_cast; ring
      rw [hMeq]
      have hexp : (2 * Real.sqrt 15 * (m : ℝ) + 3) ^ 2 =
          60 * (m : ℝ) ^ 2 + 12 * Real.sqrt 15 * (m : ℝ) + 9 := by nlinarith [hsq]
      nlinarith
    have hsqrt : Real.sqrt M ≤ 2 * Real.sqrt 15 * (m : ℝ) + 3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hM_le⟩
    have hceil : (⌈Real.sqrt M⌉₊ : ℝ) < Real.sqrt M + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg M)
    have hbn : ((8 * m + 3 : ℕ) : ℝ) = 8 * (m : ℝ) + 3 := by push_cast; ring
    linarith
  refine ⟨hlin, fun D => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (((D : ℝ) + 2) / (8 - 2 * Real.sqrt 15))
  let m := max m₀ 1
  have hm : 1 ≤ m := le_max_right _ _
  have hm_gt : ((D : ℝ) + 2) / (8 - 2 * Real.sqrt 15) < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 1)
  have hmul : (D : ℝ) + 2 < (8 - 2 * Real.sqrt 15) * (m : ℝ) := by
    have := (div_lt_iff₀ hgap).mp hm_gt; linarith
  let k := 3 * m + 1
  let n := 5 * k
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (ChainVert k) := ⟨(⟨0, by omega⟩, 0)⟩
  obtain ⟨htree, hcard, hdeg⟩ := chainTree_isTree_and_maxDeg (k := k) (by omega)
  let e : Fin n ≃ ChainVert k := (Fintype.equivFinOfCardEq hcard).symm
  let G : SimpleGraph (Fin n) := (chainTree k).comap e
  let iso : G ≃g chainTree k := ⟨e, Iff.rfl⟩
  refine ⟨n, inferInstance, G, fun _ => 4 * m + 1, ?_, ?_, fun _ => by positivity, ?_⟩
  · exact ⟨iso.symm.connected_iff.mp htree.1,
      fun _ c hc => htree.2 (c.map iso.toHom) (hc.map iso.injective)⟩
  · intro v
    have heq : G.neighborSet v = e.symm '' (chainTree k).neighborSet (e v) := by
      ext z; simp only [SimpleGraph.mem_neighborSet, G, SimpleGraph.comap_adj, Set.mem_image]
      exact ⟨fun h => ⟨e z, h, by simp⟩, fun ⟨w, hw, hz⟩ => by subst hz; simpa using hw⟩
    rw [heq, Set.ncard_image_of_injective _ e.symm.injective]; exact hdeg (e v)
  · have hbc := burningNumber_comap_equiv (chainTree k) e
      (w := fun _ => 4 * m + 1) (fun _ => by omega)
    change burningNumber G (fun _ => 4 * m + 1) = _ at hbc
    have hmw : maxWeight (fun _ : Fin n => 4 * m + 1) = 4 * m + 1 :=
      maxWeight_const (4 * m + 1)
    rw [hbc, hmw]
    have hdiff := hlin m hm
    have hreal : (⌈Real.sqrt ((n : ℝ) * ((4 * m + 1 : ℕ) : ℝ))⌉₊ : ℝ) + (D : ℝ) ≤
        (burningNumber (chainTree k) (fun _ => 4 * m + 1) : ℝ) := by linarith
    exact_mod_cast hreal

/-- Strict multiplicative failure of Conjecture 3.3 when `w_max = Theta(n)`: along
`(G_{3 m + 1}, 4 m + 1)`, the normalized burning ratio converges to `4 / sqrt 15 > 1`, showing that
the hypothesis `w_max = o(n)` in Theorem 3.6 of Abdoli Masinan, Ataiy, Mehrabiun, and Rahmani
cannot be omitted. -/
theorem tendsto_burningNumber_ratio :
    1 < 4 / Real.sqrt 15 ∧
      Filter.Tendsto
        (fun m : ℕ =>
          (burningNumber (chainTree (3 * m + 1)) (fun _ => 4 * m + 1) : ℝ) /
            Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (4 / Real.sqrt 15)) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hgt : 1 < 4 / Real.sqrt 15 := by
    rw [one_lt_div hsqrt_pos]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨hgt, ?_⟩
  have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  let num : ℕ → ℝ := fun m => 8 + 3 * ((1 : ℝ) / (m : ℝ))
  let den : ℕ → ℝ := fun m =>
    Real.sqrt ((15 + 5 * ((1 : ℝ) / (m : ℝ))) * (4 + (1 : ℝ) / (m : ℝ)))
  have hnum : Filter.Tendsto num Filter.atTop (nhds 8) := by
    simpa [num] using tendsto_const_nhds.add (hinv.const_mul 3)
  have hden : Filter.Tendsto den Filter.atTop (nhds (Real.sqrt 60)) := by
    have h1 : Filter.Tendsto (fun m : ℕ => 15 + 5 * ((1 : ℝ) / (m : ℝ))) Filter.atTop (nhds 15) :=
      by simpa using tendsto_const_nhds.add (hinv.const_mul 5)
    have h2 : Filter.Tendsto (fun m : ℕ => 4 + (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 4) := by
      simpa using tendsto_const_nhds.add hinv
    have h3 : Filter.Tendsto
        (fun m : ℕ => (15 + 5 * ((1 : ℝ) / (m : ℝ))) * (4 + (1 : ℝ) / (m : ℝ)))
        Filter.atTop (nhds 60) := by
      have : (60 : ℝ) = 15 * 4 := by norm_num
      rw [this]; exact h1.mul h2
    exact (Real.continuous_sqrt.tendsto 60).comp h3
  have hquot : Filter.Tendsto (fun m => num m / den m) Filter.atTop
      (nhds (8 / Real.sqrt 60)) :=
    hnum.div hden (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hlim_eq : (8 : ℝ) / Real.sqrt 60 = 4 / Real.sqrt 15 := by
    have h60 : Real.sqrt 60 = 2 * Real.sqrt 15 := by
      rw [show (60 : ℝ) = 2 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h60]; ring
  rw [← hlim_eq]
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [(burningNumber_chainTree_infinite m hm).1]
  have hnum_eq : ((8 * m + 3 : ℕ) : ℝ) = (m : ℝ) * num m := by
    dsimp [num]; push_cast; field_simp
  have hden_eq : Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ)) =
      (m : ℝ) * den m := by
    have hrad : ((5 * (3 * m + 1) : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ) =
        (m : ℝ) ^ 2 * ((15 + 5 * ((1 : ℝ) / (m : ℝ))) * (4 + (1 : ℝ) / (m : ℝ))) := by
      push_cast; field_simp; ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm_pos.le]
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hm_pos.ne']

/-- Consequence for `q`-burning: for every `m >= 1` and `q = 4 m + 1`, the tree `G_{3 m + 1}` of
order `n_m = 15 m + 5` satisfies `b_q(G_{3 m + 1}) = 3 > 2 = ceil(sqrt(n_m / q))`. -/
theorem qBurningNumber_chainTree_gt_ceil_sqrt (m : ℕ) (hm : 1 ≤ m) :
    qBurningNumber (chainTree (3 * m + 1)) (4 * m + 1) = 3 ∧
      ⌈Real.sqrt (((5 * (3 * m + 1) : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ))⌉₊ = 2 := by
  have : Nonempty (ChainVert (3 * m + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
  have hq : 0 < 4 * m + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [qBurningNumber_eq_ceil_div (chainTree (3 * m + 1)) hq,
      (burningNumber_chainTree_infinite m hm).1]
    have : 8 * m + 3 + (4 * m + 1) - 1 = 3 * (4 * m + 1) := by omega
    rw [this, Nat.mul_comm, Nat.mul_div_right _ hq]
  · refine le_antisymm ((ceil_sqrt_div_le_iff _ _ 2 hq).mpr (by omega)) ?_
    by_contra hlt
    have h1 := (ceil_sqrt_div_le_iff (5 * (3 * m + 1)) (4 * m + 1) 1 hq).mp (by omega)
    omega

private def prunedPred (k del : ℕ) (v : ChainVert k) : Prop :=
  ¬ (v.1.1 + 1 = k ∧ 5 - del ≤ v.2.1)

private lemma prunedChain_counterexample {k del W B : ℕ} (hk : 4 ≤ k) (hdel : del ≤ 2)
    (hW : 5 ≤ W) (hWB : W ≤ B) (hB2 : B ≤ 2 * W) (hsq : (5 * k - del) * W ≤ B ^ 2)
    (hsmall : k + 2 * B < 5 * k - del + W) :
    ∃ (n : ℕ) (_ : NeZero n) (T : SimpleGraph (Fin n)),
      20 ≤ n ∧ T.IsTree ∧ (∀ v, (T.neighborSet v).ncard ≤ 4) ∧
      ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ < burningNumber T (fun _ => W) := by
  classical
  let U := {v : ChainVert k // prunedPred k del v}
  let v₀ : U := ⟨(⟨0, by omega⟩, 0), by simp [prunedPred]; omega⟩
  have : Nonempty U := ⟨v₀⟩
  let H : SimpleGraph U := (chainTree k).comap Subtype.val
  have hcard : Fintype.card U = 5 * k - del := by
    rw [Fintype.card_subtype]
    have hbad : (Finset.univ.filter fun v : ChainVert k => ¬ prunedPred k del v).card = del := by
      have : (Finset.univ.filter fun v : ChainVert k => ¬ prunedPred k del v) =
          (Finset.range del).attach.map
            ⟨fun a : {x // x ∈ Finset.range del} => ((⟨k - 1, by omega⟩,
                ⟨5 - del + a.1, by have := Finset.mem_range.mp a.2; omega⟩) : ChainVert k),
              fun a b h => Subtype.ext (by
                have h2 : 5 - del + a.1 = 5 - del + b.1 :=
                  congrArg (fun p : ChainVert k => p.2.1) h
                omega)⟩ := by
        ext ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
        simp only [prunedPred, Classical.not_not, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨hik, hrd⟩
          refine ⟨⟨r - (5 - del), Finset.mem_range.mpr (by omega)⟩, ?_⟩
          change ((⟨k - 1, _⟩, ⟨5 - del + (r - (5 - del)), _⟩) : ChainVert k) = _
          exact Prod.ext (Fin.ext (show k - 1 = i by omega))
            (Fin.ext (show 5 - del + (r - (5 - del)) = r by omega))
        · rintro ⟨⟨a, ha⟩, heq⟩
          have h1 : k - 1 = i := congrArg (fun p : ChainVert k => p.1.1) heq
          have h2 : 5 - del + a = r := congrArg (fun p : ChainVert k => p.2.1) heq
          have := Finset.mem_range.mp ha; omega
      rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ChainVert k))) (p := prunedPred k del)
    rw [hbad, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm] at htot
    exact Nat.eq_sub_of_add_eq htot
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto0 : ∀ u : U, H.Reachable v₀ u := by
      rintro ⟨⟨i, ⟨r, hr⟩⟩, hu⟩
      have hhub_p : prunedPred k del (i, 0) := by simp [prunedPred]; omega
      have htoH : H.Reachable ⟨(i, 0), hhub_p⟩ ⟨(i, ⟨r, hr⟩), hu⟩ := by
        match r with
        | 0 => exact .refl _
        | 1 => exact ((show H.Adj ⟨(i, 0), _⟩ ⟨(i, ⟨1, hr⟩), hu⟩ from
            Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩))).reachable
        | 2 =>
          have h1p : prunedPred k del (i, ⟨1, by omega⟩) := by
            simp only [prunedPred] at hu ⊢; omega
          exact ((show H.Adj ⟨(i, 0), _⟩ ⟨(i, ⟨1, by omega⟩), h1p⟩ from
            Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩))).reachable.trans
            ((show H.Adj ⟨(i, ⟨1, by omega⟩), h1p⟩ ⟨(i, ⟨2, hr⟩), hu⟩ from
              Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))).reachable
        | 3 => exact ((show H.Adj ⟨(i, 0), _⟩ ⟨(i, ⟨3, hr⟩), hu⟩ from
            Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩))).reachable
        | 4 =>
          have h3p : prunedPred k del (i, ⟨3, by omega⟩) := by
            simp only [prunedPred] at hu ⊢; omega
          exact ((show H.Adj ⟨(i, 0), _⟩ ⟨(i, ⟨3, by omega⟩), h3p⟩ from
            Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩))).reachable.trans
            ((show H.Adj ⟨(i, ⟨3, by omega⟩), h3p⟩ ⟨(i, ⟨4, hr⟩), hu⟩ from
              Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))).reachable
        | r + 5 => omega
      have hsp : ∀ m (hm : m < k),
          H.Reachable v₀ ⟨(⟨m, hm⟩, 0), by simp [prunedPred]; omega⟩ := by
        intro m; induction m with
        | zero => intro _; exact .refl _
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans
            (SimpleGraph.Adj.reachable (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)))
      exact (hsp i.1 i.2).trans htoH
    exact (hto0 a).symm.trans (hto0 b)
  have hacyc : H.IsAcyclic := fun u c hc =>
    (chainTree_isTree_and_maxDeg (k := k) (by omega)).1.2
      (c.map (SimpleGraph.Hom.comap Subtype.val (chainTree k)))
      (hc.map Subtype.val_injective)
  have hdeg : ∀ u : U, (H.neighborSet u).ncard ≤ 4 := by
    intro u
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    have hinj : (H.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (chainTree k).neighborFinset u.1 := by
      intro z hz
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := hz; exact hy
    exact (Finset.card_map _).symm.le.trans ((Finset.card_le_card hinj).trans
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]
          have := (chainTree_isTree_and_maxDeg (k := k) (by omega)).2.2 u.1
          rwa [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at this))
  have hhub : (Finset.univ.filter fun u : U => decide (u.1.2.1 = 0) = true).card = k := by
    have : (Finset.univ.filter fun u : U => decide (u.1.2.1 = 0) = true) =
        Finset.univ.map ⟨fun i : Fin k => ⟨(i, 0), by simp [prunedPred]; omega⟩,
          fun a b h => (Prod.mk.inj (Subtype.mk.inj h)).1⟩ := by
      ext ⟨⟨⟨i, hi⟩, ⟨r, hr⟩⟩, hp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map]
      exact ⟨fun h => ⟨⟨i, hi⟩, Subtype.ext (Prod.ext rfl (Fin.ext h.symm))⟩,
        fun ⟨_, hj⟩ => (congrArg (fun u : U => u.1.2.1) hj).symm⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hlb : B + 1 ≤ burningNumber H (fun _ => W) := by
    refine two_phase_lower_bound H (fun u => decide (u.1.2.1 = 0)) none (fun v => ?_)
      (by omega) hWB hB2 ?_
    · change _ ≤ 2 + 0
      have hmap_sub : (Finset.univ.filter fun u : U =>
            @decide (decide (u.1.2.1 = 0) = false ∧ (v = u ∨ H.Adj v u))
              (Classical.propDecidable _)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Finset.univ.filter fun z : ChainVert k =>
            @decide (z.2.1 ≠ 0 ∧ (v.1 = z ∨ (chainTree k).Adj v.1 z))
              (Classical.propDecidable _) := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hu ⊢
        rw [decide_eq_false_iff_not] at hu
        exact ⟨hu.1, hu.2.imp (congrArg Subtype.val) id⟩
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      exact (Finset.card_le_card hmap_sub).trans (chainTree_leg_ball_le_two v.1)
    · simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, hhub, hcard]; omega
  let n := 5 * k - del
  have hn20 : 20 ≤ n := by
    rcases eq_or_lt_of_le hk with rfl | hk5
    · have : del = 0 := by
        by_contra hd0
        have h1 : 2 * B ≤ 14 + W := by have : 4 + 2 * B < 20 - del + W := hsmall; omega
        have hW14 : W ≤ 14 := by omega
        have h2 : 18 * W ≤ B ^ 2 := le_trans (Nat.mul_le_mul_right W (by omega)) hsq
        rcases eq_or_lt_of_le hW with rfl | hW6
        · have hB9 : B ≤ 9 := by omega
          nlinarith
        · have h4 : 4 * B ^ 2 ≤ (14 + W) ^ 2 := by nlinarith
          have h5 : 0 ≤ (W - 6) * (14 - W) := Nat.zero_le _
          zify [hW6, hW14] at h5; zify at h2 h4; nlinarith
      dsimp only [n]; omega
    · dsimp only [n]; omega
  have : NeZero n := ⟨by omega⟩
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq hcard).symm
  let T : SimpleGraph (Fin n) := H.comap e
  let iso : T ≃g H := ⟨e, Iff.rfl⟩
  refine ⟨n, inferInstance, T, hn20,
    ⟨iso.symm.connected_iff.mp hconn, fun v c hc => hacyc (c.map iso.toHom) (hc.map iso.injective)⟩,
    fun v => by
      have heq : T.neighborSet v = e.symm '' H.neighborSet (e v) := by
        ext z; simp only [SimpleGraph.mem_neighborSet, T, SimpleGraph.comap_adj, Set.mem_image]
        exact ⟨fun h => ⟨e z, h, by simp⟩, fun ⟨w, hw, hz⟩ => by subst hz; simpa using hw⟩
      rw [heq, Set.ncard_image_of_injective _ e.symm.injective]; exact hdeg (e v), ?_⟩
  change ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ < burningNumber (H.comap e) ((fun _ => W) ∘ e)
  rw [burningNumber_comap_equiv H e (w := fun _ => W) (fun _ => by omega)]
  have hceil : ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ ≤ B :=
    (ceil_sqrt_mul_le_iff n W B).mpr hsq
  omega

private def endAugAdjAux (u v : ChainVert 6 ⊕ Fin 2) : Prop :=
  match u, v with
  | .inl a, .inl b => chainAdjAux 6 a b
  | .inl a, .inr b => a = (0, 0) ∧ b.1 = 0
  | .inr a, .inr b => a.1 = 0 ∧ b.1 = 1
  | .inr _, .inl _ => False

private lemma weight_eight_counterexample :
    ∃ (n : ℕ) (_ : NeZero n) (T : SimpleGraph (Fin n)),
      20 ≤ n ∧ T.IsTree ∧ (∀ v, (T.neighborSet v).ncard ≤ 4) ∧
      ⌈Real.sqrt ((n : ℝ) * (8 : ℝ))⌉₊ < burningNumber T (fun _ => 8) := by
  classical
  let U := ChainVert 6 ⊕ Fin 2
  have : Nonempty U := ⟨.inl (0, 0)⟩
  let H : SimpleGraph U := {
    Adj := fun u v => endAugAdjAux u v ∨ endAugAdjAux v u
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => by
      cases u with
      | inl a =>
        rcases h with h | h <;>
          exact (chainTree 6).loopless.irrefl a (Or.inl h)
      | inr b => rcases h with h | h <;> simp [endAugAdjAux] at h <;> omega⟩
  }
  have hcard : Fintype.card U = 32 := by simp [U]
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hinl : ∀ z : ChainVert 6, H.Reachable (.inl (0, 0)) (.inl z) := by
      intro z
      obtain ⟨p⟩ := chainTree_connected (k := 6) (by omega) (0, 0) z
      have hlift : ∀ {x y} (q : (chainTree 6).Walk x y), H.Reachable (.inl x) (.inl y) := by
        intro x y q; induction q with
        | nil => exact .refl _
        | @cons x y _ h _ ih =>
          have h' : H.Adj (.inl x) (.inl y) := h.elim Or.inl Or.inr
          exact h'.reachable.trans ih
      exact hlift p
    have hto0 : ∀ z : U, H.Reachable (.inl (0, 0)) z := by
      rintro (z | ⟨r, hr⟩)
      · exact hinl z
      · have h0 : H.Reachable (.inl (0, 0)) (.inr ⟨0, by omega⟩) :=
          ((show H.Adj (.inl (0, 0)) (.inr ⟨0, by omega⟩) from Or.inl ⟨rfl, rfl⟩)).reachable
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · exact h0
        · exact h0.trans ((show H.Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, hr⟩) from
            Or.inl ⟨rfl, rfl⟩)).reachable
    exact (hto0 a).symm.trans (hto0 b)
  let dep : U → ℕ := fun u => match u with | .inl a => chainDepth a | .inr b => b.1 + 1
  let par : U → U := fun u => match u with
    | .inl a => .inl (chainParent a)
    | .inr b => if b.1 = 0 then .inl (0, 0) else .inr ⟨0, by omega⟩
  have hacyc : H.IsAcyclic := by
    refine isAcyclic_of_depth_parent dep par fun u v h => ?_
    cases u <;> cases v
    · rename_i a b
      have hc : (chainTree 6).Adj a b := h.elim Or.inl Or.inr
      rcases chainTree_depth_parent a b hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, congrArg Sum.inl h2⟩
      · exact Or.inr ⟨h1, congrArg Sum.inl h2⟩
    · rcases h with ⟨rfl, hb⟩ | hf
      · refine Or.inr ⟨by dsimp [dep, chainDepth]; rw [hb],
          by dsimp [par]; rw [if_pos hb]⟩
      · exact hf.elim
    · rcases h with hf | ⟨rfl, ha⟩
      · exact hf.elim
      · refine Or.inl ⟨by dsimp [dep, chainDepth]; rw [ha],
          by dsimp [par]; rw [if_pos ha]⟩
    · rename_i a b
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · refine Or.inr ⟨by dsimp [dep]; omega, ?_⟩
        dsimp only [par]; rw [if_neg (by omega)]
        exact congrArg Sum.inr (Fin.ext ha)
      · refine Or.inl ⟨by dsimp [dep]; omega, ?_⟩
        dsimp only [par]; rw [if_neg (by omega)]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  have hdeg : ∀ u : U, (H.neighborSet u).ncard ≤ 4 := by
    intro u
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    rcases u with a | b
    · by_cases ha0 : a = (0, 0)
      · subst ha0
        let c0 : Finset U := {.inl (0, 1), .inl (0, 3), .inl (1, 0), .inr 0}
        have hs : H.neighborFinset (.inl (0, 0)) ⊆ c0 := by
          rintro (⟨⟨j, hj⟩, ⟨s, hs⟩⟩ | ⟨s, hs⟩) hm
          · rw [SimpleGraph.mem_neighborFinset] at hm
            have hc : (chainTree 6).Adj (0, 0) (⟨j, hj⟩, ⟨s, hs⟩) := hm.elim Or.inl Or.inr
            dsimp only [chainTree, chainAdjAux] at hc
            simp only [c0, Finset.mem_insert, Finset.mem_singleton]
            rcases hc with (⟨_, h2, h3⟩ | ⟨h1, h2⟩) | (⟨_, _, h3⟩ | ⟨_, h2⟩)
            · right; right; left; congr 1; ext <;> dsimp at * <;> omega
            · have hj0 : 0 = j := congrArg Fin.val h1
              rcases h2 with ⟨_, rfl | rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
              · left; exact congrArg Sum.inl (Prod.ext (Fin.ext hj0.symm) rfl)
              · right; left; exact congrArg Sum.inl (Prod.ext (Fin.ext hj0.symm) rfl)
              · cases h0
              · cases h0
            · dsimp at h3; omega
            · dsimp at h2; omega
          · rw [SimpleGraph.mem_neighborFinset] at hm
            rcases hm with ⟨_, h2⟩ | hf
            · simp only [c0, Finset.mem_insert, Finset.mem_singleton]
              right; right; right; congr 1; exact Fin.ext h2
            · exact hf.elim
        exact (Finset.card_le_card hs).trans
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp))))))
      · have hs : H.neighborFinset (.inl a) ⊆
            ((chainTree 6).neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
          rintro (z | z) hm
          · rw [SimpleGraph.mem_neighborFinset] at hm
            have hc : (chainTree 6).Adj a z := hm.elim Or.inl Or.inr
            exact Finset.mem_map.mpr ⟨z, by rwa [SimpleGraph.mem_neighborFinset], rfl⟩
          · rw [SimpleGraph.mem_neighborFinset] at hm
            rcases hm with ⟨h1, _⟩ | hf
            · exact (ha0 h1).elim
            · exact hf.elim
        refine (Finset.card_le_card hs).trans ?_
        rw [Finset.card_map]
        have h4 := (chainTree_isTree_and_maxDeg (k := 6) (by omega)).2.2 a
        rwa [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at h4
    · let cb : Finset U := {.inl (0, 0), .inr 0, .inr 1}
      have hs : H.neighborFinset (.inr b) ⊆ cb := by
        rintro (z | ⟨s, hs⟩) hm
        · rw [SimpleGraph.mem_neighborFinset] at hm
          rcases hm with hf | ⟨rfl, _⟩
          · exact hf.elim
          · simp [cb]
        · simp only [cb, Finset.mem_insert, Finset.mem_singleton]
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · right; left; rfl
          · right; right; rfl
      have hc3 : cb.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      exact (Finset.card_le_card hs).trans (by omega)
  let isHub : U → Bool := fun u => match u with | .inl a => decide (a.2.1 = 0) | .inr _ => false
  have hhub : (Finset.univ.filter fun u : U => isHub u = true).card = 6 := by
    have : (Finset.univ.filter fun u : U => isHub u = true) =
        Finset.univ.map ⟨fun i : Fin 6 => Sum.inl (i, 0),
          fun a b h => (Prod.mk.inj (Sum.inl.inj h)).1⟩ := by
      ext (⟨⟨i, hi⟩, ⟨r, hr⟩⟩ | b)
      · simp only [isHub, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_map]
        exact ⟨fun h => ⟨⟨i, hi⟩, congrArg Sum.inl (Prod.ext rfl (Fin.ext h.symm))⟩,
          fun ⟨_, hj⟩ => (congrArg (fun p : ChainVert 6 => p.2.1) (Sum.inl.inj hj)).symm⟩
      · simp [isHub]
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hlb : 17 ≤ burningNumber H (fun _ => 8) := by
    refine two_phase_lower_bound H isHub (some (.inl (0, 0))) (fun v => ?_)
      (by omega) (by omega) (by omega) ?_
    · rcases v with a | b
      · by_cases ha0 : a = (0, 0)
        · subst ha0
          rw [if_pos rfl]
          let s0 : Finset U := {.inl (0, 1), .inl (0, 3), .inr 0}
          have hs : (Finset.univ.filter fun u : U =>
              @decide (isHub u = false ∧ (Sum.inl (0, 0) = u ∨ H.Adj (.inl (0, 0)) u))
                (Classical.propDecidable _)) ⊆ s0 := by
            rintro (⟨⟨j, hj⟩, ⟨s, hs⟩⟩ | ⟨s, hs⟩) hm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hm
              simp only [isHub, decide_eq_false_iff_not] at hm
              rcases hm with ⟨hs0, heq | hadj⟩
              · have : s = 0 := (congrArg (fun p : ChainVert 6 => p.2.1) (Sum.inl.inj heq)).symm
                exact (hs0 this).elim
              · have hc : (chainTree 6).Adj (0, 0) (⟨j, hj⟩, ⟨s, hs⟩) := hadj.elim Or.inl Or.inr
                dsimp only [chainTree, chainAdjAux] at hc
                simp only [s0, Finset.mem_insert, Finset.mem_singleton]
                rcases hc with (⟨_, h2, _⟩ | ⟨h1, h2⟩) | (⟨h1, _, _⟩ | ⟨_, h2⟩)
                · exact (hs0 h2).elim
                · have hj0 : 0 = j := congrArg Fin.val h1
                  rcases h2 with ⟨_, rfl | rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
                  · left; exact congrArg Sum.inl (Prod.ext (Fin.ext hj0.symm) rfl)
                  · right; left; exact congrArg Sum.inl (Prod.ext (Fin.ext hj0.symm) rfl)
                  · cases h0
                  · cases h0
                · exact (hs0 h1).elim
                · rcases h2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact (hs0 h1).elim
                  · cases h2
                  · cases h2
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hm
              rcases hm.2 with heq | (⟨_, h2⟩ | hf)
              · cases heq
              · simp only [s0, Finset.mem_insert, Finset.mem_singleton]
                right; right; congr 1; exact Fin.ext h2
              · exact hf.elim
          exact (Finset.card_le_card hs).trans
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp))))
        · rw [if_neg (fun h => ha0 (Sum.inl.inj (Option.some.inj h)).symm)]
          have hs : (Finset.univ.filter fun u : U =>
              @decide (isHub u = false ∧ (Sum.inl a = u ∨ H.Adj (.inl a) u))
                (Classical.propDecidable _)) ⊆
              (Finset.univ.filter fun z : ChainVert 6 =>
                @decide (z.2.1 ≠ 0 ∧ (a = z ∨ (chainTree 6).Adj a z))
                  (Classical.propDecidable _)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            rintro (z | z) hm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hm
              simp only [isHub, decide_eq_false_iff_not] at hm
              refine Finset.mem_map.mpr ⟨z, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine @decide_eq_true _ (Classical.propDecidable _) ⟨hm.1, ?_⟩
              rcases hm.2 with heq | (h | h)
              · exact Or.inl (Sum.inl.inj heq)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hm
              rcases hm.2 with heq | (⟨h1, _⟩ | hf)
              · cases heq
              · exact (ha0 h1).elim
              · exact hf.elim
          exact (Finset.card_le_card hs).trans (by
            rw [Finset.card_map]; exact chainTree_leg_ball_le_two a)
      · rw [if_neg (by simp)]
        let sb : Finset U := {.inr 0, .inr 1}
        have hs : (Finset.univ.filter fun u : U =>
            @decide (isHub u = false ∧ (Sum.inr b = u ∨ H.Adj (.inr b) u))
              (Classical.propDecidable _)) ⊆ sb := by
          rintro (z | ⟨s, hs⟩) hm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hm
            rcases hm.2 with heq | (hf | ⟨rfl, _⟩)
            · cases heq
            · exact hf.elim
            · simp [isHub] at hm
          · simp only [sb, Finset.mem_insert, Finset.mem_singleton]
            rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
            · left; rfl
            · right; rfl
        exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by simp))
    · rw [hhub, hcard]; simp
  let e : Fin 32 ≃ U := (Fintype.equivFinOfCardEq hcard).symm
  let T : SimpleGraph (Fin 32) := H.comap e
  let iso : T ≃g H := ⟨e, Iff.rfl⟩
  refine ⟨32, inferInstance, T, by omega,
    ⟨iso.symm.connected_iff.mp hconn, fun v c hc => hacyc (c.map iso.toHom) (hc.map iso.injective)⟩,
    fun v => by
      have heq : T.neighborSet v = e.symm '' H.neighborSet (e v) := by
        ext z; simp only [SimpleGraph.mem_neighborSet, T, SimpleGraph.comap_adj, Set.mem_image]
        exact ⟨fun h => ⟨e z, h, by simp⟩, fun ⟨w, hw, hz⟩ => by subst hz; simpa using hw⟩
      rw [heq, Set.ncard_image_of_injective _ e.symm.injective]; exact hdeg (e v), ?_⟩
  change ⌈Real.sqrt ((32 : ℝ) * (8 : ℝ))⌉₊ < burningNumber (H.comap e) ((fun _ => 8) ∘ e)
  rw [burningNumber_comap_equiv H e (w := fun _ => 8) (fun _ => by omega)]
  have hceil : ⌈Real.sqrt ((32 : ℝ) * (8 : ℝ))⌉₊ ≤ 16 :=
    (ceil_sqrt_mul_le_iff 32 8 16).mpr (by norm_num)
  omega

/-- All-weights maximum-degree-`4` refutation of Conjecture 3.3: for every integer `W >= 5`, there
exists a finite tree `T` of order `n >= 20` and maximum degree at most `4` such that under uniform
vertex weight `w = W`, `b_w(T) > ceil(sqrt(n * W))`. -/
theorem exists_maxDeg4_tree_counterexample_of_five_le (W : ℕ) (hW : 5 ≤ W) :
    ∃ (n : ℕ) (_ : NeZero n) (T : SimpleGraph (Fin n)),
      20 ≤ n ∧ T.IsTree ∧ (∀ v, (T.neighborSet v).ncard ≤ 4) ∧
      ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊ < burningNumber T (fun _ => W) := by
  by_cases h6 : W = 6
  · subst h6
    exact prunedChain_counterexample (k := 5) (del := 1) (B := 12)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
  by_cases h7 : W = 7
  · subst h7
    exact prunedChain_counterexample (k := 6) (del := 2) (B := 14)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
  by_cases h8 : W = 8
  · subst h8; exact weight_eight_counterexample
  by_cases h12 : W = 12
  · subst h12
    exact prunedChain_counterexample (k := 9) (del := 1) (B := 23)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
  by_cases h11 : W = 11
  · subst h11
    exact prunedChain_counterexample (k := 8) (del := 0) (B := 21)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
  by_cases h16 : W = 16
  · subst h16
    exact prunedChain_counterexample (k := 12) (del := 0) (B := 31)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
  · let k := 4 * W / 5
    have hdm : 5 * k + (4 * W) % 5 = 4 * W := Nat.div_add_mod (4 * W) 5
    have hmd : (4 * W) % 5 < 5 := Nat.mod_lt (4 * W) (by omega)
    have hk4 : 4 ≤ k := by omega
    have h1 : 5 * k ≤ 4 * W := by omega
    have h2 : 3 * W < 4 * k := by
      rcases (by omega : W = 5 ∨ W = 9 ∨ W = 10 ∨ W = 13 ∨ W = 14 ∨ W = 15 ∨ 17 ≤ W) with
        rfl | rfl | rfl | rfl | rfl | rfl | h17 <;> omega
    exact prunedChain_counterexample (k := k) (del := 0) (B := 2 * W)
      hk4 (by omega) (by omega) (by omega) le_rfl
      (by simp only [Nat.sub_zero]; nlinarith) (by omega)

/-! ### Section 3. Universal two-phase upper bound, sharp `4 / sqrt 15`, and phase transition -/

private structure StarAtom {V : Type*} [DecidableEq V] (T : SimpleGraph V) where
  verts : Finset V
  center : V
  a : ℕ
  b : ℕ
  leaf : Fin a → V
  mid : Fin b → V
  tip : Fin b → V
  hsize : 3 ≤ 1 + a + 2 * b
  hcard : verts.card = 1 + a + 2 * b
  hcenter : center ∈ verts
  hleaf_mem : ∀ i, leaf i ∈ verts
  hmid_mem : ∀ j, mid j ∈ verts
  htip_mem : ∀ j, tip j ∈ verts
  hleaf_adj : ∀ i, T.Adj center (leaf i)
  hmid_adj : ∀ j, T.Adj center (mid j)
  htip_adj : ∀ j, T.Adj (mid j) (tip j)
  hleaf_inj : Function.Injective leaf
  hmid_inj : Function.Injective mid
  htip_inj : Function.Injective tip
  hleaf_ne : ∀ i, leaf i ≠ center
  hmid_ne : ∀ j, mid j ≠ center
  htip_ne : ∀ j, tip j ≠ center
  hleaf_mid : ∀ i j, leaf i ≠ mid j
  hleaf_tip : ∀ i j, leaf i ≠ tip j
  hmid_tip : ∀ j₁ j₂, mid j₁ ≠ tip j₂

private def mkStarAtom {V : Type*} [DecidableEq V] (T : SimpleGraph V) (center : V)
    {a b : ℕ} (leaf : Fin a → V) (mid tip : Fin b → V) (hsize : 3 ≤ 1 + a + 2 * b)
    (hleaf_adj : ∀ i, T.Adj center (leaf i)) (hmid_adj : ∀ j, T.Adj center (mid j))
    (htip_adj : ∀ j, T.Adj (mid j) (tip j)) (hleaf_inj : Function.Injective leaf)
    (hmid_inj : Function.Injective mid) (htip_inj : Function.Injective tip)
    (hleaf_ne : ∀ i, leaf i ≠ center) (hmid_ne : ∀ j, mid j ≠ center)
    (htip_ne : ∀ j, tip j ≠ center) (hleaf_mid : ∀ i j, leaf i ≠ mid j)
    (hleaf_tip : ∀ i j, leaf i ≠ tip j) (hmid_tip : ∀ j₁ j₂, mid j₁ ≠ tip j₂) :
    StarAtom T := by
  let L : Finset V := Finset.univ.map ⟨leaf, hleaf_inj⟩
  let M : Finset V := Finset.univ.map ⟨mid, hmid_inj⟩
  let P : Finset V := Finset.univ.map ⟨tip, htip_inj⟩
  let S : Finset V := insert center (L ∪ M ∪ P)
  have hc_not : center ∉ L ∪ M ∪ P := by
    simp only [L, M, P, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, not_or, not_exists]
    exact ⟨⟨hleaf_ne, hmid_ne⟩, htip_ne⟩
  have hdLM : Disjoint L M := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz1
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hz2
    exact hleaf_mid i j hj.symm
  have hdLMP : Disjoint (L ∪ M) P := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hz2
    rcases Finset.mem_union.mp hz1 with hz | hz
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz; exact hleaf_tip i j₂ hi
    · obtain ⟨j₁, _, hj⟩ := Finset.mem_map.mp hz; exact hmid_tip j₁ j₂ hj
  have hcard : S.card = 1 + a + 2 * b := by
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_union_of_disjoint hdLMP,
      Finset.card_union_of_disjoint hdLM]
    simp only [L, M, P, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  exact {
    verts := S, center := center, a := a, b := b, leaf := leaf, mid := mid, tip := tip,
    hsize := hsize, hcard := hcard,
    hcenter := Finset.mem_insert_self _ _,
    hleaf_mem := fun i => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))),
    hmid_mem := fun j => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩))),
    htip_mem := fun j => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)),
    hleaf_adj := hleaf_adj, hmid_adj := hmid_adj, htip_adj := htip_adj,
    hleaf_inj := hleaf_inj, hmid_inj := hmid_inj, htip_inj := htip_inj,
    hleaf_ne := hleaf_ne, hmid_ne := hmid_ne, htip_ne := htip_ne,
    hleaf_mid := hleaf_mid, hleaf_tip := hleaf_tip, hmid_tip := hmid_tip
  }

private lemma atom_cover_options {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj]
    (A : StarAtom T) :
    let c₁ := if A.a = 0 ∧ A.b = 1 then 3 else 1 + A.a + A.b
    (∀ k : ℕ, ∃ S ⊆ A.verts, S.card ≤ 1 + k ∧
      (A.verts.filter fun v => ∃ u ∈ S, u = v ∨ T.Adj u v).card ≥
        min A.verts.card (c₁ + k)) ∧
    (A.a = 0 → 2 ≤ A.b →
      ∃ S ⊆ A.verts, S.card ≤ A.b ∧
        ∀ v ∈ A.verts, ∃ u ∈ S, u = v ∨ T.Adj u v) := by
  intro c₁
  refine ⟨fun k => ?_, fun ha0 hb2 => ?_⟩
  · by_cases h01 : A.a = 0 ∧ A.b = 1
    · have h0 : Fin A.b := ⟨0, by omega⟩
      refine ⟨{A.mid h0}, Finset.singleton_subset_iff.mpr (A.hmid_mem h0),
        by rw [Finset.card_singleton]; omega, ?_⟩
      have hcov : (A.verts.filter fun v => ∃ u ∈ ({A.mid h0} : Finset V), u = v ∨ T.Adj u v) =
          A.verts := by
        refine Finset.filter_eq_self.mpr fun v hv => ?_
        have h3 : ({A.center, A.mid h0, A.tip h0} : Finset V) = A.verts := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact A.hcenter
            · exact A.hmid_mem h0
            · exact A.htip_mem h0
          · rw [A.hcard, h01.1, h01.2]
            rw [Finset.card_insert_of_notMem (by
                simp [(A.hmid_ne h0).symm, (A.htip_ne h0).symm]),
              Finset.card_insert_of_notMem (by simp [A.hmid_tip h0 h0]),
              Finset.card_singleton]
        rw [← h3] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · exact Or.inr (A.hmid_adj h0).symm
        · exact Or.inl rfl
        · exact Or.inr (A.htip_adj h0)
      rw [hcov]; exact min_le_left _ _
    · have hc₁ : c₁ = 1 + A.a + A.b := if_neg h01
      let m := min k A.b
      let Ts : Finset V := (Finset.range m).attach.map
        ⟨fun x => A.tip ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
          fun x y h => Subtype.ext (Fin.mk.inj (A.htip_inj h))⟩
      let S : Finset V := insert A.center Ts
      have hSsub : S ⊆ A.verts := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact A.hcenter
        · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz; exact A.htip_mem _
      have hScard : S.card ≤ 1 + k := by
        refine (Finset.card_insert_le _ _).trans ?_
        rw [Finset.card_map, Finset.card_attach, Finset.card_range]; omega
      let L : Finset V := Finset.univ.map ⟨A.leaf, A.hleaf_inj⟩
      let M : Finset V := Finset.univ.map ⟨A.mid, A.hmid_inj⟩
      let Cov : Finset V := insert A.center (L ∪ M ∪ Ts)
      have hCov_sub : Cov ⊆ A.verts.filter fun v => ∃ u ∈ S, u = v ∨ T.Adj u v := by
        intro z hz
        rw [Finset.mem_filter]
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨A.hcenter, A.center, Finset.mem_insert_self _ _, Or.inl rfl⟩
        · rcases Finset.mem_union.mp hz with hz | hz
          · rcases Finset.mem_union.mp hz with hz | hz
            · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
              exact ⟨A.hleaf_mem i, A.center, Finset.mem_insert_self _ _,
                Or.inr (A.hleaf_adj i)⟩
            · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
              exact ⟨A.hmid_mem j, A.center, Finset.mem_insert_self _ _,
                Or.inr (A.hmid_adj j)⟩
          · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
            exact ⟨A.htip_mem _, _, Finset.mem_insert_of_mem hz, Or.inl rfl⟩
      have hc_not : A.center ∉ L ∪ M ∪ Ts := by
        simp only [L, M, Ts, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
          Finset.mem_attach, Function.Embedding.coeFn_mk, true_and, not_or, not_exists]
        exact ⟨⟨A.hleaf_ne, A.hmid_ne⟩, fun x => A.htip_ne _⟩
      have hdLM : Disjoint L M := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h2
        exact A.hleaf_mid i j hj.symm
      have hdLMT : Disjoint (L ∪ M) Ts := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h2
        rcases Finset.mem_union.mp h1 with h | h
        · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h; exact A.hleaf_tip i _ hi
        · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact A.hmid_tip j _ hj
      have hCov_card : Cov.card = 1 + A.a + A.b + m := by
        rw [Finset.card_insert_of_notMem hc_not, Finset.card_union_of_disjoint hdLMT,
          Finset.card_union_of_disjoint hdLM]
        simp only [L, M, Ts, Finset.card_map, Finset.card_univ, Fintype.card_fin,
          Finset.card_attach, Finset.card_range]; omega
      refine ⟨S, hSsub, hScard, ?_⟩
      have hle := Finset.card_le_card hCov_sub
      rw [hCov_card] at hle; rw [A.hcard, hc₁]; omega
  · let S : Finset V := Finset.univ.map ⟨A.mid, A.hmid_inj⟩
    have hSsub : S ⊆ A.verts := fun z hz => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz; exact A.hmid_mem j
    refine ⟨S, hSsub, by simp [S], fun v hv => ?_⟩
    let P : Finset V := Finset.univ.map ⟨A.tip, A.htip_inj⟩
    have hall : insert A.center (S ∪ P) = A.verts := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact A.hcenter
        · rcases Finset.mem_union.mp hz with hz | hz
          · exact hSsub hz
          · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz; exact A.htip_mem j
      · have hcn : A.center ∉ S ∪ P := by
          simp only [S, P, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
            Function.Embedding.coeFn_mk, true_and, not_or, not_exists]
          exact ⟨A.hmid_ne, A.htip_ne⟩
        have hd : Disjoint S P := Finset.disjoint_left.mpr fun z h1 h2 => by
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨j₂, _, hj⟩ := Finset.mem_map.mp h2
          exact A.hmid_tip j₁ j₂ hj.symm
        rw [A.hcard, ha0, Finset.card_insert_of_notMem hcn, Finset.card_union_of_disjoint hd]
        simp only [S, P, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
    rw [← hall] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · let j0 : Fin A.b := ⟨0, by omega⟩
      exact ⟨A.mid j0, Finset.mem_map.mpr ⟨j0, Finset.mem_univ j0, rfl⟩,
        Or.inr (A.hmid_adj j0).symm⟩
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact ⟨v, hv, Or.inl rfl⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
        exact ⟨A.mid j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩,
          Or.inr (A.htip_adj j)⟩

private noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : T.Walk r v :=
  Classical.choose (hT.existsUnique_path r v)

private lemma treePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : (treePath hT r v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path r v)).1

private lemma treePath_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} (p : T.Walk r v) (hp : p.IsPath) : p = treePath hT r v :=
  (Classical.choose_spec (hT.existsUnique_path r v)).2 p hp

private lemma treePath_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {u v : V} (hadj : T.Adj u v) :
    treePath hT r v = (treePath hT r u).append (.cons hadj .nil) ∨
      treePath hT r u = (treePath hT r v).append (.cons hadj.symm .nil) := by
  classical
  by_cases hmem : v ∈ (treePath hT r u).support
  · right
    let p₁ := (treePath hT r u).takeUntil v hmem
    let p₂ := (treePath hT r u).dropUntil v hmem
    have hp₁ : p₁.IsPath := (treePath_isPath hT r u).takeUntil hmem
    have hp₂ : p₂.IsPath := (treePath_isPath hT r u).dropUntil hmem
    have hp₁_eq : p₁ = treePath hT r v := treePath_eq hT p₁ hp₁
    have hp₂_eq : p₂ = .cons hadj.symm .nil :=
      hT.existsUnique_path v u |>.unique hp₂
        (SimpleGraph.Walk.IsPath.cons (by simp) (by simp [hadj.ne.symm]))
    have hspec := ((treePath hT r u).take_spec hmem).symm
    change treePath hT r u = p₁.append p₂ at hspec
    rw [hspec, hp₁_eq, hp₂_eq]
  · left
    have happ : ((treePath hT r u).append (.cons hadj .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_append, List.nodup_singleton, true_and, List.mem_singleton]
      exact ⟨(treePath_isPath hT r u).support_nodup,
        fun a ha b hb heq => hmem (by subst heq hb; exact ha)⟩
    exact (treePath_eq hT _ happ).symm

private noncomputable def treeDesc {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) : Finset V :=
  Finset.univ.filter fun v =>
    @decide (u ∈ (treePath hT r v).support) (Classical.propDecidable _)

private noncomputable def treeChildren {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) : Finset V :=
  Finset.univ.filter fun w =>
    @decide (T.Adj u w ∧ (treePath hT r w).length = (treePath hT r u).length + 1)
      (Classical.propDecidable _)

private lemma mem_treeDesc_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) :
    v ∈ treeDesc hT r u ↔ u ∈ (treePath hT r v).support := by
  simp only [treeDesc, Finset.mem_filter, Finset.mem_univ, true_and]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma mem_treeChildren_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u w : V) :
    w ∈ treeChildren hT r u ↔
      ∃ h : T.Adj u w, treePath hT r w = (treePath hT r u).append (.cons h .nil) := by
  simp only [treeChildren, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  refine ⟨fun ⟨h, hlen⟩ => ⟨h, ?_⟩, fun ⟨h, heq⟩ => ⟨h, by simp [heq]⟩⟩
  rcases treePath_adj hT r h with heq | heq
  · exact heq
  · exfalso; have := congrArg SimpleGraph.Walk.length heq; simp at this; omega

private lemma treeDesc_self {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) : u ∈ treeDesc hT r u :=
  (mem_treeDesc_iff hT r u u).mpr (treePath hT r u).end_mem_support

private lemma treeDesc_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : treeDesc hT r r = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun v =>
    (mem_treeDesc_iff hT r r v).mpr (treePath hT r v).start_mem_support

private lemma treeDesc_children_partition {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    (treeDesc hT r u).erase u = (treeChildren hT r u).biUnion (treeDesc hT r) ∧
      (↑(treeChildren hT r u) : Set V).PairwiseDisjoint (treeDesc hT r) := by
  have hpref : ∀ {a b : V} (h : a ∈ (treePath hT r b).support),
      (treePath hT r b).takeUntil a h = treePath hT r a := fun h =>
    treePath_eq hT _ ((treePath_isPath hT r _).takeUntil h)
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Finset.mem_erase, Finset.mem_biUnion, mem_treeDesc_iff]
    constructor
    · rintro ⟨hvu, hu⟩
      let q := (treePath hT r v).dropUntil u hu
      cases hq : q with
      | nil => exact (hvu rfl).elim
      | @cons _ w _ hadj rest =>
        have hspec := ((treePath hT r v).take_spec hu).symm
        change treePath hT r v = ((treePath hT r v).takeUntil u hu).append q at hspec
        rw [hpref hu, hq] at hspec
        have hpw : treePath hT r w = (treePath hT r u).append (.cons hadj .nil) := by
          rcases treePath_adj hT r hadj with heq | heq
          · exact heq
          · exfalso
            have hnd := (treePath_isPath hT r v).support_nodup
            rw [hspec, heq, ← SimpleGraph.Walk.append_assoc,
              SimpleGraph.Walk.support_append, List.nodup_append] at hnd
            have hmw : w ∈ ((SimpleGraph.Walk.cons hadj.symm .nil).append
                (.cons hadj rest)).support.tail := by
              rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.tail_cons]
              exact List.mem_cons_of_mem u rest.start_mem_support
            exact hnd.2.2 w (treePath hT r w).end_mem_support w hmw rfl
        have hwc : w ∈ treeChildren hT r u := by
          simp only [treeChildren, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr
            ⟨hadj, by simp [hpw]⟩
        have hwv : w ∈ (treePath hT r v).support := by
          rw [hspec, SimpleGraph.Walk.support_append]; simp
        exact ⟨w, hwc, hwv⟩
    · rintro ⟨w, hw, hwv⟩
      obtain ⟨hadj, hpw⟩ := (mem_treeChildren_iff hT r u w).mp hw
      have hspec := ((treePath hT r v).take_spec hwv).symm
      rw [hpref hwv, hpw] at hspec
      have huv : u ∈ (treePath hT r v).support := by
        rw [hspec, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ (List.mem_append_left _ (treePath hT r u).end_mem_support)
      have hne : v ≠ u := by
        intro h; subst h
        have hlen := congrArg SimpleGraph.Walk.length hspec
        simp at hlen; omega
      exact ⟨hne, huv⟩
  · intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    rw [mem_treeDesc_iff] at hv₁ hv₂
    obtain ⟨hadj₁, hpw₁⟩ := (mem_treeChildren_iff hT r u w₁).mp hw₁
    obtain ⟨hadj₂, hpw₂⟩ := (mem_treeChildren_iff hT r u w₂).mp hw₂
    have hlen₁ : (treePath hT r w₁).length = (treePath hT r u).length + 1 := by simp [hpw₁]
    have hlen₂ : (treePath hT r w₂).length = (treePath hT r u).length + 1 := by simp [hpw₂]
    have hs₁ := ((treePath hT r v).take_spec hv₁).symm
    have hs₂ := ((treePath hT r v).take_spec hv₂).symm
    rw [hpref hv₁] at hs₁; rw [hpref hv₂] at hs₂
    have hget : ∀ (w : V) (p : T.Walk r w) (q : T.Walk w v),
        treePath hT r v = p.append q →
        (treePath hT r v).getVert p.length = w := by
      intro w p q heq; rw [heq, SimpleGraph.Walk.getVert_append]
      simp
    have hg₁ := hget w₁ (treePath hT r w₁) _ hs₁
    have hg₂ := hget w₂ (treePath hT r w₂) _ hs₂
    rw [hlen₁] at hg₁; rw [hlen₂] at hg₂
    exact hne (hg₁.symm.trans hg₂)

private lemma treeDesc_card_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r w : V) (hc : (treeDesc hT r w).card = 2) :
    ∃ y : V, y ≠ w ∧ T.Adj w y ∧ treeDesc hT r w = {w, y} := by
  have herase : ((treeDesc hT r w).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem (treeDesc_self hT r w), hc]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp herase
  have hne : y ≠ w := (Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)).1
  obtain ⟨hpart, _⟩ := treeDesc_children_partition hT r w
  have hym : y ∈ (treeChildren hT r w).biUnion (treeDesc hT r) := by
    rw [← hpart, hy]; exact Finset.mem_singleton_self y
  obtain ⟨z, hzc, hyz⟩ := Finset.mem_biUnion.mp hym
  have hzm : z ∈ ({y} : Finset V) := by
    rw [← hy, hpart]; exact Finset.mem_biUnion.mpr ⟨z, hzc, treeDesc_self hT r z⟩
  have hzy : z = y := Finset.mem_singleton.mp hzm
  subst hzy
  obtain ⟨hadj, _⟩ := (mem_treeChildren_iff hT r w z).mp hzc
  refine ⟨z, hne, hadj, ?_⟩
  rw [← Finset.insert_erase (treeDesc_self hT r w), hy]

private lemma tree_parent_of_ne_root {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r u : V} (hne : u ≠ r) :
    ∃ p : V, p ∉ treeDesc hT r u ∧ T.Adj u p ∧
      (∀ (z : V) (hz : z ∉ treeDesc hT r u), T.Reachable r z →
        ∃ _ : (T.comap (Subtype.val : {v // v ∉ treeDesc hT r u} → V)).Walk
          ⟨r, by
            rw [mem_treeDesc_iff, show treePath hT r r = .nil from
              (treePath_eq hT .nil .nil).symm]
            simp [hne]⟩
          ⟨z, hz⟩, True) := by
  let rev := (treePath hT r u).reverse
  cases hrev : rev with
  | nil => exact (hne rfl).elim
  | @cons _ p _ hadj rest =>
    have hpu : treePath hT r u = rest.reverse.append (.cons hadj.symm .nil) := by
      have h1 := congrArg SimpleGraph.Walk.reverse hrev
      simpa [rev, SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] using h1
    have hprest : rest.reverse = treePath hT r p := by
      rcases treePath_adj hT r hadj.symm with heq | heq
      · have hlen1 := congrArg SimpleGraph.Walk.length hpu
        have hlen2 := congrArg SimpleGraph.Walk.length heq
        have hp_path : rest.reverse.IsPath := by
          have := (treePath_isPath hT r u).reverse
          rw [show (treePath hT r u).reverse = rev from rfl, hrev] at this
          exact (this.of_cons).reverse
        exact treePath_eq hT _ hp_path
      · exfalso
        have hp_path : rest.reverse.IsPath := by
          have := (treePath_isPath hT r u).reverse
          rw [show (treePath hT r u).reverse = rev from rfl, hrev] at this
          exact (this.of_cons).reverse
        have h1 := treePath_eq hT _ hp_path
        have hlen := congrArg SimpleGraph.Walk.length heq
        rw [← h1] at hlen
        have hlen2 := congrArg SimpleGraph.Walk.length hpu
        simp at hlen hlen2; omega
    have hp_not : p ∉ treeDesc hT r u := by
      rw [mem_treeDesc_iff, ← hprest]; intro hm
      have hnd := (treePath_isPath hT r u).support_nodup
      rw [hpu, SimpleGraph.Walk.support_append] at hnd
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_append, List.mem_singleton] at hnd
      exact hnd.2.2 u hm u rfl rfl
    refine ⟨p, hp_not, hadj, fun z hz _ => ?_⟩
    classical
    have hsub_not : ∀ y ∈ (treePath hT r z).support, y ∉ treeDesc hT r u := by
      intro y hy hyu
      rw [mem_treeDesc_iff] at hyu hz
      have hspec := ((treePath hT r z).take_spec hy).symm
      have htk : (treePath hT r z).takeUntil y hy = treePath hT r y :=
        treePath_eq hT _ ((treePath_isPath hT r z).takeUntil hy)
      rw [htk] at hspec
      refine hz ?_
      rw [hspec, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ hyu
    have hlift : ∀ {a b : V} (q : T.Walk a b) (hq : ∀ y ∈ q.support, y ∉ treeDesc hT r u),
        ∃ q' : (T.comap (Subtype.val : {v // v ∉ treeDesc hT r u} → V)).Walk
          ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩, True := by
      intro a b q; induction q with
      | nil => intro _; exact ⟨.nil, trivial⟩
      | cons h q ih =>
        intro hq
        obtain ⟨q', _⟩ := ih (fun y hy => hq y (List.mem_cons_of_mem _ hy))
        exact ⟨SimpleGraph.Walk.cons (SimpleGraph.comap_adj.mpr h) q', trivial⟩
    exact hlift (treePath hT r z) hsub_not

private def starAtomAddLeaf {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (A : StarAtom T) (z : V) (hz_not : z ∉ A.verts) (hadj : T.Adj A.center z) :
    {B : StarAtom T // B.verts = A.verts ∪ {z}} := by
  let leaf' : Fin (A.a + 1) → V := Fin.snoc A.leaf z
  let hB : StarAtom T := mkStarAtom T A.center leaf' A.mid A.tip
    (by have := A.hsize; omega)
    (Fin.lastCases (by simpa [leaf'] using hadj) fun i => by
      simpa [leaf'] using A.hleaf_adj i) A.hmid_adj A.htip_adj
    (fun i j h => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · rename_i j; simp only [leaf', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hz_not (h ▸ A.hleaf_mem j)).elim
      · rename_i i; simp only [leaf', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hz_not (h.symm ▸ A.hleaf_mem i)).elim
      · rename_i i j; simp only [leaf', Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (A.hleaf_inj h))
    A.hmid_inj A.htip_inj
    (Fin.lastCases
      (by simp only [leaf', Fin.snoc_last]; exact fun h => hz_not (h.symm ▸ A.hcenter))
      fun i => by simpa [leaf'] using A.hleaf_ne i)
    A.hmid_ne A.htip_ne
    (fun i j => by
      induction i using Fin.lastCases
      · simp only [leaf', Fin.snoc_last]; exact fun h => hz_not (h ▸ A.hmid_mem j)
      · rename_i i; simpa [leaf'] using A.hleaf_mid i j)
    (fun i j => by
      induction i using Fin.lastCases
      · simp only [leaf', Fin.snoc_last]; exact fun h => hz_not (h ▸ A.htip_mem j)
      · rename_i i; simpa [leaf'] using A.hleaf_tip i j)
    A.hmid_tip
  refine ⟨hB, ?_⟩
  have hsub : hB.verts ⊆ A.verts ∪ {z} := by
    intro v hv
    change v ∈ insert A.center (Finset.univ.map ⟨leaf', _⟩ ∪
      Finset.univ.map ⟨A.mid, _⟩ ∪ Finset.univ.map ⟨A.tip, _⟩) at hv
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hv
    rcases hv with rfl | (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ A.hcenter
    · induction i using Fin.lastCases
      · change leaf' (Fin.last A.a) ∈ _; simp [leaf']
      · rename_i i; change leaf' i.castSucc ∈ _
        simp only [leaf', Fin.snoc_castSucc]
        exact Finset.mem_union_left _ (A.hleaf_mem i)
    · exact Finset.mem_union_left _ (A.hmid_mem j)
    · exact Finset.mem_union_left _ (A.htip_mem j)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hBc : hB.verts.card = 1 + (A.a + 1) + 2 * A.b := hB.hcard
  rw [hBc, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hz_not),
    A.hcard, Finset.card_singleton]
  omega

private def starAtomAddPair {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (A : StarAtom T) (p q : V) (hp_not : p ∉ A.verts) (hq_not : q ∉ A.verts) (hpq : p ≠ q)
    (hup : T.Adj A.center p) (hpq_adj : T.Adj p q) :
    {B : StarAtom T // B.verts = A.verts ∪ {p, q}} := by
  let mid' : Fin (A.b + 1) → V := Fin.snoc A.mid p
  let tip' : Fin (A.b + 1) → V := Fin.snoc A.tip q
  let hB : StarAtom T := mkStarAtom T A.center A.leaf mid' tip'
    (by have := A.hsize; omega)
    A.hleaf_adj
    (Fin.lastCases (by simpa [mid'] using hup) fun j => by simpa [mid'] using A.hmid_adj j)
    (Fin.lastCases (by simpa [mid', tip'] using hpq_adj) fun j => by
      simpa [mid', tip'] using A.htip_adj j)
    A.hleaf_inj
    (fun i j h => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · rename_i j; simp only [mid', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hp_not (h ▸ A.hmid_mem j)).elim
      · rename_i i; simp only [mid', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hp_not (h.symm ▸ A.hmid_mem i)).elim
      · rename_i i j; simp only [mid', Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (A.hmid_inj h))
    (fun i j h => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · rename_i j; simp only [tip', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hq_not (h ▸ A.htip_mem j)).elim
      · rename_i i; simp only [tip', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hq_not (h.symm ▸ A.htip_mem i)).elim
      · rename_i i j; simp only [tip', Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (A.htip_inj h))
    A.hleaf_ne
    (Fin.lastCases
      (by simp only [mid', Fin.snoc_last]; exact fun h => hp_not (h.symm ▸ A.hcenter))
      fun j => by simpa [mid'] using A.hmid_ne j)
    (Fin.lastCases
      (by simp only [tip', Fin.snoc_last]; exact fun h => hq_not (h.symm ▸ A.hcenter))
      fun j => by simpa [tip'] using A.htip_ne j)
    (fun i j => by
      induction j using Fin.lastCases
      · simp only [mid', Fin.snoc_last]; exact fun h => hp_not (h.symm ▸ A.hleaf_mem i)
      · rename_i j; simpa [mid'] using A.hleaf_mid i j)
    (fun i j => by
      induction j using Fin.lastCases
      · simp only [tip', Fin.snoc_last]; exact fun h => hq_not (h.symm ▸ A.hleaf_mem i)
      · rename_i j; simpa [tip'] using A.hleaf_tip i j)
    (fun j₁ j₂ => by
      induction j₁ using Fin.lastCases <;> induction j₂ using Fin.lastCases
      · simpa [mid', tip'] using hpq
      · rename_i j₂; simp only [mid', tip', Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hp_not (h ▸ A.htip_mem j₂)
      · rename_i j₁; simp only [mid', tip', Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hq_not (h.symm ▸ A.hmid_mem j₁)
      · rename_i j₁ j₂; simpa [mid', tip'] using A.hmid_tip j₁ j₂)
  refine ⟨hB, ?_⟩
  have hsub : hB.verts ⊆ A.verts ∪ {p, q} := by
    intro v hv
    change v ∈ insert A.center (Finset.univ.map ⟨A.leaf, _⟩ ∪
      Finset.univ.map ⟨mid', _⟩ ∪ Finset.univ.map ⟨tip', _⟩) at hv
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hv
    rcases hv with rfl | (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ A.hcenter
    · exact Finset.mem_union_left _ (A.hleaf_mem i)
    · induction j using Fin.lastCases
      · change mid' (Fin.last A.b) ∈ _; simp [mid']
      · rename_i j; change mid' j.castSucc ∈ _
        simp only [mid', Fin.snoc_castSucc]
        exact Finset.mem_union_left _ (A.hmid_mem j)
    · induction j using Fin.lastCases
      · change tip' (Fin.last A.b) ∈ _; simp [tip']
      · rename_i j; change tip' j.castSucc ∈ _
        simp only [tip', Fin.snoc_castSucc]
        exact Finset.mem_union_left _ (A.htip_mem j)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hd : Disjoint A.verts ({p, q} : Finset V) := by
    rw [Finset.disjoint_left]
    intro v hv hpqv
    rcases Finset.mem_insert.mp hpqv with rfl | hq'
    · exact hp_not hv
    · exact hq_not (Finset.mem_singleton.mp hq' ▸ hv)
  have hBc : hB.verts.card = 1 + A.a + 2 * (A.b + 1) := hB.hcard
  rw [hBc, Finset.card_union_of_disjoint hd, A.hcard, Finset.card_pair hpq]
  omega

private lemma build_pure_atom {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) (hu3 : 3 ≤ (treeDesc hT r u).card)
    (hch : ∀ w ∈ treeChildren hT r u, (treeDesc hT r w).card ≤ 2) :
    ∃ A : StarAtom T, A.center = u ∧ A.verts = treeDesc hT r u := by
  obtain ⟨hpart, hdisj⟩ := treeDesc_children_partition hT r u
  let C₁ := (treeChildren hT r u).filter fun w => (treeDesc hT r w).card = 1
  let C₂ := (treeChildren hT r u).filter fun w => (treeDesc hT r w).card = 2
  have hch_pos : ∀ w ∈ treeChildren hT r u, 1 ≤ (treeDesc hT r w).card := fun w _ =>
    Finset.card_pos.mpr ⟨w, treeDesc_self hT r w⟩
  have hC_disj : Disjoint C₁ C₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hC_union : C₁ ∪ C₂ = treeChildren hT r u := by
    ext w; simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim (·.1) (·.1), fun hw => ?_⟩
    have h1 := hch_pos w hw; have h2 := hch w hw
    rcases (by omega : (treeDesc hT r w).card = 1 ∨ (treeDesc hT r w).card = 2) with h | h
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have htip_ex : ∀ w : C₂, ∃ t : V, t ∈ (treeDesc hT r w.1).erase w.1 ∧ T.Adj w.1 t := by
    intro ⟨w, hw⟩
    obtain ⟨_, hw2⟩ := Finset.mem_filter.mp hw
    have her : ((treeDesc hT r w).erase w).card = 1 := by
      rw [Finset.card_erase_of_mem (treeDesc_self hT r w), hw2]
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp her
    have ht_mem : t ∈ (treeDesc hT r w).erase w := ht_eq ▸ Finset.mem_singleton_self t
    obtain ⟨hp_w, _⟩ := treeDesc_children_partition hT r w
    rw [hp_w] at ht_mem
    obtain ⟨c, hc_ch, _⟩ := Finset.mem_biUnion.mp ht_mem
    have hcw : c ∈ (treeDesc hT r w).erase w := by
      rw [hp_w]; exact Finset.mem_biUnion.mpr ⟨c, hc_ch, treeDesc_self hT r c⟩
    have hcw' : c ∈ (treeDesc hT r w).erase w := hcw
    rw [ht_eq, Finset.mem_singleton] at hcw
    subst hcw
    exact ⟨c, hcw', ((mem_treeChildren_iff hT r w c).mp hc_ch).1⟩
  choose tipFn htipFn using htip_ex
  let e₁ : Fin C₁.card ≃ C₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe C₁)).symm
  let e₂ : Fin C₂.card ≃ C₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe C₂)).symm
  have hcard_desc : (treeDesc hT r u).card = 1 + C₁.card + 2 * C₂.card := by
    have her : ((treeDesc hT r u).erase u).card = C₁.card + 2 * C₂.card := by
      rw [hpart, Finset.card_biUnion hdisj, ← hC_union, Finset.sum_union hC_disj]
      have hs1 : ∑ w ∈ C₁, (treeDesc hT r w).card = C₁.card := by
        calc ∑ w ∈ C₁, (treeDesc hT r w).card = ∑ _ ∈ C₁, 1 :=
              Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
          _ = C₁.card := by simp
      have hs2 : ∑ w ∈ C₂, (treeDesc hT r w).card = 2 * C₂.card := by
        calc ∑ w ∈ C₂, (treeDesc hT r w).card = ∑ _ ∈ C₂, 2 :=
              Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
          _ = 2 * C₂.card := by simp [Nat.mul_comm]
      rw [hs1, hs2]
    have := Finset.card_erase_add_one (treeDesc_self hT r u)
    omega
  have hnot_u : ∀ w ∈ treeChildren hT r u, ∀ z ∈ treeDesc hT r w, z ≠ u := by
    intro w hw z hz hzu
    have : z ∈ (treeDesc hT r u).erase u := by
      rw [hpart]; exact Finset.mem_biUnion.mpr ⟨w, hw, hz⟩
    exact (Finset.mem_erase.mp this).1 hzu
  have hch_disj : ∀ {w₁ w₂}, w₁ ∈ treeChildren hT r u → w₂ ∈ treeChildren hT r u → w₁ ≠ w₂ →
      ∀ {z₁ z₂}, z₁ ∈ treeDesc hT r w₁ → z₂ ∈ treeDesc hT r w₂ → z₁ ≠ z₂ :=
    fun {_ _} hw₁ hw₂ hne {_ _} hz₁ hz₂ heq =>
      Finset.disjoint_left.mp (hdisj hw₁ hw₂ hne) hz₁ (heq ▸ hz₂)
  let A := mkStarAtom T u (fun i => (e₁ i).1) (fun j => (e₂ j).1) (fun j => tipFn (e₂ j))
    (by omega)
    (fun i => ((mem_treeChildren_iff hT r u _).mp (Finset.mem_filter.mp (e₁ i).2).1).1)
    (fun j => ((mem_treeChildren_iff hT r u _).mp (Finset.mem_filter.mp (e₂ j).2).1).1)
    (fun j => (htipFn (e₂ j)).2)
    (fun i₁ i₂ h => e₁.injective (Subtype.ext h))
    (fun j₁ j₂ h => e₂.injective (Subtype.ext h))
    (fun j₁ j₂ h => by
      by_contra hne
      exact hch_disj (Finset.mem_filter.mp (e₂ j₁).2).1 (Finset.mem_filter.mp (e₂ j₂).2).1
        (fun he => hne (e₂.injective (Subtype.ext he)))
        (Finset.mem_of_mem_erase (htipFn (e₂ j₁)).1)
        (Finset.mem_of_mem_erase (htipFn (e₂ j₂)).1) h)
    (fun i => hnot_u _ (Finset.mem_filter.mp (e₁ i).2).1 _ (treeDesc_self hT r _))
    (fun j => hnot_u _ (Finset.mem_filter.mp (e₂ j).2).1 _ (treeDesc_self hT r _))
    (fun j => hnot_u _ (Finset.mem_filter.mp (e₂ j).2).1 _
      (Finset.mem_of_mem_erase (htipFn (e₂ j)).1))
    (fun i j => hch_disj (Finset.mem_filter.mp (e₁ i).2).1 (Finset.mem_filter.mp (e₂ j).2).1
      (fun he => Finset.disjoint_left.mp hC_disj (e₁ i).2 (he ▸ (e₂ j).2))
      (treeDesc_self hT r _) (treeDesc_self hT r _))
    (fun i j => hch_disj (Finset.mem_filter.mp (e₁ i).2).1 (Finset.mem_filter.mp (e₂ j).2).1
      (fun he => Finset.disjoint_left.mp hC_disj (e₁ i).2 (he ▸ (e₂ j).2))
      (treeDesc_self hT r _) (Finset.mem_of_mem_erase (htipFn (e₂ j)).1))
    (fun j₁ j₂ => by
      by_cases hj : j₁ = j₂
      · subst hj; exact (Finset.mem_erase.mp (htipFn (e₂ j₁)).1).1.symm
      · exact hch_disj (Finset.mem_filter.mp (e₂ j₁).2).1 (Finset.mem_filter.mp (e₂ j₂).2).1
          (fun he => hj (e₂.injective (Subtype.ext he)))
          (treeDesc_self hT r _) (Finset.mem_of_mem_erase (htipFn (e₂ j₂)).1))
  refine ⟨A, rfl, ?_⟩
  have hsub : A.verts ⊆ treeDesc hT r u := by
    intro v hv
    change v ∈ insert u (Finset.univ.map ⟨fun i => (e₁ i).1, _⟩ ∪
      Finset.univ.map ⟨fun j => (e₂ j).1, _⟩ ∪
      Finset.univ.map ⟨fun j => tipFn (e₂ j), _⟩) at hv
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and] at hv
    have hsub_ch : ∀ w ∈ treeChildren hT r u, treeDesc hT r w ⊆ treeDesc hT r u :=
      fun w hw z hz => Finset.mem_of_mem_erase (hpart ▸ Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)
    rcases hv with hvu | (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [hvu]; exact treeDesc_self hT r u
    · exact hsub_ch _ (Finset.mem_filter.mp (e₁ i).2).1 (treeDesc_self hT r _)
    · exact hsub_ch _ (Finset.mem_filter.mp (e₂ j).2).1 (treeDesc_self hT r _)
    · exact hsub_ch _ (Finset.mem_filter.mp (e₂ j).2).1 (Finset.mem_of_mem_erase (htipFn (e₂ j)).1)
  have hAc : A.verts.card = 1 + C₁.card + 2 * C₂.card := A.hcard
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hcard_desc])

private lemma tree_starAtom_partition :
    ∀ (N : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = N → 3 ≤ N →
      ∃ L : List (StarAtom T),
        L.Pairwise (fun A₁ A₂ => Disjoint A₁.verts A₂.verts) ∧
        ∀ v : V, ∃ A ∈ L, v ∈ A.verts := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ T hT hcard hN3
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let r : V := Classical.arbitrary V
    let big : Finset V := Finset.univ.filter fun u => 3 ≤ (treeDesc hT r u).card
    have hbig_ne : big.Nonempty := ⟨r, by simp [big, treeDesc_root, hcard, hN3]⟩
    obtain ⟨u, hu_mem, hu_max⟩ :=
      big.exists_max_image (fun x => (treePath hT r x).length) hbig_ne
    have hu3 : 3 ≤ (treeDesc hT r u).card := (Finset.mem_filter.mp hu_mem).2
    have hch_le : ∀ w ∈ treeChildren hT r u, (treeDesc hT r w).card ≤ 2 := by
      intro w hw
      by_contra hgt
      have hw_big : w ∈ big := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      have hle := hu_max w hw_big
      obtain ⟨_, hpw⟩ := (mem_treeChildren_iff hT r u w).mp hw
      simp [hpw] at hle
    let rem : Finset V := Finset.univ \ treeDesc hT r u
    have hrem_add : rem.card + (treeDesc hT r u).card = N := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]
      exact Nat.sub_add_cancel (hcard ▸ Finset.card_le_univ _)
    by_cases hr0 : rem.card = 0
    · obtain ⟨A, _, hAv⟩ := build_pure_atom hT r u hu3 hch_le
      refine ⟨[A], List.pairwise_singleton _ _, fun v => ⟨A, List.mem_singleton_self A, ?_⟩⟩
      have : treeDesc hT r u = Finset.univ := by
        exact Finset.eq_univ_of_card _ (by omega)
      rw [hAv, this]; exact Finset.mem_univ v
    · have hur : u ≠ r := fun h => hr0 (by simp [rem, h, treeDesc_root])
      obtain ⟨p, hp_not, hup, hrem_reach⟩ := tree_parent_of_ne_root hT hur
      have hp_rem : p ∈ rem := by simp [rem, hp_not]
      by_cases hr1 : rem.card = 1
      · have hrem_eq : rem = {p} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hp_rem, fun z hz => Finset.card_le_one.mp hr1.le z hz p hp_rem⟩
        obtain ⟨A₀, hA₀c, hA₀v⟩ := build_pure_atom hT r u hu3 hch_le
        obtain ⟨A, hAv⟩ := starAtomAddLeaf A₀ p (hA₀v ▸ hp_not) (hA₀c ▸ hup)
        refine ⟨[A], List.pairwise_singleton _ _, fun v => ⟨A, List.mem_singleton_self A, ?_⟩⟩
        rw [hAv, hA₀v]
        by_cases hv : v ∈ treeDesc hT r u
        · exact Finset.mem_union_left _ hv
        · have : v ∈ rem := by simp [rem, hv]
          rw [hrem_eq] at this; exact Finset.mem_union_right _ this
      · by_cases hr2 : rem.card = 2
        · have her : (rem.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp_rem, hr2]
          obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp her
          have hq_mem : q ∈ rem.erase p := hq_eq ▸ Finset.mem_singleton_self q
          have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem).1
          have hq_not : q ∉ treeDesc hT r u :=
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq_mem)).2
          have hrem_eq : rem = {p, q} := by rw [← Finset.insert_erase hp_rem, hq_eq]
          let T' := T.comap (Subtype.val : {v // v ∉ treeDesc hT r u} → V)
          obtain ⟨wp, _⟩ := hrem_reach p hp_not (hT.1 r p)
          obtain ⟨wq, _⟩ := hrem_reach q hq_not (hT.1 r q)
          let wpq := (wp.reverse.append wq).bypass
          have hpq_adj : T.Adj p q := by
            cases wpq with
            | nil => exact (hqp rfl).elim
            | @cons _ z _ hadj rest =>
              have hz_rem : z.1 ∈ rem := by simp [rem, z.2]
              rw [hrem_eq] at hz_rem
              rcases Finset.mem_insert.mp hz_rem with hzp | hzq
              · exact (T.loopless.irrefl p (hzp ▸ hadj)).elim
              · exact Finset.mem_singleton.mp hzq ▸ hadj
          obtain ⟨A₀, hA₀c, hA₀v⟩ := build_pure_atom hT r u hu3 hch_le
          obtain ⟨A, hAv⟩ := starAtomAddPair A₀ p q (hA₀v ▸ hp_not) (hA₀v ▸ hq_not)
            hqp.symm (hA₀c ▸ hup) hpq_adj
          refine ⟨[A], List.pairwise_singleton _ _, fun v => ⟨A, List.mem_singleton_self A, ?_⟩⟩
          rw [hAv, hA₀v]
          by_cases hv : v ∈ treeDesc hT r u
          · exact Finset.mem_union_left _ hv
          · have : v ∈ rem := by simp [rem, hv]
            rw [hrem_eq] at this; exact Finset.mem_union_right _ this
        · have hr3 : 3 ≤ rem.card := by omega
          let U := {v : V // v ∉ treeDesc hT r u}
          let T' : SimpleGraph U := T.comap Subtype.val
          have hr_not : r ∉ treeDesc hT r u := by
            rw [mem_treeDesc_iff]
            have h0 : treePath hT r r = .nil :=
              (treePath_eq hT .nil SimpleGraph.Walk.IsPath.nil).symm
            rw [h0]; simpa using hur
          have : Nonempty U := ⟨⟨r, hr_not⟩⟩
          have hT' : T'.IsTree := by
            refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun a c hc =>
              hT.2 (c.map (SimpleGraph.Hom.comap Subtype.val T)) (hc.map Subtype.val_injective)⟩
            obtain ⟨wa, _⟩ := hrem_reach a.1 a.2 (hT.1 r a.1)
            obtain ⟨wb, _⟩ := hrem_reach b.1 b.2 (hT.1 r b.1)
            exact ⟨wa.reverse.append wb⟩
          have hcard_U : Fintype.card U = rem.card := by
            rw [Fintype.card_subtype]
            congr 1; ext v; simp [rem]
          obtain ⟨L', hpw', hcov'⟩ := ih rem.card (by omega) T' hT' hcard_U hr3
          let liftAtom : StarAtom T' → StarAtom T := fun B => {
            verts := B.verts.map ⟨Subtype.val, Subtype.val_injective⟩
            center := B.center.1, a := B.a, b := B.b
            leaf := fun i => (B.leaf i).1
            mid := fun j => (B.mid j).1
            tip := fun j => (B.tip j).1
            hsize := B.hsize
            hcard := (Finset.card_map _).trans B.hcard
            hcenter := Finset.mem_map.mpr ⟨B.center, B.hcenter, rfl⟩
            hleaf_mem := fun i => Finset.mem_map.mpr ⟨B.leaf i, B.hleaf_mem i, rfl⟩
            hmid_mem := fun j => Finset.mem_map.mpr ⟨B.mid j, B.hmid_mem j, rfl⟩
            htip_mem := fun j => Finset.mem_map.mpr ⟨B.tip j, B.htip_mem j, rfl⟩
            hleaf_adj := fun i => B.hleaf_adj i
            hmid_adj := fun j => B.hmid_adj j
            htip_adj := fun j => B.htip_adj j
            hleaf_inj := fun i₁ i₂ h => B.hleaf_inj (Subtype.ext h)
            hmid_inj := fun j₁ j₂ h => B.hmid_inj (Subtype.ext h)
            htip_inj := fun j₁ j₂ h => B.htip_inj (Subtype.ext h)
            hleaf_ne := fun i h => B.hleaf_ne i (Subtype.ext h)
            hmid_ne := fun j h => B.hmid_ne j (Subtype.ext h)
            htip_ne := fun j h => B.htip_ne j (Subtype.ext h)
            hleaf_mid := fun i j h => B.hleaf_mid i j (Subtype.ext h)
            hleaf_tip := fun i j h => B.hleaf_tip i j (Subtype.ext h)
            hmid_tip := fun j₁ j₂ h => B.hmid_tip j₁ j₂ (Subtype.ext h)
          }
          obtain ⟨A, _, hAv⟩ := build_pure_atom hT r u hu3 hch_le
          refine ⟨A :: L'.map liftAtom, List.pairwise_cons.mpr ⟨?_, ?_⟩, fun v => ?_⟩
          · intro C hC
            obtain ⟨B, _, rfl⟩ := List.mem_map.mp hC
            refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
            rw [hAv] at hzA
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hzB
            exact y.2 hzA
          · rw [List.pairwise_map]
            refine List.Pairwise.imp (fun hd => Finset.disjoint_left.mpr fun z h1 h2 => ?_) hpw'
            obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_map.mp h2
            exact Finset.disjoint_left.mp hd hy₁ (Subtype.ext heq ▸ hy₂)
          · by_cases hv : v ∈ treeDesc hT r u
            · exact ⟨A, List.mem_cons_self .., hAv ▸ hv⟩
            · obtain ⟨B, hBm, hvB⟩ := hcov' ⟨v, hv⟩
              exact ⟨liftAtom B, List.mem_cons_of_mem _ (List.mem_map_of_mem hBm),
                Finset.mem_map.mpr ⟨⟨v, hv⟩, hvB, rfl⟩⟩

private lemma exists_spanning_tree {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree := by
  classical
  cases nonempty_fintype V
  have hex : ∃ m : ℕ, ∃ T : SimpleGraph V, T ≤ G ∧ T.Connected ∧ T.edgeFinset.card = m :=
    ⟨G.edgeFinset.card, G, le_rfl, hG, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨T, hTG, hTc, hcard⟩ := Nat.find_spec hex
  refine ⟨T, hTG, hTc, fun v₀ c hcyc => ?_⟩
  cases c with
  | nil => exact hcyc.ne_nil rfl
  | @cons _ w _ hadj rest =>
    let T' : SimpleGraph V := T.deleteEdges {s(v₀, w)}
    have hT'le : T' ≤ T := SimpleGraph.deleteEdges_le _
    have hconn' : T'.Connected := by
      have hdetour : T'.Reachable w v₀ := by
        have hnot : s(v₀, w) ∉ rest.edges := by
          have hnd := hcyc.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hlift : ∀ {a b : V} (q : T.Walk a b), s(v₀, w) ∉ q.edges → T'.Reachable a b := by
          intro a b q; induction q with
          | nil => intro _; exact .refl _
          | @cons x y _ h q ih =>
            intro hne
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hne
            have h' : T'.Adj x y := by
              rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨h, Ne.symm hne.1⟩
            exact h'.reachable.trans (ih hne.2)
        exact hlift rest hnot
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨p⟩ := hTc a b
      have hrep : ∀ {x y : V} (q : T.Walk x y), T'.Reachable x y := by
        intro x y q; induction q with
        | nil => exact .refl _
        | @cons x y _ h q ih =>
          have hxy : T'.Reachable x y := by
            by_cases he : s(x, y) = s(v₀, w)
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hdetour.symm
              · exact hdetour
            · exact SimpleGraph.Adj.reachable (by
                rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨h, he⟩)
          exact hxy.trans ih
      exact hrep p
    have hlt : T'.edgeFinset.card < m₀ := by
      have hlt' : T'.edgeFinset.card < T.edgeFinset.card :=
        Finset.card_lt_card ⟨SimpleGraph.edgeFinset_mono hT'le, fun hsub => by
          have hm0 : s(v₀, w) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
          have hmem' : T'.Adj v₀ w := SimpleGraph.mem_edgeFinset.mp (hsub hm0)
          simp [T', SimpleGraph.deleteEdges_adj] at hmem'⟩
      exact lt_of_lt_of_eq hlt' hcard
    exact Nat.find_min hex hlt ⟨T', hT'le.trans hTG, hconn', by convert rfl⟩

private lemma atom_phi_nonneg {α β a b : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α ≤ 3 * β)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hsz : 3 ≤ 1 + a + 2 * b) :
    0 ≤ α * (1 + a + b + 1 - (1 + a + 2 * b)) +
      β * (5 * (1 + a + b) - 10 - (1 + a + 2 * b)) := by
  have hid : α * (1 + a + b + 1 - (1 + a + 2 * b)) +
      β * (5 * (1 + a + b) - 10 - (1 + a + 2 * b)) =
      4 * β * a + (3 * β - α) * b + (α - 6 * β) := by ring
  rw [hid]
  by_cases hb0 : b = 0
  · subst hb0; nlinarith
  · by_cases hb1 : b = 1
    · subst hb1; nlinarith
    · have hb2 : 2 ≤ b := by omega
      nlinarith

private lemma atoms_partial_domination {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (L : List (StarAtom T))
    (hpw : L.Pairwise (fun A₁ A₂ => Disjoint A₁.verts A₂.verts))
    (hcov : ∀ v : V, ∃ A ∈ L, v ∈ A.verts) {W B : ℕ} (hW : 1 ≤ W) (hWB : W ≤ B)
    (hB2 : B ≤ 2 * W) (h1 : Fintype.card V ≤ 3 * B - 2 * W)
    (h2 : 4 * Fintype.card V ≤ 10 * B - 5 * W) :
    ∃ S : Finset V, S.card ≤ B - W ∧
      Fintype.card V ≤ (Finset.univ.filter fun v => ∃ u ∈ S, u = v ∨ T.Adj u v).card + W := by
  let m := L.length
  let R := B - W
  have hRW : R ≤ W := by omega
  let g : Fin m → StarAtom T := fun i => L[i.1]
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (g i).verts (g j).verts := by
    intro i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hgt).symm
  have huniv : Finset.univ.biUnion (fun i : Fin m => (g i).verts) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun v => ?_
    obtain ⟨A, hAm, hvA⟩ := hcov v
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hAm
    exact Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, hvA⟩
  have hsum_n : ∑ i : Fin m, (g i).verts.card = Fintype.card V := by
    have hcb := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m)))
      (t := fun i => (g i).verts) (fun i _ j _ h => hdisj i j h)
    rw [huniv, Finset.card_univ] at hcb; exact hcb.symm
  have hcombine : ∀ (s c : Fin m → ℕ),
      (∀ i, ∃ Sᵢ ⊆ (g i).verts, Sᵢ.card ≤ s i ∧
        c i ≤ ((g i).verts.filter fun v => ∃ u ∈ Sᵢ, u = v ∨ T.Adj u v).card) →
      ∃ S : Finset V, S.card ≤ ∑ i, s i ∧
        ∑ i, c i ≤ (Finset.univ.filter fun v => ∃ u ∈ S, u = v ∨ T.Adj u v).card := by
    intro s c hex
    choose Sᵢ hsub hsc hcc using hex
    let S := Finset.univ.biUnion Sᵢ
    refine ⟨S, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hsc i), ?_⟩
    let Cᵢ : Fin m → Finset V := fun i =>
      (g i).verts.filter fun v => ∃ u ∈ Sᵢ i, u = v ∨ T.Adj u v
    have hcd : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Cᵢ :=
      fun i _ j _ h => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj i j h)
    have hcsub : Finset.univ.biUnion Cᵢ ⊆
        Finset.univ.filter fun v => ∃ u ∈ S, u = v ∨ T.Adj u v := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨_, u, hu, huv⟩ := Finset.mem_filter.mp hvi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, u,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩, huv⟩
    calc ∑ i, c i ≤ ∑ i, (Cᵢ i).card := Finset.sum_le_sum fun i _ => hcc i
      _ = (Finset.univ.biUnion Cᵢ).card := (Finset.card_biUnion hcd).symm
      _ ≤ _ := Finset.card_le_card hcsub
  let c₁ : Fin m → ℕ := fun i =>
    if (g i).a = 0 ∧ (g i).b = 1 then 3 else 1 + (g i).a + (g i).b
  have hc₁_ge3 : ∀ i, 3 ≤ c₁ i := fun i => by
    dsimp only [c₁]; split_ifs with h
    · omega
    · have := (g i).hsize; omega
  have hc₁_le : ∀ i, c₁ i ≤ (g i).verts.card := fun i => by
    rw [(g i).hcard]; dsimp only [c₁]; split_ifs with h <;> omega
  have hc₁_five : ∀ i, (g i).verts.card + 10 ≤ 5 * c₁ i := fun i => by
    rw [(g i).hcard]; have := (g i).hsize; dsimp only [c₁]; split_ifs with h <;> omega
  by_cases hRm : R ≤ m
  · obtain ⟨S, hSc, hCc⟩ := hcombine
      (fun i => if i.1 < R then 1 else 0) (fun i => if i.1 < R then 3 else 0)
      (fun i => by
        split_ifs with hi
        · obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).1 0
          exact ⟨Sᵢ, hsub, hsc, (le_min (hc₁_ge3 i |>.trans (hc₁_le i)) (hc₁_ge3 i)).trans hcc⟩
        · exact ⟨∅, Finset.empty_subset _, le_rfl, Nat.zero_le _⟩)
    have hsum1 : ∑ i : Fin m, (if i.1 < R then (1 : ℕ) else 0) = R := by
      have : (Finset.univ.filter fun i : Fin m => i.1 < R).card = R := by
        have : (Finset.univ.filter fun i : Fin m => i.1 < R) =
            (Finset.range R).attach.map ⟨fun x => ⟨x.1, by
              have := Finset.mem_range.mp x.2; omega⟩,
              fun x y h => Subtype.ext (Fin.mk.inj h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and]
          exact ⟨fun h => ⟨⟨i.1, Finset.mem_range.mpr h⟩, rfl⟩,
            fun ⟨x, hx⟩ => hx ▸ Finset.mem_range.mp x.2⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      simp [this]
    have hsum3 : ∑ i : Fin m, (if i.1 < R then (3 : ℕ) else 0) = 3 * R := by
      have : ∀ i : Fin m, (if i.1 < R then (3 : ℕ) else 0) =
          3 * (if i.1 < R then 1 else 0) := fun i => by split_ifs <;> rfl
      simp_rw [this, ← Finset.mul_sum, hsum1]
    exact ⟨S, hSc.trans hsum1.le, by omega⟩
  · let F₂ : Finset (Fin m) := Finset.univ.filter fun i => (g i).a = 0 ∧ (g i).b = 2
    by_cases hE2 : R - m ≤ F₂.card
    · obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hE2
      obtain ⟨S, hSc, hCc⟩ := hcombine
        (fun i => if i ∈ A₂ then 2 else 1) (fun i => if i ∈ A₂ then 5 else c₁ i)
        (fun i => by
          split_ifs with hi
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp (hA₂sub hi)).2
            obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).2 ha (by omega)
            refine ⟨Sᵢ, hsub, hb ▸ hsc, ?_⟩
            rw [Finset.filter_eq_self.mpr hcc, (g i).hcard, ha, hb]
          · obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).1 0
            exact ⟨Sᵢ, hsub, hsc, (min_eq_right (hc₁_le i)).symm.le.trans hcc⟩)
      have hs_eq : ∑ i : Fin m, (if i ∈ A₂ then 2 else 1) = R := by
        have : ∀ i : Fin m, (if i ∈ A₂ then 2 else 1) = 1 + if i ∈ A₂ then 1 else 0 :=
          fun i => by split_ifs <;> rfl
        simp_rw [this, Finset.sum_add_distrib]; simp [hA₂card]; omega
      have hc_eq : 5 * ∑ i : Fin m, (if i ∈ A₂ then 5 else c₁ i) ≥
          Fintype.card V + 10 * R := by
        have hstep : ∀ i : Fin m, (g i).verts.card + 10 * (if i ∈ A₂ then 2 else 1) ≤
            5 * (if i ∈ A₂ then 5 else c₁ i) := fun i => by
          split_ifs with hi
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp (hA₂sub hi)).2
            rw [(g i).hcard, ha, hb]
          · simpa using hc₁_five i
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_n, hs_eq] at hsum
        exact hsum
      exact ⟨S, hSc.trans hs_eq.le, by omega⟩
    · -- Upgrade all of F₂, then greedily upgrade F₃ := {a = 0 ∧ b ≥ 3} in increasing order of b!
      let F₃ : Finset (Fin m) := Finset.univ.filter fun i => (g i).a = 0 ∧ 3 ≤ (g i).b
      let L₃ : List (Fin m) := F₃.toList.mergeSort (fun i j => decide ((g i).b ≤ (g j).b))
      have hL₃_nd : L₃.Nodup := (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr F₃.nodup_toList
      have hL₃_mem : ∀ i, i ∈ L₃ ↔ i ∈ F₃ := fun i =>
        (List.mem_mergeSort.trans Finset.mem_toList)
      have hL₃_sorted : L₃.Pairwise (fun i j => (g i).b ≤ (g j).b) := by
        have htot : ∀ i j : Fin m, (decide ((g i).b ≤ (g j).b) ||
            decide ((g j).b ≤ (g i).b)) = true := fun i j => by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
        have htr : ∀ i j k : Fin m, decide ((g i).b ≤ (g j).b) = true →
            decide ((g j).b ≤ (g k).b) = true → decide ((g i).b ≤ (g k).b) = true := by
          intro i j k h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2
        exact (List.pairwise_mergeSort htr htot _).imp (by simp)
      let E₀ := R - m - F₂.card
      -- Find maximal prefix of L₃ whose sum of (b - 1) is ≤ E₀
      have hpref : (∃ U : Finset (Fin m), U ⊆ F₃ ∧ ∑ i ∈ U, ((g i).b - 1) ≤ E₀ ∧
          (U = F₃ ∨ ∃ istar ∈ F₃ \ U,
            (∀ i ∈ U, (g i).b ≤ (g istar).b) ∧
            (∀ i ∈ F₃ \ U, (g istar).b ≤ (g i).b) ∧
            E₀ - ∑ i ∈ U, ((g i).b - 1) ≤ (g istar).b - 2)) := by
        have hrec : ∀ (xs : List (Fin m)) (rem : ℕ),
            xs.Nodup → (∀ x ∈ xs, x ∈ F₃) → xs.Pairwise (fun i j => (g i).b ≤ (g j).b) →
            ∃ U : Finset (Fin m), (∀ x ∈ U, x ∈ xs) ∧ ∑ i ∈ U, ((g i).b - 1) ≤ rem ∧
              ((∀ x ∈ xs, x ∈ U) ∨ ∃ istar ∈ xs, istar ∉ U ∧
                (∀ i ∈ U, (g i).b ≤ (g istar).b) ∧
                (∀ i ∈ xs, i ∉ U → (g istar).b ≤ (g i).b) ∧
                rem - ∑ i ∈ U, ((g i).b - 1) ≤ (g istar).b - 2) := by
          intro xs; induction xs with
          | nil => intro rem _ _ _; exact ⟨∅, by simp, by simp, Or.inl (by simp)⟩
          | cons x xs ihx =>
            intro rem hnd hsub hsr
            obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
            obtain ⟨hx_le, hsr'⟩ := List.pairwise_cons.mp hsr
            have hx3 : 3 ≤ (g x).b := (Finset.mem_filter.mp (hsub x (List.mem_cons_self ..))).2.2
            by_cases hfit : (g x).b - 1 ≤ rem
            · obtain ⟨U', hU'sub, hU'sum, hU'end⟩ :=
                ihx (rem - ((g x).b - 1)) hnd' (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hsr'
              have hxU' : x ∉ U' := fun h => hx_not (hU'sub x h)
              refine ⟨insert x U', fun y hy => ?_, ?_, ?_⟩
              · rcases Finset.mem_insert.mp hy with rfl | hy
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hU'sub y hy)
              · rw [Finset.sum_insert hxU']; omega
              · rcases hU'end with hall | ⟨is, his_m, his_n, hle1, hle2, hrem⟩
                · left; intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy
                  · exact Finset.mem_insert_self ..
                  · exact Finset.mem_insert_of_mem (hall y hy)
                · right; refine ⟨is, List.mem_cons_of_mem _ his_m, ?_, ?_, ?_, ?_⟩
                  · simp [his_n, show is ≠ x from fun h => hx_not (h ▸ his_m)]
                  · intro i hi
                    rcases Finset.mem_insert.mp hi with rfl | hi
                    · exact hx_le is his_m
                    · exact hle1 i hi
                  · intro i hi hni
                    rcases List.mem_cons.mp hi with rfl | hi
                    · exact (hni (Finset.mem_insert_self ..)).elim
                    · exact hle2 i hi fun h => hni (Finset.mem_insert_of_mem h)
                  · rw [Finset.sum_insert hxU']; omega
            · refine ⟨∅, by simp, by simp, Or.inr ⟨x, List.mem_cons_self .., by simp, by simp,
                fun i hi _ => ?_, by simp; omega⟩⟩
              rcases List.mem_cons.mp hi with rfl | hi
              · exact le_rfl
              · exact hx_le i hi
        obtain ⟨U, hU1, hU2, hU3⟩ := hrec L₃ E₀ hL₃_nd (fun x hx => (hL₃_mem x).mp hx) hL₃_sorted
        refine ⟨U, fun x hx => (hL₃_mem x).mp (hU1 x hx), hU2, ?_⟩
        rcases hU3 with hall | ⟨is, his1, his2, h1', h2', h3'⟩
        · exact Or.inl (Finset.Subset.antisymm (fun x hx => (hL₃_mem x).mp (hU1 x hx))
            fun x hx => hall x ((hL₃_mem x).mpr hx))
        · exact Or.inr ⟨is, Finset.mem_sdiff.mpr ⟨(hL₃_mem is).mp his1, his2⟩, h1',
            fun i hi => h2' i ((hL₃_mem i).mpr (Finset.mem_sdiff.mp hi).1)
              (Finset.mem_sdiff.mp hi).2, h3'⟩
      obtain ⟨U, hUF₃, hUsum, hUend⟩ := hpref
      have hdF2U : Disjoint F₂ U := Finset.disjoint_left.mpr fun i h2' hU' => by
        have hb2 := (Finset.mem_filter.mp h2').2.2
        have hb3 := (Finset.mem_filter.mp (hUF₃ hU')).2.2
        omega
      let sBase : Fin m → ℕ := fun i =>
        if i ∈ F₂ then 2 else if i ∈ U then (g i).b else 1
      let cBase : Fin m → ℕ := fun i =>
        if i ∈ F₂ then 5 else if i ∈ U then 1 + 2 * (g i).b else c₁ i
      have hsBase_sum : ∑ i, sBase i = m + F₂.card + ∑ i ∈ U, ((g i).b - 1) := by
        have hpt : ∀ i : Fin m, sBase i = 1 + (if i ∈ F₂ then 1 else 0) +
            (if i ∈ U then (g i).b - 1 else 0) := fun i => by
          dsimp only [sBase]
          by_cases h2' : i ∈ F₂
          · have hU' : i ∉ U := Finset.disjoint_left.mp hdF2U h2'
            simp [h2', hU']
          · by_cases hU' : i ∈ U
            · have hb3 := (Finset.mem_filter.mp (hUF₃ hU')).2.2
              simp [h2', hU']; omega
            · simp [h2', hU']
        simp_rw [hpt, Finset.sum_add_distrib]; simp [Finset.sum_ite_mem, Finset.univ_inter]
      let eRem := E₀ - ∑ i ∈ U, ((g i).b - 1)
      have hs_plus_e : (∑ i, sBase i) + eRem = R := by omega
      have hBase_cov : ∀ i, ∃ Sᵢ ⊆ (g i).verts, Sᵢ.card ≤ sBase i ∧
          cBase i ≤ ((g i).verts.filter fun v => ∃ u ∈ Sᵢ, u = v ∨ T.Adj u v).card := by
        intro i; dsimp only [sBase, cBase]
        by_cases h2' : i ∈ F₂
        · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h2').2
          obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).2 ha (by omega)
          simp only [if_pos h2']
          refine ⟨Sᵢ, hsub, hb ▸ hsc, ?_⟩
          rw [Finset.filter_eq_self.mpr hcc, (g i).hcard, ha, hb]
        · simp only [if_neg h2']
          by_cases hU' : i ∈ U
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp (hUF₃ hU')).2
            obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).2 ha (by omega)
            simp only [if_pos hU']
            refine ⟨Sᵢ, hsub, hsc, ?_⟩
            rw [Finset.filter_eq_self.mpr hcc, (g i).hcard, ha]
          · simp only [if_neg hU']
            obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).1 0
            exact ⟨Sᵢ, hsub, hsc, (min_eq_right (hc₁_le i)).symm.le.trans hcc⟩
      rcases hUend with rfl | ⟨istar, histar, hle_up, hle_dn, he_le⟩
      · -- All of F₃ upgraded: 2 * (cBase i - sBase i) ≥ n_i for every i!
        obtain ⟨S₀, hS₀c, hC₀c⟩ := hcombine sBase cBase hBase_cov
        let Cov₀ := Finset.univ.filter fun v : V => ∃ u ∈ S₀, u = v ∨ T.Adj u v
        let Unc := Finset.univ \ Cov₀
        let take := min eRem Unc.card
        obtain ⟨Extra, hEx_sub, hEx_card⟩ :=
          Finset.exists_subset_card_eq (min_le_right eRem Unc.card)
        let S := S₀ ∪ Extra
        have hSc : S.card ≤ R := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [hEx_card]; omega
        have hCov_ge : min (Fintype.card V) ((∑ i, cBase i) + eRem) ≤
            (Finset.univ.filter fun v : V => ∃ u ∈ S, u = v ∨ T.Adj u v).card := by
          have hsub : Cov₀ ∪ Extra ⊆
              Finset.univ.filter fun v : V => ∃ u ∈ S, u = v ∨ T.Adj u v := by
            intro v hv
            rw [Finset.mem_filter]
            rcases Finset.mem_union.mp hv with hv | hv
            · obtain ⟨_, u, hu, huv⟩ := Finset.mem_filter.mp hv
              exact ⟨Finset.mem_univ v, u, Finset.mem_union_left _ hu, huv⟩
            · exact ⟨Finset.mem_univ v, v, Finset.mem_union_right _ hv, Or.inl rfl⟩
          have hd : Disjoint Cov₀ Extra := Finset.disjoint_left.mpr fun v hv1 hv2 =>
            (Finset.mem_sdiff.mp (hEx_sub hv2)).2 hv1
          have huc : Unc.card + Cov₀.card = Fintype.card V := by
            exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, hEx_card] at hle
          have hC₀ : ∑ i, cBase i ≤ Cov₀.card := hC₀c
          have : take = min eRem Unc.card := rfl; omega
        have h2diff : ∀ i : Fin m, (g i).verts.card + 2 * sBase i ≤ 2 * cBase i := fun i => by
          dsimp only [sBase, cBase]; rw [(g i).hcard]
          by_cases h2' : i ∈ F₂
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h2').2; simp [h2', ha, hb]
          · by_cases h3' : i ∈ F₃
            · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h3').2; simp [h2', h3', ha]; omega
            · simp only [if_neg h2', if_neg h3']
              dsimp only [c₁]; split_ifs with h01
              · omega
              · have := (g i).hsize
                have hnot : ¬ ((g i).a = 0 ∧ 2 ≤ (g i).b) := fun ⟨ha, hb⟩ => by
                  by_cases he : (g i).b = 2
                  · exact h2' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha, he⟩)
                  · exact h3' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha, by omega⟩)
                omega
        have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2diff i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_n] at hsum2
        exact ⟨S, hSc, by omega⟩
      · -- Stopped at istar ∈ F₃ \ U with eRem ≤ b_* - 2: spend eRem on tips of istar!
        obtain ⟨hisF₃, his_notU⟩ := Finset.mem_sdiff.mp histar
        obtain ⟨his_a, his_b3⟩ := (Finset.mem_filter.mp hisF₃).2
        have his_notF₂ : istar ∉ F₂ := fun h => by
          have := (Finset.mem_filter.mp h).2.2; omega
        obtain ⟨S, hSc, hCc⟩ := hcombine
          (fun i => sBase i + if i = istar then eRem else 0)
          (fun i => cBase i + if i = istar then eRem else 0)
          (fun i => by
            by_cases hi : i = istar
            · subst hi
              simp only [sBase, cBase, if_neg his_notF₂, if_neg his_notU, ↓reduceIte]
              obtain ⟨Sᵢ, hsub, hsc, hcc⟩ := (atom_cover_options (g i)).1 eRem
              refine ⟨Sᵢ, hsub, hsc, ?_⟩
              have hle : c₁ i + eRem ≤ (g i).verts.card := by
                rw [(g i).hcard]; dsimp only [c₁]; rw [if_neg (by omega)]; omega
              rwa [min_eq_right hle] at hcc
            · simp only [if_neg hi, Nat.add_zero]; exact hBase_cov i)
        have hss : ∑ i, (sBase i + if i = istar then eRem else 0) = R := by
          rw [Finset.sum_add_distrib]; simp [hs_plus_e]
        have hcs : ∑ i, (cBase i + if i = istar then eRem else 0) = (∑ i, cBase i) + eRem := by
          rw [Finset.sum_add_distrib]; simp
        refine ⟨S, hSc.trans hss.le, ?_⟩
        -- Prove (∑ cBase) + eRem + W ≥ n using (3, 2) for b_* = 3 and (2, 1) for b_* ≥ 4!
        let C := (∑ i, cBase i) + eRem
        let n := Fintype.card V
        suffices hsuff : n ≤ C + W by omega
        by_contra hlt
        -- Then I := (C + R - n : ℤ) ≤ -1 and II := (5*C - 10*R - n : ℤ) ≤ -1!
        have hI_neg : (C : ℤ) + (R : ℤ) - (n : ℤ) ≤ -1 := by omega
        have hII_neg : 5 * (C : ℤ) - 10 * (R : ℤ) - (n : ℤ) ≤ -1 := by omega
        let atomI : Fin m → ℤ := fun i => (cBase i : ℤ) + (sBase i : ℤ) - ((g i).verts.card : ℤ)
        let atomII : Fin m → ℤ := fun i =>
          5 * (cBase i : ℤ) - 10 * (sBase i : ℤ) - ((g i).verts.card : ℤ)
        have hsumI : (∑ i, atomI i) + 2 * (eRem : ℤ) = (C : ℤ) + (R : ℤ) - (n : ℤ) := by
          simp only [atomI, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have h1' : (∑ i, (cBase i : ℤ)) = ((∑ i, cBase i : ℕ) : ℤ) := (Nat.cast_sum ..).symm
          have h2' : (∑ i, (sBase i : ℤ)) = ((∑ i, sBase i : ℕ) : ℤ) := (Nat.cast_sum ..).symm
          have h3' : (∑ i, ((g i).verts.card : ℤ)) = (n : ℤ) := by
            rw [← Nat.cast_sum, hsum_n]
          rw [h1', h2', h3']; omega
        have hsumII : (∑ i, atomII i) - 5 * (eRem : ℤ) = 5 * (C : ℤ) - 10 * (R : ℤ) - (n : ℤ) := by
          simp only [atomII, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1' : (∑ i, (cBase i : ℤ)) = ((∑ i, cBase i : ℕ) : ℤ) := (Nat.cast_sum ..).symm
          have h2' : (∑ i, (sBase i : ℤ)) = ((∑ i, sBase i : ℕ) : ℤ) := (Nat.cast_sum ..).symm
          have h3' : (∑ i, ((g i).verts.card : ℤ)) = (n : ℤ) := by
            rw [← Nat.cast_sum, hsum_n]
          rw [h1', h2', h3']; omega
        have hatom_form : ∀ (α β : ℤ), 0 ≤ α → 0 ≤ β → α ≤ 3 * β →
            (∀ i : Fin m, i ≠ istar →
              (i ∈ U → 0 ≤ α * ((g i).b : ℤ) + β * (4 - 2 * ((g i).b : ℤ))) →
              (i ∈ F₃ \ U → 0 ≤ α * (1 - ((g i).b : ℤ)) + β * (3 * ((g i).b : ℤ) - 6)) →
              0 ≤ α * atomI i + β * atomII i) := by
          intro α β hα hβ hαβ i _ hUp hDn
          dsimp only [atomI, atomII, sBase, cBase]
          rw [(g i).hcard]
          by_cases h2' : i ∈ F₂
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h2').2
            simp only [if_pos h2', ha, hb]; push_cast; linarith
          · simp only [if_neg h2']
            by_cases hU' : i ∈ U
            · obtain ⟨ha, _⟩ := (Finset.mem_filter.mp (hUF₃ hU')).2
              simp only [if_pos hU', ha]; have := hUp hU'; push_cast at this ⊢; linarith
            · simp only [if_neg hU']
              by_cases h3' : i ∈ F₃
              · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h3').2
                have hci : c₁ i = 1 + (g i).b := by
                  dsimp only [c₁]; rw [if_neg (by omega), ha, Nat.add_zero]
                rw [hci, ha]
                have := hDn (Finset.mem_sdiff.mpr ⟨h3', hU'⟩); push_cast at this ⊢; linarith
              · dsimp only [c₁]; split_ifs with h01
                · rw [h01.1, h01.2]; push_cast; linarith
                · have hsz := (g i).hsize
                  have ha1 : 1 ≤ (g i).a := by
                    by_contra ha0
                    have ha0' : (g i).a = 0 := by omega
                    by_cases hb2 : (g i).b = 2
                    · exact h2' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0', hb2⟩)
                    · exact h3' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0', by omega⟩)
                  have hph := atom_phi_nonneg hα hβ hαβ (a := ((g i).a : ℤ))
                    (b := ((g i).b : ℤ)) (by omega) (by omega) (by omega)
                  push_cast; linarith
        have histar_vals : atomI istar = 1 - ((g istar).b : ℤ) ∧
            atomII istar = 3 * ((g istar).b : ℤ) - 6 := by
          have hci : c₁ istar = 1 + (g istar).b := by
            dsimp only [c₁]; rw [if_neg (by omega), his_a, Nat.add_zero]
          simp only [atomI, atomII, sBase, cBase, if_neg his_notF₂, if_neg his_notU,
            (g istar).hcard, his_a, hci]
          push_cast; omega
        by_cases hb3 : (g istar).b = 3
        · have hge : ∀ i ∈ Finset.univ.erase istar, 0 ≤ 3 * atomI i + 2 * atomII i := by
            intro i hi
            refine hatom_form 3 2 (by omega) (by omega) (by omega) i
              (Finset.mem_erase.mp hi).1 (fun hU' => ?_) (fun hD' => ?_)
            · have : (g i).b ≤ 3 := hb3 ▸ hle_up i hU'; omega
            · have : 3 ≤ (g i).b := hb3 ▸ hle_dn i hD'; omega
          have hsum_ge : 0 ≤ ∑ i ∈ Finset.univ.erase istar, (3 * atomI i + 2 * atomII i) :=
            Finset.sum_nonneg hge
          have htot : ∑ i : Fin m, (3 * atomI i + 2 * atomII i) =
              (3 * atomI istar + 2 * atomII istar) +
                ∑ i ∈ Finset.univ.erase istar, (3 * atomI i + 2 * atomII i) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ istar)).symm
          have hsplit : ∑ i : Fin m, (3 * atomI i + 2 * atomII i) =
              3 * (∑ i, atomI i) + 2 * (∑ i, atomII i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have he1 : eRem ≤ 1 := by omega
          omega
        · have hb4 : 4 ≤ (g istar).b := by omega
          have hge : ∀ i ∈ Finset.univ.erase istar, 0 ≤ 2 * atomI i + 1 * atomII i := by
            intro i hi
            refine hatom_form 2 1 (by omega) (by omega) (by omega) i
              (Finset.mem_erase.mp hi).1 (fun _ => by omega) (fun hD' => ?_)
            have : 4 ≤ (g i).b := hb4.trans (hle_dn i hD'); omega
          have hsum_ge : 0 ≤ ∑ i ∈ Finset.univ.erase istar, (2 * atomI i + 1 * atomII i) :=
            Finset.sum_nonneg hge
          have htot : ∑ i : Fin m, (2 * atomI i + 1 * atomII i) =
              (2 * atomI istar + 1 * atomII istar) +
                ∑ i ∈ Finset.univ.erase istar, (2 * atomI i + 1 * atomII i) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ istar)).symm
          have hsplit : ∑ i : Fin m, (2 * atomI i + 1 * atomII i) =
              2 * (∑ i, atomI i) + 1 * (∑ i, atomII i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          omega

/-- Universal two-phase upper bound for connected vertex-weighted graphs: for every finite nonempty
connected simple graph `G` of order `n`, positive integer vertex weights `w` with
`maxWeight w <= W`,
and integer horizon `B` with `W <= B <= 2 W`, if `n <= 3 B - 2 W` and `4 n <= 10 B - 5 W`, then
`b_w(G) <= B`. -/
theorem two_phase_burning_upper_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v) {W B : ℕ} (hW : maxWeight w ≤ W)
    (hWB : W ≤ B) (hB2 : B ≤ 2 * W) (h1 : Fintype.card V ≤ 3 * B - 2 * W)
    (h2 : 4 * Fintype.card V ≤ 10 * B - 5 * W) :
    burningNumber G w ≤ B := by
  classical
  have hWpos : 0 < W := lt_of_lt_of_le (maxWeight_pos hw) hW
  by_cases hn2 : Fintype.card V ≤ 2
  · by_cases hBW : B = W
    · exact (burningNumber_pos_and_le_card G hw).2.trans (by omega)
    · obtain ⟨T, hTG, hT⟩ := exists_spanning_tree hG
      refine (burningNumber_mono_graph_weight hTG hw (fun _ => hWpos)
        (fun v => (le_maxWeight w v).trans hW)).trans ?_
      rw [burningNumber_le_iff_const_cover T hWpos (by omega)]
      let u₀ : V := Classical.arbitrary V
      refine ⟨fun _ => u₀, fun v => ⟨⟨0, by omega⟩, ?_⟩⟩
      have hrad : 1 ≤ (B - 1 - 0) / W := by rw [Nat.le_div_iff_mul_le hWpos]; omega
      by_cases huv : u₀ = v
      · exact huv ▸ ⟨.nil, by simp⟩
      · obtain ⟨p⟩ := hT.1 u₀ v
        have hp := p.bypass_isPath
        have hlen : p.bypass.length ≤ 1 := by
          have := hp.length_lt; omega
        exact ⟨p.bypass, hlen.trans hrad⟩
  · obtain ⟨T, hTG, hT⟩ := exists_spanning_tree hG
    refine (burningNumber_mono_graph_weight hTG hw (fun _ => hWpos)
      (fun v => (le_maxWeight w v).trans hW)).trans ?_
    obtain ⟨L, hpw, hcov⟩ := tree_starAtom_partition (Fintype.card V) T hT rfl (by omega)
    obtain ⟨S, hSc, hdom⟩ := atoms_partial_domination L hpw hcov hWpos hWB hB2 h1 h2
    rw [burningNumber_le_iff_const_cover T hWpos (by omega)]
    let Cov := Finset.univ.filter fun v : V => ∃ u ∈ S, u = v ∨ T.Adj u v
    let Unc := Finset.univ \ Cov
    have hUnc : Unc.card ≤ W := by
      have hca : Unc.card + Cov.card = Fintype.card V := by
        simpa [Unc] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Cov)
      have : Fintype.card V ≤ Cov.card + W := hdom
      omega
    let L₁ := S.toList
    let L₂ := Unc.toList
    let d : V := Classical.arbitrary V
    let x : Fin B → V := fun i =>
      if hi1 : i.1 < B - W then
        if h : i.1 < L₁.length then L₁[i.1] else d
      else
        if h : i.1 - (B - W) < L₂.length then L₂[i.1 - (B - W)] else d
    refine ⟨x, fun v => ?_⟩
    by_cases hv : v ∈ Cov
    · obtain ⟨_, u, hu, huv⟩ := Finset.mem_filter.mp hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hu)
      have hidx1 : idx < B - W := lt_of_lt_of_le hidx (by simpa [L₁] using hSc)
      refine ⟨⟨idx, by omega⟩, ?_⟩
      have hx : x ⟨idx, by omega⟩ = L₁[idx] := by
        dsimp only [x]; rw [dif_pos hidx1, dif_pos hidx]
      rw [hx]
      have hrad : 1 ≤ (B - 1 - idx) / W := by rw [Nat.le_div_iff_mul_le hWpos]; omega
      exact (inGraphBall_one_iff T L₁[idx] v).mpr huv |> fun ⟨p, hp⟩ => ⟨p, hp.trans hrad⟩
    · have hvu : v ∈ Unc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hvu)
      have hidxW : idx < W := lt_of_lt_of_le hidx (by simpa [L₂] using hUnc)
      refine ⟨⟨B - W + idx, by omega⟩, ?_⟩
      have hx : x ⟨B - W + idx, by omega⟩ = L₂[idx] := by
        dsimp only [x]; rw [dif_neg (show ¬ B - W + idx < B - W by omega)]
        have hidx' : B - W + idx - (B - W) < L₂.length := by
          simpa only [Nat.add_sub_cancel_left] using hidx
        rw [dif_pos hidx']; congr 1; omega
      rw [hx]; exact ⟨.nil, by simp⟩

/-- Sharp `15 / 4` threshold for completion in `2 w_max` rounds: every finite nonempty connected
vertex-weighted graph `G` of order `n` satisfying `4 n <= 15 w_max` obeys `b_w(G) <= 2 w_max`
(matching `G_{3 m + 1}`, which has `4 n_m = 15 W_m + 5` and `b_{W_m}(G_{3 m + 1}) = 2 W_m + 1`). -/
theorem burningNumber_le_two_mul_maxWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (hn : 4 * Fintype.card V ≤ 15 * maxWeight w) :
    burningNumber G w ≤ 2 * maxWeight w :=
  two_phase_burning_upper_bound G hG w hw le_rfl (by omega) le_rfl (by omega) (by omega)

/-- Exact asymptotic sharpness of `4 / sqrt 15` across the two-phase regime `4 n <= 15 w_max`:
every finite nonempty connected vertex-weighted graph in this regime satisfies
`b_w(G) < (4 / sqrt 15) * sqrt(n * w_max) + 1`. -/
theorem two_phase_ratio_upper_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (hn : 4 * Fintype.card V ≤ 15 * maxWeight w) :
    (burningNumber G w : ℝ) <
      (4 / Real.sqrt 15) * Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ)) + 1 := by
  set n := Fintype.card V
  set W := maxWeight w
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hW_pos : 1 ≤ W := maxWeight_pos hw
  have h15_pos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have h15_sq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hprod_nn : (0 : ℝ) ≤ (n : ℝ) * (W : ℝ) := by positivity
  by_cases hnW : n ≤ W
  · have hbn : (burningNumber G w : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast (burningNumber_pos_and_le_card G hw).2
    have hn_le : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * (W : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (n : ℝ) ≤ (W : ℝ) := by exact_mod_cast hnW
      nlinarith
    have hgt : (1 : ℝ) < 4 / Real.sqrt 15 := (one_lt_div h15_pos).mpr
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
    have hsr_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) * (W : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  · let B₁ := (n + 2 * W + 2) / 3
    let B₂ := (4 * n + 5 * W + 9) / 10
    let B := max B₁ B₂
    have hbn : burningNumber G w ≤ B :=
      two_phase_burning_upper_bound G hG w hw le_rfl (by omega) (by omega) (by omega) (by omega)
    have hbn_r : (burningNumber G w : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbn
    have htarget : (0 : ℝ) ≤ (4 / Real.sqrt 15) * Real.sqrt ((n : ℝ) * (W : ℝ)) := by positivity
    rcases le_total B₂ B₁ with hcase | hcase
    · have hBeq : B = B₁ := max_eq_left hcase
      have hBlt : (B : ℝ) < ((n : ℝ) + 2 * (W : ℝ)) / 3 + 1 := by
        have : 3 * B₁ ≤ n + 2 * W + 2 := by omega
        have hr : 3 * (B₁ : ℝ) ≤ (n : ℝ) + 2 * (W : ℝ) + 2 := by exact_mod_cast this
        rw [hBeq]; linarith
      have hle_sr : ((n : ℝ) + 2 * (W : ℝ)) / 3 ≤ Real.sqrt ((n : ℝ) * (W : ℝ)) := by
        refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_
        have hsq : ((n : ℝ) + 2 * (W : ℝ)) ^ 2 ≤ (3 * Real.sqrt ((n : ℝ) * (W : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hprod_nn]
          have h1' : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
          have h2' : (n : ℝ) ≤ 4 * (W : ℝ) := by exact_mod_cast (show n ≤ 4 * W by omega)
          nlinarith
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * (W : ℝ))]
      have hgt : (1 : ℝ) ≤ 4 / Real.sqrt 15 := le_of_lt ((one_lt_div h15_pos).mpr
        ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * (W : ℝ))]
    · have hBeq : B = B₂ := max_eq_right hcase
      have hBlt : (B : ℝ) < (4 * (n : ℝ) + 5 * (W : ℝ)) / 10 + 1 := by
        have : 10 * B₂ ≤ 4 * n + 5 * W + 9 := by omega
        have hr : 10 * (B₂ : ℝ) ≤ 4 * (n : ℝ) + 5 * (W : ℝ) + 9 := by exact_mod_cast this
        rw [hBeq]; linarith
      have hle_sr : (4 * (n : ℝ) + 5 * (W : ℝ)) / 10 ≤
          (4 / Real.sqrt 15) * Real.sqrt ((n : ℝ) * (W : ℝ)) := by
        have hsq : (Real.sqrt 15 * (4 * (n : ℝ) + 5 * (W : ℝ))) ^ 2 ≤
            (40 * Real.sqrt ((n : ℝ) * (W : ℝ))) ^ 2 := by
          rw [mul_pow, h15_sq, mul_pow, Real.sq_sqrt hprod_nn]
          have h1' : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
          have h2' : 4 * (n : ℝ) ≤ 15 * (W : ℝ) := by exact_mod_cast hn
          nlinarith
        have hmul : Real.sqrt 15 * (4 * (n : ℝ) + 5 * (W : ℝ)) ≤
            40 * Real.sqrt ((n : ℝ) * (W : ℝ)) := by
          nlinarith [Real.sqrt_nonneg ((n : ℝ) * (W : ℝ))]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10), div_mul_eq_mul_div,
          div_mul_eq_mul_div, le_div_iff₀ h15_pos]
        linarith
      linarith

/-- Affirmative sub-critical regime of Conjecture 3.3: every finite nonempty connected
vertex-weighted graph `G` of order `n` satisfying `n <= ((15 + 5 * sqrt 5) / 8) * w_max` satisfies
`b_w(G) <= ceil(sqrt(n * w_max))`. -/
theorem burningNumber_le_ceil_sqrt_of_subcritical {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (hsub : (Fintype.card V : ℝ) ≤ ((15 + 5 * Real.sqrt 5) / 8) * (maxWeight w : ℝ)) :
    burningNumber G w ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ))⌉₊ := by
  set n := Fintype.card V
  set W := maxWeight w
  set B := ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊
  have hWpos : 1 ≤ W := maxWeight_pos hw
  have hBsq : n * W ≤ B ^ 2 := mul_le_sq_ceil_sqrt n W
  by_cases hnW : n ≤ W
  · refine (burningNumber_pos_and_le_card G hw).2.trans ?_
    have : n ^ 2 ≤ B ^ 2 := by nlinarith
    nlinarith
  · have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5lt : Real.sqrt 5 < 17 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hn4 : n < 4 * W := by
      have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
      have : (n : ℝ) < 4 * (W : ℝ) := by nlinarith
      exact_mod_cast this
    have hquad : 16 * n ^ 2 + 25 * W ^ 2 ≤ 60 * n * W := by
      have h1 : (8 * (n : ℝ) - 15 * (W : ℝ)) ≤ 5 * Real.sqrt 5 * (W : ℝ) := by linarith
      have h2 : -(5 * Real.sqrt 5 * (W : ℝ)) ≤ 8 * (n : ℝ) - 15 * (W : ℝ) := by
        have hWn : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
        have h5gt : (2 : ℝ) < Real.sqrt 5 := by
          rw [lt_iff_not_ge]; intro h
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg 5]) h; nlinarith [h5sq]
        have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
        nlinarith
      have h3 : (8 * (n : ℝ) - 15 * (W : ℝ)) ^ 2 ≤ (5 * Real.sqrt 5 * (W : ℝ)) ^ 2 := by
        nlinarith
      have h4 : 16 * (n : ℝ) ^ 2 + 25 * (W : ℝ) ^ 2 ≤ 60 * (n : ℝ) * (W : ℝ) := by
        nlinarith [h5sq]
      exact_mod_cast h4
    have hWB : W ≤ B := by nlinarith
    have hB2 : B ≤ 2 * W := (ceil_sqrt_mul_le_iff n W (2 * W)).mpr (by nlinarith)
    have h1 : (n + 2 * W) ^ 2 ≤ (3 * B) ^ 2 := by nlinarith
    have h2 : (4 * n + 5 * W) ^ 2 ≤ (10 * B) ^ 2 := by nlinarith
    have h1' : n + 2 * W ≤ 3 * B := by nlinarith
    have h2' : 4 * n + 5 * W ≤ 10 * B := by nlinarith
    exact two_phase_burning_upper_bound G hG w hw le_rfl hWB hB2 (by omega) (by omega)

/-- Sharpness of the critical phase-transition threshold `(15 + 5 * sqrt 5) / 8`: for every real
ratio `lam` in the open interval `((15 + 5 * sqrt 5) / 8, 4)` and every `eps > 0`, there exist
`k >= 1` and `W >= 5` with `|5 k / W - lam| < eps` such that `G_k` with uniform weight `W` violates
Conjecture 3.3. -/
theorem exists_chainTree_counterexample_near_ratio (lam eps : ℝ)
    (hlow : (15 + 5 * Real.sqrt 5) / 8 < lam) (hhigh : lam < 4) (heps : 0 < eps) :
    ∃ k W : ℕ, 1 ≤ k ∧ 5 ≤ W ∧ |((5 * k : ℕ) : ℝ) / (W : ℝ) - lam| < eps ∧
      ⌈Real.sqrt (((5 * k : ℕ) : ℝ) * (W : ℝ))⌉₊ < burningNumber (chainTree k) (fun _ => W) := by
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlam3 : 3 < lam := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [lt_iff_not_ge]; intro h
      have := sq_le_sq' (by linarith) h; nlinarith [h5sq]
    linarith
  have hgap : 0 < 4 * lam + 5 - 10 * Real.sqrt lam := by
    have hq : 0 < 16 * lam ^ 2 - 60 * lam + 25 := by
      have h1 : 5 * Real.sqrt 5 < 8 * lam - 15 := by linarith
      nlinarith [h5sq]
    have hsq : (10 * Real.sqrt lam) ^ 2 < (4 * lam + 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg lam]
  set δ : ℝ := (4 * lam + 5 - 10 * Real.sqrt lam) / 5
  have hδ : 0 < δ := by positivity
  let bound : ℝ := max 5 (max (6 / eps) (max (6 / (4 - lam)) (30 / δ)))
  obtain ⟨W, hW_gt⟩ := exists_nat_gt bound
  have hW5 : 5 ≤ W := by
    have : (5 : ℝ) < (W : ℝ) := lt_of_le_of_lt (le_max_left _ _) hW_gt
    exact_mod_cast this.le
  have hWr : (0 : ℝ) < (W : ℝ) := by positivity
  let k : ℕ := ⌊lam * (W : ℝ) / 5⌋₊
  have hk_le : 5 * (k : ℝ) ≤ lam * (W : ℝ) := by
    have := Nat.floor_le (show (0 : ℝ) ≤ lam * (W : ℝ) / 5 by positivity); linarith
  have hk_gt : lam * (W : ℝ) - 5 < 5 * (k : ℝ) := by
    have := Nat.lt_floor_add_one (lam * (W : ℝ) / 5); linarith
  have hW5r : (5 : ℝ) < (W : ℝ) := lt_of_le_of_lt (le_max_left _ _) hW_gt
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < 5 * (k : ℝ) := by nlinarith
    have : (0 : ℝ) < (k : ℝ) := by linarith
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hW_eps : 6 / eps < (W : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hW_gt
  have hW_del : 30 / δ < (W : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      hW_gt
  have heps_ok : |((5 * k : ℕ) : ℝ) / (W : ℝ) - lam| < eps := by
    have hcast : ((5 * k : ℕ) : ℝ) = 5 * (k : ℝ) := by push_cast; ring
    rw [hcast, abs_lt]
    have h6 : (6 : ℝ) < (W : ℝ) * eps := (div_lt_iff₀ heps).mp hW_eps
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hWr]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hWr]; linarith
  set B := ⌈Real.sqrt (((5 * k : ℕ) : ℝ) * (W : ℝ))⌉₊
  have h5k_le_4W : 5 * k ≤ 4 * W := by
    have : 5 * (k : ℝ) < 4 * (W : ℝ) := by nlinarith
    exact_mod_cast this.le
  have h5k_gt_W : W < 5 * k := by
    have : (W : ℝ) < 5 * (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hWB : W ≤ B := by
    have : 5 * k * W ≤ B ^ 2 := mul_le_sq_ceil_sqrt (5 * k) W
    nlinarith
  have hB2 : B ≤ 2 * W := (ceil_sqrt_mul_le_iff (5 * k) W (2 * W)).mpr (by nlinarith)
  have hsmall : 2 * B < 4 * k + W := by
    have hsr_le : Real.sqrt (((5 * k : ℕ) : ℝ) * (W : ℝ)) ≤ Real.sqrt lam * (W : ℝ) := by
      have hcast : ((5 * k : ℕ) : ℝ) = 5 * (k : ℝ) := by push_cast; ring
      have hlm : 0 ≤ lam := by linarith
      calc Real.sqrt (((5 * k : ℕ) : ℝ) * (W : ℝ))
          ≤ Real.sqrt (lam * (W : ℝ) ^ 2) := Real.sqrt_le_sqrt (by rw [hcast]; nlinarith)
        _ = Real.sqrt lam * (W : ℝ) := by rw [Real.sqrt_mul hlm, Real.sqrt_sq hWr.le]
    have hB_lt : (B : ℝ) < Real.sqrt lam * (W : ℝ) + 1 :=
      lt_of_lt_of_le (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)) (by linarith)
    have h30 : (30 : ℝ) < (W : ℝ) * δ := (div_lt_iff₀ hδ).mp hW_del
    have hreal : 2 * (B : ℝ) < 4 * (k : ℝ) + (W : ℝ) := by
      have : 5 * δ * (W : ℝ) = (4 * lam + 5 - 10 * Real.sqrt lam) * (W : ℝ) := by
        dsimp [δ]; ring
      nlinarith
    exact_mod_cast hreal
  exact ⟨k, W, hk1, hW5, heps_ok,
    Nat.lt_of_succ_le (chainTree_lower_bound hk1 (by omega) hWB hB2 hsmall)⟩

/-! ### Section 4. Affirmative resolution of the Section 5 weighted spider problem -/

/-- A generalized spider is a finite tree with at most one vertex of degree at least `3`
(simultaneously encompassing paths and strict spiders). -/
def IsGeneralizedSpider {V : Type*} [Fintype V] (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ {v : V | 3 ≤ (T.neighborSet v).ncard}.ncard ≤ 1

/-- A strict spider, as in Section 5 of Abdoli Masinan, Ataiy, Mehrabiun, and Rahmani
(`arXiv:2612.02839v1`), is a finite tree with exactly one vertex of degree at least `3`. -/
def IsSpider {V : Type*} [Fintype V] (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ {v : V | 3 ≤ (T.neighborSet v).ncard}.ncard = 1

/-- The uniform-weight path-covering capacity
`cap_W(B) = sum_{r = 0}^{B - 1} (2 * floor(r / W) + 1)`
of Appendix B (equation (3)) of `arXiv:2612.02839v1`. -/
def pathCapacity (W B : ℕ) : ℕ :=
  ∑ r ∈ Finset.range B, (2 * (r / W) + 1)

private lemma pathCapacity_succ (W B : ℕ) :
    pathCapacity W (B + 1) = pathCapacity W B + (2 * (B / W) + 1) :=
  Finset.sum_range_succ _ B

private lemma pathCapacity_closed_form {W : ℕ} (hW : 1 ≤ W) :
    ∀ q s : ℕ, s ≤ W → pathCapacity W (q * W + s) = W * q ^ 2 + s * (2 * q + 1)
  | 0, s, hs => by
    induction s with
    | zero => simp [pathCapacity]
    | succ s ih =>
      have hlt : s < W := by omega
      simp only [Nat.zero_mul, Nat.zero_add] at *
      rw [pathCapacity_succ, ih (by omega), Nat.div_eq_of_lt hlt]; ring
  | q + 1, 0, _ => by
    have hprev := pathCapacity_closed_form hW q W le_rfl
    have heq : (q + 1) * W + 0 = q * W + W := by ring
    rw [heq, hprev]; ring
  | q + 1, s + 1, hs => by
    have hprev := pathCapacity_closed_form hW (q + 1) s (by omega)
    have hdiv : ((q + 1) * W + s) / W = q + 1 := by
      rw [Nat.mul_comm (q + 1) W, Nat.mul_add_div hW, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [show (q + 1) * W + (s + 1) = ((q + 1) * W + s) + 1 by omega,
      pathCapacity_succ, hprev, hdiv]; ring

private lemma sq_le_mul_pathCapacity {W : ℕ} (hW : 1 ≤ W) (B : ℕ) :
    B ^ 2 ≤ W * pathCapacity W B := by
  let q := B / W
  let s := B % W
  have hs : s ≤ W := (Nat.mod_lt B hW).le
  have hB : B = q * W + s := by dsimp [q, s]; rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hB, pathCapacity_closed_form hW q s hs]
  have hz : (W : ℤ) * ((W : ℤ) * (q : ℤ) ^ 2 + (s : ℤ) * (2 * (q : ℤ) + 1)) -
      ((q : ℤ) * (W : ℤ) + (s : ℤ)) ^ 2 = (s : ℤ) * ((W : ℤ) - (s : ℤ)) := by ring
  have hge : (0 : ℤ) ≤ (s : ℤ) * ((W : ℤ) - (s : ℤ)) := by
    have : (s : ℤ) ≤ (W : ℤ) := by exact_mod_cast hs
    nlinarith
  have hle : ((q * W + s) ^ 2 : ℤ) ≤
      (W : ℤ) * ((W : ℤ) * (q : ℤ) ^ 2 + (s : ℤ) * (2 * (q : ℤ) + 1)) := by linarith
  exact_mod_cast hle

private abbrev AbsSpider (d : ℕ) (len : Fin d → ℕ) : Type :=
  Unit ⊕ (Σ j : Fin d, Fin (len j))

private def absSpiderBall {d : ℕ} {len : Fin d → ℕ} (u : AbsSpider d len) (r : ℕ)
    (v : AbsSpider d len) : Prop :=
  match u, v with
  | .inl (), .inl () => True
  | .inl (), .inr ⟨_, b⟩ => b.1 + 1 ≤ r
  | .inr ⟨_, a⟩, .inl () => a.1 + 1 ≤ r
  | .inr ⟨j₁, a⟩, .inr ⟨j₂, b⟩ =>
    if j₁ = j₂ then (a.1 ≤ b.1 + r ∧ b.1 ≤ a.1 + r) else a.1 + b.1 + 2 ≤ r

private lemma spider_etop_arith {W q s nBig nTwo nOne nTop sumBig : ℕ}
    (hW : 1 ≤ W) (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsW : s ≤ W)
    (hsum : sumBig + (q + 2) * nTwo + (q + 1) * nOne ≤ W * q ^ 2 + s * (2 * q + 1) - 1)
    (hbig3 : (q + 3) * nBig ≤ sumBig)
    (hnot_spec : ¬ (W = 1 ∧ s = 1 ∧ nTwo = q))
    (htop_split : 4 ≤ q → q % 2 = 0 → nTop ≤ nBig ∧
      2 * q * nTop + (q + 3) * (nBig - nTop) ≤ sumBig) :
    let M : ℕ → ℕ := fun k => (s - 1) + (q - k) * W
    let eTop : ℕ := if 4 ≤ q ∧ q % 2 = 0 then nTop - M (q / 2) else 0
    eTop ≤ W ∧ nBig + nTwo + nOne + eTop ≤ M 0 ∧
      2 * nBig + 2 * nTwo + nOne + eTop ≤ 2 * M 1 + W := by
  intro M eTop
  set C := W * q ^ 2 + s * (2 * q + 1)
  have hCp : 1 ≤ C := by dsimp only [C]; nlinarith
  by_cases he0 : eTop = 0
  · rw [he0]; refine ⟨by omega, ?_, ?_⟩
    · have h1 : (q + 1) * (nBig + nTwo + nOne) ≤ C - 1 := by nlinarith
      have h2 : C ≤ (q + 1) * (M 0 + 1) := by
        have hM0 : M 0 + 1 = s + q * W := by dsimp only [M]; rw [Nat.sub_zero]; omega
        rw [hM0]; dsimp only [C]; nlinarith
      have hlt : (q + 1) * (nBig + nTwo + nOne) < (q + 1) * (M 0 + 1) := by omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp hlt)
    · have h1 : (q + 2) * (2 * nBig + 2 * nTwo + nOne) ≤ 2 * (C - 1) := by nlinarith
      have hid : (q + 2) * (2 * M 1 + W + 1) =
          2 * (C - 1) + 2 * (W - s) * (q - 1) + (W - 1) * q := by
        have hM1 : 2 * M 1 + W + 1 = 2 * s - 1 + (2 * q - 1) * W := by
          dsimp only [M]
          have : 2 * ((q - 1) * W) + W = (2 * q - 1) * W := by
            have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
            have hq2 : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := Nat.cast_sub (by omega)
            have hz : ((2 * ((q - 1) * W) + W : ℕ) : ℤ) = (((2 * q - 1) * W : ℕ) : ℤ) := by
              push_cast; rw [hq1, hq2]; ring
            exact_mod_cast hz
          omega
        rw [hM1]
        have hz : (((q + 2) * (2 * s - 1 + (2 * q - 1) * W) : ℕ) : ℤ) =
            ((2 * (C - 1) + 2 * (W - s) * (q - 1) + (W - 1) * q : ℕ) : ℤ) := by
          have hc1 := Nat.cast_sub (R := ℤ) (show 1 ≤ 2 * s by omega)
          have hc2 := Nat.cast_sub (R := ℤ) (show 1 ≤ 2 * q by omega)
          have hc3 := Nat.cast_sub (R := ℤ) hCp
          have hc4 := Nat.cast_sub (R := ℤ) hsW
          have hc5 := Nat.cast_sub (R := ℤ) (show 1 ≤ q by omega)
          have hc6 := Nat.cast_sub (R := ℤ) hW
          push_cast; rw [hc1, hc2, hc3, hc4, hc5, hc6]
          dsimp only [C]; push_cast; ring
        exact_mod_cast hz
      by_cases hWs1 : W = 1 ∧ s = 1
      · obtain ⟨rfl, rfl⟩ := hWs1
        have hCeq : C - 1 = q * (q + 2) := by
          have : C = q * (q + 2) + 1 := by dsimp only [C]; ring
          omega
        have hM1eq : 2 * M 1 + 1 + 1 = 2 * q := by
          dsimp only [M]; simp only [mul_one]; omega
        by_cases hstrict : (q + 2) * (2 * nBig + 2 * nTwo + nOne) < 2 * (C - 1)
        · have hlt : (q + 2) * (2 * nBig + 2 * nTwo + nOne) <
              (q + 2) * (2 * M 1 + 1 + 1) := by nlinarith
          exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp hlt)
        · exfalso; exact hnot_spec ⟨rfl, rfl, by nlinarith⟩
      · have hpos_ex : 0 < 2 * (W - s) * (q - 1) + (W - 1) * q := by
          rcases eq_or_lt_of_le hW with rfl | hW2
          · omega
          · have : 1 * q ≤ (W - 1) * q := Nat.mul_le_mul_right q (by omega)
            omega
        have hlt : (q + 2) * (2 * nBig + 2 * nTwo + nOne) <
            (q + 2) * (2 * M 1 + W + 1) := by omega
        exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp hlt)
  · have hcond : 4 ≤ q ∧ q % 2 = 0 := by by_contra h; exact he0 (if_neg h)
    obtain ⟨htop_le, htop_sum⟩ := htop_split hcond.1 hcond.2
    let k := q / 2
    have hq_eq : q = 2 * k := by omega
    have hk2 : 2 ≤ k := by omega
    have he_eq : nTop = M k + eTop := by
      dsimp only [eTop, k] at he0 ⊢; rw [if_pos hcond] at he0 ⊢; omega
    have he_pos : 1 ≤ eTop := by omega
    set n3p := nBig - nTop
    have hFb_split : nBig = nTop + n3p := by omega
    have hC_id : C - 1 = 4 * k * (M k + 1) + (s - 1) := by
      have hMk : M k + 1 = s + k * W := by
        dsimp only [M]; rw [show q - k = k by omega]; omega
      have hC' : C = 4 * k * (M k + 1) + s := by rw [hMk]; dsimp only [C]; rw [hq_eq]; ring
      omega
    have hrem_ineq : 4 * k * (M k + eTop) + (2 * k + 3) * n3p +
        (2 * k + 2) * nTwo + (2 * k + 1) * nOne ≤ C - 1 := by
      have ht1 : 2 * q * nTop = 4 * k * (M k + eTop) := by rw [hq_eq, he_eq]; ring
      have ht2 : (q + 3) * n3p = (2 * k + 3) * n3p := by congr 1; omega
      have ht3 : (q + 2) * nTwo = (2 * k + 2) * nTwo := by congr 1; omega
      have ht4 : (q + 1) * nOne = (2 * k + 1) * nOne := by congr 1; omega
      omega
    have h4ke : 4 * k * (eTop - 1) ≤ s - 1 := by
      have : 4 * k * (M k + eTop) = 4 * k * (M k + 1) + 4 * k * (eTop - 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have heW : eTop ≤ W := by
      have : 4 * (eTop - 1) ≤ 4 * k * (eTop - 1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have hrem2 : (2 * k + 3) * n3p + (2 * k + 2) * nTwo + (2 * k + 1) * nOne +
        4 * k * (eTop - 1) ≤ s - 1 := by
      have : 4 * k * (M k + eTop) = 4 * k * (M k + 1) + 4 * k * (eTop - 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have h8e : 8 * (eTop - 1) ≤ 4 * k * (eTop - 1) := by
      have : 8 = 4 * 2 := rfl
      rw [this, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hk2)
    have hM0_diff : M 0 = M k + k * W := by
      dsimp only [M]; rw [hq_eq, Nat.sub_zero, show 2 * k - k = k by omega]; ring
    have hM1_diff : 2 * M 1 + W = 2 * M k + (2 * k - 1) * W := by
      dsimp only [M]; rw [hq_eq, show 2 * k - k = k by omega]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk2
      rw [ht, show 2 * (2 + t) - 1 = 3 + 2 * t by omega]; ring
    refine ⟨heW, ?_, ?_⟩
    · suffices h : n3p + nTwo + nOne + 2 * eTop ≤ k * W by omega
      have hmul : (2 * k + 1) * (n3p + nTwo + nOne + 2 * eTop) <
          (2 * k + 1) * (k * W + 1) := by
        have h1' : (2 * k + 1) * (n3p + nTwo + nOne) + 4 * k * (eTop - 1) ≤ s - 1 := by
          have ha : (2 * k + 1) * (n3p + nTwo + nOne) ≤
              (2 * k + 3) * n3p + (2 * k + 2) * nTwo + (2 * k + 1) * nOne := by
            have : (2 * k + 1) * (n3p + nTwo + nOne) =
                (2 * k + 1) * n3p + (2 * k + 1) * nTwo + (2 * k + 1) * nOne := by ring
            have h3a : (2 * k + 1) * n3p ≤ (2 * k + 3) * n3p :=
              Nat.mul_le_mul_right _ (by omega)
            have h2a : (2 * k + 1) * nTwo ≤ (2 * k + 2) * nTwo :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have h2' : (2 * k + 1) * (n3p + nTwo + nOne + 2 * eTop) ≤
            (s - 1) + 4 * k + 2 * eTop := by
          have : (2 * k + 1) * (n3p + nTwo + nOne + 2 * eTop) =
              (2 * k + 1) * (n3p + nTwo + nOne) +
                (4 * k * (eTop - 1) + 4 * k + 2 * eTop) := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le he_pos
            rw [he, show 1 + e - 1 = e by omega]; ring
          omega
        have hrhs : (2 * k + 1) * (k * W + 1) = 2 * k * (k * W) + k * W + 2 * k + 1 := by ring
        have hkW : 2 * W ≤ k * W := Nat.mul_le_mul_right W hk2
        rcases eq_or_lt_of_le hW with rfl | hW2
        · have hkk : 4 * k ≤ 2 * k * (k * 1) := by
            rw [Nat.mul_one, show 4 * k = 2 * k * 2 by ring]
            exact Nat.mul_le_mul_left (2 * k) hk2
          omega
        · have h4k : 8 * k ≤ 2 * k * (k * W) := by
            have : 4 ≤ k * W := le_trans (by omega : 4 ≤ 2 * W) hkW
            have h' := Nat.mul_le_mul_left (2 * k) this
            have : 2 * k * 4 = 8 * k := by ring
            omega
          omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp hmul)
    · suffices h : 2 * n3p + 2 * nTwo + nOne + 3 * eTop ≤ (2 * k - 1) * W by omega
      have hmul : (2 * k + 2) * (2 * n3p + 2 * nTwo + nOne + 3 * eTop) <
          (2 * k + 2) * ((2 * k - 1) * W + 1) := by
        have h1' : (2 * k + 2) * (2 * n3p + 2 * nTwo + nOne) + 8 * k * (eTop - 1) ≤
            2 * (s - 1) := by
          have ha : (2 * k + 2) * (2 * n3p + 2 * nTwo + nOne) ≤
              2 * ((2 * k + 3) * n3p + (2 * k + 2) * nTwo + (2 * k + 1) * nOne) := by
            have hL : (2 * k + 2) * (2 * n3p + 2 * nTwo + nOne) =
                (4 * k + 4) * n3p + (4 * k + 4) * nTwo + (2 * k + 2) * nOne := by ring
            have hR : 2 * ((2 * k + 3) * n3p + (2 * k + 2) * nTwo + (2 * k + 1) * nOne) =
                (4 * k + 6) * n3p + (4 * k + 4) * nTwo + (4 * k + 2) * nOne := by ring
            have ha1 : (4 * k + 4) * n3p ≤ (4 * k + 6) * n3p :=
              Nat.mul_le_mul_right _ (by omega)
            have ha3 : (2 * k + 2) * nOne ≤ (4 * k + 2) * nOne :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have hb : 8 * k * (eTop - 1) = 2 * (4 * k * (eTop - 1)) := by ring
          omega
        have hsplit : (2 * k + 2) * (2 * n3p + 2 * nTwo + nOne + 3 * eTop) =
            (2 * k + 2) * (2 * n3p + 2 * nTwo + nOne) + (6 * k * eTop + 6 * eTop) := by ring
        have h2k1W : 3 * W ≤ (2 * k - 1) * W := Nat.mul_le_mul_right W (by omega)
        have hrhs : (2 * k + 2) * ((2 * k - 1) * W + 1) =
            2 * k * ((2 * k - 1) * W) + 2 * ((2 * k - 1) * W) + 2 * k + 2 := by ring
        by_cases hk_eq2 : k = 2
        · rw [hk_eq2] at h1' hsplit h8e hrhs ⊢
          have h3w : (2 * 2 - 1) * W = 3 * W := by ring
          rw [h3w] at hrhs ⊢; omega
        · have hk3 : 3 ≤ k := by omega
          have hke : 6 * k * eTop + 6 * eTop ≤ 8 * k * (eTop - 1) + 8 * k := by
            have : 6 * eTop ≤ 2 * k * eTop := Nat.mul_le_mul_right eTop (by omega)
            have : 8 * k * (eTop - 1) + 8 * k = 8 * k * eTop := by
              obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le he_pos
              rw [he, show 1 + e - 1 = e by omega]; ring
            have : 6 * k * eTop + 2 * k * eTop = 8 * k * eTop := by ring
            omega
          have h6k : 6 * k ≤ 2 * k * ((2 * k - 1) * W) := by
            have : 3 ≤ (2 * k - 1) * W := by omega
            have h' := Nat.mul_le_mul_left (2 * k) this
            omega
          omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp hmul)

private def spiderCenterSched {d : ℕ} (len : Fin d → ℕ) (hpos : ∀ j, 1 ≤ len j)
    (W q B' M1 p2 p1 : ℕ) (Lbig Ltwo Lone : List (Fin d)) (Lzero : List (AbsSpider d len))
    (hp2 : p2 ≤ Ltwo.length) (hp1 : p1 ≤ Lone.length) (i : Fin B') : AbsSpider d len :=
  if h1 : i.1 < Lbig.length then
    let j := Lbig[i.1]
    let r := (B' - 1 - i.1) / W
    if hj : q + min r (q - 1) < len j then .inr ⟨j, ⟨q + min r (q - 1), hj⟩⟩
    else .inr ⟨j, ⟨len j - 1, by have := hpos j; omega⟩⟩
  else if h2 : i.1 < Lbig.length + p2 then
    let j := Ltwo[i.1 - Lbig.length]'(by omega)
    .inr ⟨j, ⟨min (q + 1) (len j - 1), by have := hpos j; omega⟩⟩
  else if h3 : i.1 < Lbig.length + p2 + p1 then
    let j := Lone[i.1 - (Lbig.length + p2)]'(by omega)
    .inr ⟨j, ⟨min q (len j - 1), by have := hpos j; omega⟩⟩
  else if _ : i.1 < M1 then .inl ()
  else if h5 : i.1 - M1 < Lzero.length then Lzero[i.1 - M1]
  else .inl ()

private lemma spiderCenterSched_big {d : ℕ} {len : Fin d → ℕ} {hpos : ∀ j, 1 ≤ len j}
    {W q B' M1 p2 p1 : ℕ} {Lbig Ltwo Lone : List (Fin d)} {Lzero : List (AbsSpider d len)}
    {hp2 : p2 ≤ Ltwo.length} {hp1 : p1 ≤ Lone.length} {idx : ℕ} (hi : idx < B')
    (hidx : idx < Lbig.length) {j : Fin d} (hget : Lbig[idx] = j) :
    spiderCenterSched len hpos W q B' M1 p2 p1 Lbig Ltwo Lone Lzero hp2 hp1 ⟨idx, hi⟩ =
      (if hj : q + min ((B' - 1 - idx) / W) (q - 1) < len j then
        .inr ⟨j, ⟨q + min ((B' - 1 - idx) / W) (q - 1), hj⟩⟩
      else .inr ⟨j, ⟨len j - 1, by have := hpos j; omega⟩⟩) := by
  dsimp only [spiderCenterSched]; rw [dif_pos hidx]; cases hget; rfl

private lemma spiderCenterSched_two {d : ℕ} {len : Fin d → ℕ} {hpos : ∀ j, 1 ≤ len j}
    {W q B' M1 p2 p1 : ℕ} {Lbig Ltwo Lone : List (Fin d)} {Lzero : List (AbsSpider d len)}
    {hp2 : p2 ≤ Ltwo.length} {hp1 : p1 ≤ Lone.length} {idx : ℕ} (hlt : idx < p2)
    (hi : Lbig.length + idx < B') {j : Fin d} (hget : Ltwo[idx]'(lt_of_lt_of_le hlt hp2) = j)
    (hlen : len j = q + 2) :
    spiderCenterSched len hpos W q B' M1 p2 p1 Lbig Ltwo Lone Lzero hp2 hp1
      ⟨Lbig.length + idx, hi⟩ = .inr ⟨j, ⟨q + 1, by omega⟩⟩ := by
  dsimp only [spiderCenterSched]
  rw [dif_neg (by omega), dif_pos (by omega)]
  have hget' : Ltwo[Lbig.length + idx - Lbig.length]'(by omega) = j := by
    simpa only [Nat.add_sub_cancel_left] using hget
  have hfn : ∀ j' : Fin d, j' = j →
      (.inr ⟨j', ⟨min (q + 1) (len j' - 1), by have := hpos j'; omega⟩⟩ : AbsSpider d len) =
        .inr ⟨j, ⟨q + 1, by omega⟩⟩ := by
    rintro _ rfl
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
      (Fin.ext (show min (q + 1) (len _ - 1) = q + 1 by omega))))
  exact hfn _ hget'

private lemma spiderCenterSched_one {d : ℕ} {len : Fin d → ℕ} {hpos : ∀ j, 1 ≤ len j}
    {W q B' M1 p2 p1 : ℕ} {Lbig Ltwo Lone : List (Fin d)} {Lzero : List (AbsSpider d len)}
    {hp2 : p2 ≤ Ltwo.length} {hp1 : p1 ≤ Lone.length} {idx : ℕ} (hlt : idx < p1)
    (hi : Lbig.length + p2 + idx < B') {j : Fin d}
    (hget : Lone[idx]'(lt_of_lt_of_le hlt hp1) = j) (hlen : len j = q + 1) :
    spiderCenterSched len hpos W q B' M1 p2 p1 Lbig Ltwo Lone Lzero hp2 hp1
      ⟨Lbig.length + p2 + idx, hi⟩ = .inr ⟨j, ⟨q, by omega⟩⟩ := by
  dsimp only [spiderCenterSched]
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have hget' : Lone[Lbig.length + p2 + idx - (Lbig.length + p2)]'(by omega) = j := by
    simpa only [Nat.add_sub_cancel_left] using hget
  have hfn : ∀ j' : Fin d, j' = j →
      (.inr ⟨j', ⟨min q (len j' - 1), by have := hpos j'; omega⟩⟩ : AbsSpider d len) =
        .inr ⟨j, ⟨q, by omega⟩⟩ := by
    rintro _ rfl
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
      (Fin.ext (show min q (len _ - 1) = q by omega))))
  exact hfn _ hget'

private lemma spiderCenterSched_zero {d : ℕ} {len : Fin d → ℕ} {hpos : ∀ j, 1 ≤ len j}
    {W q B' M1 p2 p1 : ℕ} {Lbig Ltwo Lone : List (Fin d)} {Lzero : List (AbsSpider d len)}
    {hp2 : p2 ≤ Ltwo.length} {hp1 : p1 ≤ Lone.length} (hM1 : Lbig.length + p2 + p1 ≤ M1)
    {t : ℕ} (ht : t < Lzero.length) (hi : M1 + t < B') :
    spiderCenterSched len hpos W q B' M1 p2 p1 Lbig Ltwo Lone Lzero hp2 hp1 ⟨M1 + t, hi⟩ =
      Lzero[t] := by
  dsimp only [spiderCenterSched]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_pos (by omega)]
  congr 1; omega

private lemma spider_center_cover {W q s d : ℕ} (hW : 1 ≤ W) (hq : 2 ≤ q) (hs1 : 1 ≤ s)
    (hsW : s ≤ W) (len : Fin d → ℕ) (hpos : ∀ j, 1 ≤ len j) (hle2q : ∀ j, len j ≤ 2 * q)
    (hsum : ∑ j, len j ≤ W * q ^ 2 + s * (2 * q + 1) - 1)
    (hnot_spec : ¬ (W = 1 ∧ s = 1 ∧ (Finset.univ.filter fun j => len j = q + 2).card = q)) :
    let B' := q * W + s - 1
    ∃ x : Fin B' → AbsSpider d len,
      ∀ (j : Fin d) (b : Fin (len j)), q ≤ b.1 →
        ∃ i : Fin B', absSpiderBall (x i) ((B' - 1 - i.1) / W) (.inr ⟨j, b⟩) := by
  classical
  intro B'
  set C := W * q ^ 2 + s * (2 * q + 1)
  let f : Fin d → ℕ := fun j => len j - q
  have hf_le : ∀ j, f j ≤ q := fun j => by dsimp only [f]; have := hle2q j; omega
  let M : ℕ → ℕ := fun k => (s - 1) + (q - k) * W
  have hB'_eq : B' = M 0 := by dsimp [B', M]; omega
  have hrad_ge : ∀ (i : Fin B') (k : ℕ), k ≤ q - 1 → i.1 < M k →
      k ≤ (B' - 1 - i.1) / W := by
    intro i k hk hi
    rw [Nat.le_div_iff_mul_le hW]
    dsimp only [B', M] at hi ⊢
    have : k * W + (q - k) * W = q * W := by rw [← Nat.add_mul]; congr 1; omega
    omega
  let Fbig : Finset (Fin d) := Finset.univ.filter fun j => 3 ≤ f j
  let Ftwo : Finset (Fin d) := Finset.univ.filter fun j => f j = 2
  let Fone : Finset (Fin d) := Finset.univ.filter fun j => f j = 1
  have hsum_active : (∑ j ∈ Fbig, (q + f j)) + (q + 2) * Ftwo.card + (q + 1) * Fone.card ≤
      C - 1 := by
    have hd12 : Disjoint Fbig Ftwo := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd123 : Disjoint (Fbig ∪ Ftwo) Fone := Finset.disjoint_left.mpr fun j h12 h3 => by
      have hf1 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h | h <;>
        have := (Finset.mem_filter.mp h).2 <;> omega
    have hle : ∑ j ∈ (Fbig ∪ Ftwo) ∪ Fone, len j ≤ ∑ j, len j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_union hd123, Finset.sum_union hd12] at hle
    have hs1' : ∑ j ∈ Fbig, len j = ∑ j ∈ Fbig, (q + f j) :=
      Finset.sum_congr rfl fun j hj => by
        have hfj := (Finset.mem_filter.mp hj).2
        dsimp only [f] at hfj ⊢; omega
    have hs2' : ∑ j ∈ Ftwo, len j = (q + 2) * Ftwo.card := by
      calc ∑ j ∈ Ftwo, len j = ∑ _ ∈ Ftwo, (q + 2) :=
            Finset.sum_congr rfl fun j hj => by
              have hfj := (Finset.mem_filter.mp hj).2; dsimp only [f] at hfj ⊢; omega
        _ = (q + 2) * Ftwo.card := by simp [Nat.mul_comm]
    have hs3' : ∑ j ∈ Fone, len j = (q + 1) * Fone.card := by
      calc ∑ j ∈ Fone, len j = ∑ _ ∈ Fone, (q + 1) :=
            Finset.sum_congr rfl fun j hj => by
              have hfj := (Finset.mem_filter.mp hj).2; dsimp only [f] at hfj ⊢; omega
        _ = (q + 1) * Fone.card := by simp [Nat.mul_comm]
    omega
  have hak_le : ∀ k : ℕ, 2 ≤ k → 2 * k + 1 ≤ q →
      (Finset.univ.filter fun j => 2 * k ≤ f j).card ≤ M k := by
    intro k hk2 hkq
    set S := Finset.univ.filter fun j => 2 * k ≤ f j
    have h1 : (q + 2 * k) * S.card ≤ C - 1 := by
      have : (q + 2 * k) * S.card ≤ ∑ j ∈ S, len j := by
        calc (q + 2 * k) * S.card = ∑ _ ∈ S, (q + 2 * k) := by simp [Nat.mul_comm]
          _ ≤ ∑ j ∈ S, len j := Finset.sum_le_sum fun j hj => by
              have hfj := (Finset.mem_filter.mp hj).2; dsimp only [f] at hfj ⊢; omega
      exact this.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hsum)
    have h2 : C ≤ (q + 2 * k) * (M k + 1) := by
      have hMk : M k + 1 = s + (q - k) * W := by dsimp [M]; omega
      rw [hMk]
      have hqk : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
      have hdiff : ((q : ℤ) + 2 * (k : ℤ)) * ((s : ℤ) + ((q : ℤ) - (k : ℤ)) * (W : ℤ)) -
          ((W : ℤ) * (q : ℤ) ^ 2 + (s : ℤ) * (2 * (q : ℤ) + 1)) =
          ((k : ℤ) * (W : ℤ) - (s : ℤ)) * ((q : ℤ) - 2 * (k : ℤ)) - (s : ℤ) := by ring
      have hge : (0 : ℤ) ≤ ((k : ℤ) * (W : ℤ) - (s : ℤ)) * ((q : ℤ) - 2 * (k : ℤ)) - (s : ℤ) := by
        have hkW : (2 : ℤ) * (W : ℤ) ≤ (k : ℤ) * (W : ℤ) := by nlinarith
        have hpos1 : (0 : ℤ) ≤ (k : ℤ) * (W : ℤ) - (s : ℤ) := by linarith
        have hpos2 : (1 : ℤ) ≤ (q : ℤ) - 2 * (k : ℤ) := by omega
        nlinarith
      have hC_pos : 1 ≤ C := by dsimp [C]; nlinarith
      have hz : (C : ℤ) ≤
          ((q : ℤ) + 2 * (k : ℤ)) * ((s : ℤ) + ((q - k : ℕ) : ℤ) * (W : ℤ)) := by
        rw [hqk]; dsimp only [C]; push_cast; linarith
      exact_mod_cast hz
    have hC_pos : 1 ≤ C := by dsimp [C]; nlinarith
    have : (q + 2 * k) * S.card < (q + 2 * k) * (M k + 1) := by omega
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp this)
  have hn3_le : Fbig.card ≤ M 1 := by
    by_cases hq2 : q = 2
    · have : Fbig = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have := (Finset.mem_filter.mp hj).2; have := hf_le j; omega
      simp [this]
    · have hq3 : 3 ≤ q := by omega
      have h1 : (q + 3) * Fbig.card ≤ C - 1 := by
        have : (q + 3) * Fbig.card ≤ ∑ j ∈ Fbig, (q + f j) := by
          calc (q + 3) * Fbig.card = ∑ _ ∈ Fbig, (q + 3) := by simp [Nat.mul_comm]
            _ ≤ ∑ j ∈ Fbig, (q + f j) := Finset.sum_le_sum fun j hj => by
                have hfj := (Finset.mem_filter.mp hj).2; dsimp only [f] at hfj ⊢; omega
        omega
      have h2 : C + 1 ≤ (q + 3) * (M 1 + 1) := by
        have hM1 : M 1 + 1 = s + (q - 1) * W := by dsimp [M]; omega
        rw [hM1]
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
        have hz : (C : ℤ) + 1 ≤
            ((q : ℤ) + 3) * ((s : ℤ) + ((q - 1 : ℕ) : ℤ) * (W : ℤ)) := by
          rw [hq1]; dsimp only [C]; push_cast
          have hid : ((q : ℤ) + 3) * ((s : ℤ) + ((q : ℤ) - 1) * (W : ℤ)) -
              ((W : ℤ) * (q : ℤ) ^ 2 + (s : ℤ) * (2 * (q : ℤ) + 1)) =
              (W : ℤ) * ((q : ℤ) - 3) + ((W : ℤ) - (s : ℤ)) * (q : ℤ) + 2 * (s : ℤ) := by
            ring
          have : (0 : ℤ) ≤ (W : ℤ) * ((q : ℤ) - 3) := mul_nonneg (by omega) (by omega)
          have : (0 : ℤ) ≤ ((W : ℤ) - (s : ℤ)) * (q : ℤ) := mul_nonneg (by omega) (by omega)
          linarith
        exact_mod_cast hz
      have : (q + 3) * Fbig.card < (q + 3) * (M 1 + 1) := by omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega)).mp this)
  -- Sort Fbig in decreasing order of f
  let Lbig : List (Fin d) := Fbig.toList.mergeSort (fun a b => decide (f b ≤ f a))
  have hLb_nd : Lbig.Nodup :=
    (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr Fbig.nodup_toList
  have hLb_len : Lbig.length = Fbig.card := by simp [Lbig]
  have hLb_mem : ∀ j, j ∈ Lbig ↔ j ∈ Fbig := fun j =>
    List.mem_mergeSort.trans Finset.mem_toList
  have hLb_sorted : Lbig.Pairwise (fun a b => f b ≤ f a) := by
    have htot : ∀ a b : Fin d, (decide (f b ≤ f a) || decide (f a ≤ f b)) = true :=
      fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
    have htr : ∀ a b c : Fin d, decide (f b ≤ f a) = true → decide (f c ≤ f b) = true →
        decide (f c ≤ f a) = true := fun a b c h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1
    exact (List.pairwise_mergeSort htr htot _).imp (by simp)
  have hprefix_le : ∀ (idx : ℕ) (hidx : idx < Lbig.length) (m : ℕ), m ≤ f Lbig[idx] →
      idx + 1 ≤ (Finset.univ.filter fun j => m ≤ f j).card := by
    intro idx hidx m hm
    let P : Finset (Fin d) := (Finset.range (idx + 1)).attach.map
      ⟨fun a => Lbig[a.1]'(by have := Finset.mem_range.mp a.2; omega),
        fun a b h => Subtype.ext ((List.Nodup.getElem_inj_iff hLb_nd).mp h)⟩
    have hPsub : P ⊆ Finset.univ.filter fun j => m ≤ f j := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have ha : a.1 ≤ idx := by have := Finset.mem_range.mp a.2; omega
      rcases eq_or_lt_of_le ha with heq | hlt
      · change m ≤ f Lbig[a.1]
        have hEq : Lbig[a.1] = Lbig[idx] := by congr 1
        rwa [hEq]
      · exact hm.trans (List.pairwise_iff_getElem.mp hLb_sorted a.1 idx (by omega) hidx hlt)
    have hPc : P.card = idx + 1 := by simp [P]
    exact hPc ▸ Finset.card_le_card hPsub
  -- Excess top even-q fragments
  let Ftop : Finset (Fin d) := Finset.univ.filter fun j => f j = q
  let eTop : ℕ := if 4 ≤ q ∧ q % 2 = 0 then Ftop.card - M (q / 2) else 0
  have heTop_bounds : eTop ≤ W ∧ Fbig.card + Ftwo.card + Fone.card + eTop ≤ M 0 ∧
      2 * Fbig.card + 2 * Ftwo.card + Fone.card + eTop ≤ 2 * M 1 + W := by
    refine spider_etop_arith hW hq hs1 hsW hsum_active ?_ ?_ ?_
    · calc (q + 3) * Fbig.card = ∑ _ ∈ Fbig, (q + 3) := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ Fbig, (q + f j) := Finset.sum_le_sum fun j hj => by
            have hfj := (Finset.mem_filter.mp hj).2; dsimp only [f] at hfj ⊢; omega
    · rintro ⟨h1, h2, h3⟩; refine hnot_spec ⟨h1, h2, ?_⟩
      have heq : (Finset.univ.filter fun j => len j = q + 2) = Ftwo := by
        ext j; simp only [Ftwo, Finset.mem_filter, Finset.mem_univ, true_and, f]
        have := hpos j; omega
      rwa [← heq] at h3
    · intro _ _
      have hsub : Ftop ⊆ Fbig := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
      refine ⟨Finset.card_le_card hsub, ?_⟩
      have hsp : ∑ j ∈ Fbig, (q + f j) =
          (∑ j ∈ Ftop, (q + f j)) + ∑ j ∈ Fbig \ Ftop, (q + f j) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      have ht : ∑ j ∈ Ftop, (q + f j) = 2 * q * Ftop.card := by
        calc ∑ j ∈ Ftop, (q + f j) = ∑ _ ∈ Ftop, (2 * q) :=
              Finset.sum_congr rfl fun j hj => by
              have hfj := (Finset.mem_filter.mp hj).2; dsimp only [f] at hfj ⊢; omega
          _ = 2 * q * Ftop.card := by simp [Nat.mul_comm]
      have hr : (q + 3) * (Fbig.card - Ftop.card) ≤ ∑ j ∈ Fbig \ Ftop, (q + f j) := by
        rw [← Finset.card_sdiff_of_subset hsub]
        calc (q + 3) * (Fbig \ Ftop).card = ∑ _ ∈ Fbig \ Ftop, (q + 3) := by simp [Nat.mul_comm]
          _ ≤ ∑ j ∈ Fbig \ Ftop, (q + f j) := Finset.sum_le_sum fun j hj => by
              have hfj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
              dsimp only [f] at hfj ⊢; omega
      omega
  -- Assign balls explicitly!
  -- First Fbig.card balls (indices 0 .. Fbig.card - 1, all < M 1) go to Lbig[idx]
  have hbig_ball : ∀ (idx : ℕ) (hidx : idx < Lbig.length),
      let i : Fin B' := ⟨idx, by have := hn3_le; dsimp [M] at *; omega⟩
      let r := (B' - 1 - i.1) / W
      (f Lbig[idx] ≤ 2 * r + 1) ∨
        (4 ≤ q ∧ q % 2 = 0 ∧ M (q / 2) ≤ idx ∧ f Lbig[idx] = q ∧ 2 * r + 1 = q - 1) := by
    intro idx hidx i r
    let m := f Lbig[idx]
    have hm3 : 3 ≤ m := (Finset.mem_filter.mp ((hLb_mem _).mp (List.getElem_mem hidx))).2
    have hmq : m ≤ q := hf_le _
    by_cases hm_eq3 : m = 3
    · left
      have hr1 : 1 ≤ r := hrad_ge i 1 (by omega) (lt_of_lt_of_le hidx (by omega))
      omega
    · let k := m / 2
      have hk2 : 2 ≤ k := by omega
      have hmk : 2 * k ≤ m ∧ m ≤ 2 * k + 1 := by omega
      by_cases hkq : 2 * k + 1 ≤ q
      · left
        have hidx_lt : idx < M k :=
          Nat.lt_of_succ_le ((hprefix_le idx hidx (2 * k) hmk.1).trans (hak_le k hk2 hkq))
        have hrk : k ≤ r := hrad_ge i k (by omega) hidx_lt
        omega
      · have hq2k : q = 2 * k ∧ m = q := by omega
        by_cases hlt : idx < M (q / 2)
        · left
          have hrk : k ≤ r := hrad_ge i k (by omega) (by simpa [hq2k.1] using hlt)
          omega
        · have hidx_top : idx < Ftop.card := by
            have := hprefix_le idx hidx q (by omega)
            have heq : (Finset.univ.filter fun j => q ≤ f j) = Ftop := by
              ext j; simp only [Ftop, Finset.mem_filter, Finset.mem_univ, true_and]
              have hfl : f j ≤ q := hf_le j; dsimp only [f] at hfl ⊢; omega
            rw [heq] at this; omega
          have htop_le : Ftop.card ≤ M (k - 1) := by
            have : Ftop.card = M (q / 2) + eTop := by
              dsimp [eTop]; rw [if_pos ⟨by omega, by omega⟩]; omega
            have : M (k - 1) = M (q / 2) + W := by
              dsimp [M]; rw [show q / 2 = k by omega, show q - (k - 1) = (q - k) + 1 by omega]
              ring
            linarith [heTop_bounds.1]
          have hrk1 : k - 1 ≤ r := hrad_ge i (k - 1) (by omega) (lt_of_lt_of_le hidx_top htop_le)
          rcases eq_or_lt_of_le hrk1 with hr_eq | hr_gt
          · right; exact ⟨by omega, by omega, by omega, hq2k.2, by omega⟩
          · left; omega
  -- Remaining positive-radius balls: U_pos = M 1 - Fbig.card (each has radius r >= 1)
  -- Remaining zero-radius balls: W (indices M 1 .. M 0 - 1 = B' - 1), each has r ≥ 0
  let Upos := M 1 - Fbig.card
  let Ltwo := Ftwo.toList
  let Lone := Fone.toList
  let p2 := min Upos Ltwo.length
  let p1 := min (Upos - p2) Lone.length
  -- Build list of singletons needing radius-0 balls:
  let Ltips : List (AbsSpider d len) :=
    if hcond : 4 ≤ q ∧ q % 2 = 0 then
      (List.range eTop).attach.pmap
        (fun a _ =>
          if hlt : M (q / 2) + a.1 < Lbig.length then
            let j := Lbig[M (q / 2) + a.1]
            if hlen : 2 * q - 1 < len j then Sum.inr ⟨j, ⟨2 * q - 1, hlen⟩⟩ else Sum.inl ()
          else Sum.inl ())
        (fun _ _ => trivial)
    else []
  let Ltwo_rem : List (AbsSpider d len) :=
    (Ltwo.drop p2).flatMap fun j =>
      if h : q + 1 < len j then
        [Sum.inr ⟨j, ⟨q, by omega⟩⟩, Sum.inr ⟨j, ⟨q + 1, h⟩⟩]
      else []
  let Lone_rem : List (AbsSpider d len) :=
    (Lone.drop p1).map fun j =>
      if h : q < len j then Sum.inr ⟨j, ⟨q, h⟩⟩ else Sum.inl ()
  let Lzero : List (AbsSpider d len) := Ltips ++ Ltwo_rem ++ Lone_rem
  have hLzero_len : Lzero.length ≤ W := by
    have ht : Ltips.length ≤ eTop := by
      dsimp [Ltips]; split_ifs <;> simp
    have h2l : Ltwo_rem.length ≤ 2 * (Ftwo.card - p2) := by
      have : ∀ xs : List (Fin d),
          (xs.flatMap fun j => if h : q + 1 < len j then
            [Sum.inr ⟨j, ⟨q, by omega⟩⟩, Sum.inr ⟨j, ⟨q + 1, h⟩⟩] else
            ([] : List (AbsSpider d len))).length ≤ 2 * xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons a xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      exact (this _).trans (by simp [Ltwo])
    have h1l : Lone_rem.length = Fone.card - p1 := by simp [Lone_rem, Lone]
    simp only [Lzero, List.length_append]
    have hM0M1 : M 0 = M 1 + W := by
      dsimp only [M]; rw [show q - 0 = q from rfl, show q * W = (q - 1) * W + W by
        cases q with | zero => omega | succ q' => simp [Nat.add_mul]]; omega
    have hLtl : Ltwo.length = Ftwo.card := Finset.length_toList Ftwo
    have hLol : Lone.length = Fone.card := Finset.length_toList Fone
    have : p2 = min (M 1 - Fbig.card) Ltwo.length := rfl
    have : p1 = min (M 1 - Fbig.card - p2) Lone.length := rfl
    have := heTop_bounds.1; have := heTop_bounds.2.1; have := heTop_bounds.2.2
    omega
  let x : Fin B' → AbsSpider d len :=
    spiderCenterSched len hpos W q B' (M 1) p2 p1 Lbig Ltwo Lone Lzero
      (min_le_right _ _) (min_le_right _ _)
  have hM1_ge : Lbig.length + p2 + p1 ≤ M 1 := by
    have : p2 = min (M 1 - Fbig.card) Ltwo.length := rfl
    have : p1 = min (M 1 - Fbig.card - p2) Lone.length := rfl
    omega
  have hM0_eq : M 1 + W = B' := by
    rw [hB'_eq]; dsimp [M]
    cases q with | zero => omega | succ q' => simp [Nat.add_mul]; omega
  refine ⟨x, fun j b hbq => ?_⟩
  have hfj_pos : 1 ≤ f j := by dsimp only [f]; have := b.2; omega
  have hmem_zero : ∀ v ∈ Lzero, ∃ i : Fin B', absSpiderBall (x i) ((B' - 1 - i.1) / W) v := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have hi_lt : M 1 + t < B' := by omega
    refine ⟨⟨M 1 + t, hi_lt⟩, ?_⟩
    dsimp only [x]; rw [spiderCenterSched_zero hM1_ge ht hi_lt]
    cases h : Lzero[t] <;> simp [absSpiderBall]
  by_cases hfj1 : f j = 1
  · have hjF : j ∈ Lone :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj1⟩)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjF
    have hlen_j : len j = q + 1 := by dsimp only [f] at hfj1; omega
    have hb_val : b.1 = q := by have hb2 : b.1 < len j := b.2; omega
    have hb_eq : b = ⟨q, by omega⟩ := Fin.ext hb_val
    rw [hb_eq]
    by_cases hlt : idx < p1
    · have hpos_lt : Lbig.length + p2 + idx < B' := by omega
      refine ⟨⟨Lbig.length + p2 + idx, hpos_lt⟩, ?_⟩
      dsimp only [x]; rw [spiderCenterSched_one hlt hpos_lt hget hlen_j]; simp [absSpiderBall]
    · refine hmem_zero (.inr ⟨j, ⟨q, by omega⟩⟩) ?_
      refine List.mem_append_right _ (List.mem_map.mpr ⟨j, ?_, by rw [dif_pos (by omega)]⟩)
      exact List.mem_of_getElem (i := idx - p1)
        (h := by rw [List.length_drop]; have : idx < Lone.length := hidx; omega)
        (by rw [List.getElem_drop]; simpa [show p1 + (idx - p1) = idx by omega] using hget)
  · by_cases hfj2 : f j = 2
    · have hjF : j ∈ Ltwo :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj2⟩)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjF
      have hlen_j : len j = q + 2 := by dsimp only [f] at hfj2; omega
      by_cases hlt : idx < p2
      · have hpos_M1 : Lbig.length + idx < M 1 := by omega
        have hpos_lt : Lbig.length + idx < B' := by omega
        refine ⟨⟨Lbig.length + idx, hpos_lt⟩, ?_⟩
        have hr1 : 1 ≤ (B' - 1 - (Lbig.length + idx)) / W :=
          hrad_ge ⟨Lbig.length + idx, hpos_lt⟩ 1 (by omega) hpos_M1
        dsimp only [x]; rw [spiderCenterSched_two hlt hpos_lt hget hlen_j]
        dsimp only [absSpiderBall]; rw [if_pos rfl]
        have hb2 : b.1 < len j := b.2; omega
      · refine hmem_zero (.inr ⟨j, b⟩) ?_
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, ?_, ?_⟩))
        · exact List.mem_of_getElem (i := idx - p2)
            (h := by rw [List.length_drop]; have : idx < Ltwo.length := hidx; omega)
            (by rw [List.getElem_drop]
                simpa [show p2 + (idx - p2) = idx by omega] using hget)
        · rw [dif_pos (by omega)]
          have : b.1 = q ∨ b.1 = q + 1 := by have := b.2; omega
          rcases this with hb0 | hb1
          · simp only [List.mem_cons]; left; congr 1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hb0))
          · simp only [List.mem_cons]; right; left; congr 1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hb1))
    · have hfj3 : 3 ≤ f j := by omega
      have hjL : j ∈ Lbig := (hLb_mem j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj3⟩)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjL
      have hi_lt : idx < B' := by omega
      let r := (B' - 1 - idx) / W
      rcases hbig_ball idx hidx with hfull | ⟨hq4, hqev, hMk_le, hfq, hrcap⟩
      · refine ⟨⟨idx, hi_lt⟩, ?_⟩
        have hx_case : (∃ c : Fin (len j), x ⟨idx, hi_lt⟩ = .inr ⟨j, c⟩ ∧
            c.1 ≤ b.1 + r ∧ b.1 ≤ c.1 + r) := by
          dsimp only [x]; rw [spiderCenterSched_big hi_lt hidx hget]
          have hfj_full : f j ≤ 2 * r + 1 := hget ▸ hfull
          have hlen_le : len j ≤ q + (2 * r + 1) := by dsimp only [f] at hfj_full; omega
          have hlen_2q : len j ≤ 2 * q := hle2q j
          have hb2 : b.1 < len j := b.2
          have hrm : r = (B' - 1 - idx) / W := rfl
          by_cases hc : q + min ((B' - 1 - idx) / W) (q - 1) < len j
          · rw [dif_pos hc]
            exact ⟨⟨_, hc⟩, rfl, by dsimp only; omega, by dsimp only; omega⟩
          · rw [dif_neg hc]
            exact ⟨⟨len j - 1, by have := hpos j; omega⟩, rfl,
              by dsimp only; omega, by dsimp only; omega⟩
        obtain ⟨c, hxc, h1, h2⟩ := hx_case
        rw [hxc]; dsimp only [absSpiderBall]; rw [if_pos rfl]; exact ⟨h1, h2⟩
      · have hlen_j : len j = 2 * q := by
          have hfjq : f j = q := hget ▸ hfq; dsimp only [f] at hfjq hfj3; omega
        by_cases htip : b.1 = 2 * q - 1
        · refine hmem_zero (.inr ⟨j, b⟩) ?_
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          have hidx_top : idx < Ftop.card := by
            have := hprefix_le idx hidx q (by omega)
            have heq : (Finset.univ.filter fun u => q ≤ f u) = Ftop := by
              ext u; simp only [Ftop, Finset.mem_filter, Finset.mem_univ, true_and]
              have hfu : f u ≤ q := hf_le u; dsimp only [f] at hfu ⊢; omega
            rw [heq] at this; omega
          let a := idx - M (q / 2)
          have ha_lt : a < eTop := by dsimp [eTop]; rw [if_pos ⟨hq4, hqev⟩]; omega
          dsimp only [Ltips]; rw [dif_pos ⟨hq4, hqev⟩, List.mem_pmap]
          refine ⟨⟨a, List.mem_range.mpr ha_lt⟩, List.mem_attach _ _, ?_⟩
          have hsum_a : M (q / 2) + a = idx := by omega
          simp only [hsum_a, dif_pos hidx]
          have hget_a : Lbig[M (q / 2) + a]'(by omega) = j := by
            simpa only [hsum_a] using hget
          have hlt' : 2 * q - 1 < len Lbig[idx] := by rw [hget]; omega
          rw [dif_pos hlt']
          have hfn : ∀ j' : Fin d, j' = j → (h' : 2 * q - 1 < len j') →
              (.inr ⟨j', ⟨2 * q - 1, h'⟩⟩ : AbsSpider d len) = .inr ⟨j, b⟩ := by
            rintro _ rfl _; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext htip.symm)))
          exact hfn _ hget_a _
        · refine ⟨⟨idx, hi_lt⟩, ?_⟩
          have hr_val : 2 * r + 1 = q - 1 := hrcap
          have hc : q + min r (q - 1) < len j := by omega
          have hx : x ⟨idx, hi_lt⟩ = .inr ⟨j, ⟨q + r, by omega⟩⟩ := by
            dsimp only [x]; rw [spiderCenterSched_big hi_lt hidx hget, dif_pos (by exact hc)]
            have hm : q + min ((B' - 1 - idx) / W) (q - 1) = q + r := by
              have : r = (B' - 1 - idx) / W := rfl; omega
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hm)))
          rw [hx]; dsimp only [absSpiderBall]; rw [if_pos rfl]
          have hb2 : b.1 < len j := b.2; omega

private lemma absSpider_coverable {W : ℕ} (hW : 1 ≤ W) :
    ∀ (B : ℕ), 1 ≤ B → ∀ (d : ℕ) (len : Fin d → ℕ), (∀ j, 1 ≤ len j) →
      1 + ∑ j, len j ≤ pathCapacity W B →
      ∃ x : Fin B → AbsSpider d len, ∀ v : AbsSpider d len,
        ∃ i : Fin B, absSpiderBall (x i) ((B - 1 - i.1) / W) v := by
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro hB d len hpos hn
    by_cases hBW : B ≤ W
    · have hcap : pathCapacity W B = B := by
        simpa using pathCapacity_closed_form hW 0 B hBW
      classical
      have hcard : Fintype.card (AbsSpider d len) = 1 + ∑ j, len j := by simp
      have hle : Fintype.card (AbsSpider d len) ≤ B := by omega
      let e := Fintype.equivFin (AbsSpider d len)
      refine ⟨fun i => if hi : i.1 < Fintype.card (AbsSpider d len) then e.symm ⟨i.1, hi⟩
        else .inl (), fun v => ?_⟩
      let idx := e v
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hle⟩, ?_⟩
      dsimp only; rw [dif_pos idx.2]; simp only [idx, Fin.eta, Equiv.symm_apply_apply]
      cases v <;> simp [absSpiderBall]
    · let q := (B - 1) / W
      have hq1 : 1 ≤ q := by rw [Nat.le_div_iff_mul_le hW]; omega
      let s := B - q * W
      have hqW : q * W ≤ B - 1 := Nat.div_mul_le_self (B - 1) W
      have hs1 : 1 ≤ s := by omega
      have hsW : s ≤ W := by
        have hlt : B - 1 < W * (q + 1) := Nat.lt_mul_div_succ (B - 1) hW
        have hmul : W * (q + 1) = q * W + W := by ring
        have : q * W = (B - 1) / W * W := rfl
        have : s = B - q * W := rfl
        omega
      have hB_eq : B = q * W + s := by omega
      have hcap : pathCapacity W B = W * q ^ 2 + s * (2 * q + 1) :=
        hB_eq ▸ pathCapacity_closed_form hW q s hsW
      have hcap_pred : pathCapacity W B = pathCapacity W (B - 1) + (2 * q + 1) := by
        simpa [show B - 1 + 1 = B by omega, q] using pathCapacity_succ W (B - 1)
      by_cases hlong : ∃ j₀ : Fin d, 2 * q + 1 ≤ len j₀
      · obtain ⟨j₀, hj₀⟩ := hlong
        by_cases hexact : len j₀ = 2 * q + 1
        · -- Remove leg j₀ completely!
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := j₀.2; omega⟩
          let len' : Fin d' → ℕ := fun j => len (j₀.succAbove j)
          have hsum' : 1 + ∑ j, len' j ≤ pathCapacity W (B - 1) := by
            have hfv := Fin.sum_univ_succAbove len j₀
            change ∑ j, len j = len j₀ + ∑ j, len' j at hfv; omega
          obtain ⟨x', hx'⟩ := ih (B - 1) (by omega) (by omega) d' len' (fun j => hpos _) hsum'
          let lift : AbsSpider d' len' → AbsSpider (d' + 1) len := fun u =>
            match u with
            | .inl () => .inl ()
            | .inr ⟨j, b⟩ => .inr ⟨j₀.succAbove j, b⟩
          let x : Fin B → AbsSpider (d' + 1) len := fun i =>
            if hi : i.1 = 0 then .inr ⟨j₀, ⟨q, by omega⟩⟩
            else lift (x' ⟨i.1 - 1, by omega⟩)
          refine ⟨x, fun v => ?_⟩
          rcases v with ⟨⟩ | ⟨j, b⟩
          · obtain ⟨i', hi'⟩ := hx' (.inl ())
            refine ⟨⟨i'.1 + 1, by omega⟩, ?_⟩
            have hrad : (B - 1 - (i'.1 + 1)) / W = (B - 1 - 1 - i'.1) / W := by congr 1; omega
            simp only [x, dif_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, hrad]
            simp only [Fin.eta]
            rcases hxi : x' i' with ⟨⟩ | ⟨j₁, a⟩
            · trivial
            · rw [hxi] at hi'; exact hi'
          · by_cases hjj : j = j₀
            · subst hjj
              refine ⟨⟨0, by omega⟩, ?_⟩
              simp only [x, dif_pos rfl, Nat.sub_zero, show (B - 1) / W = q from rfl,
                absSpiderBall, ↓reduceIte]
              have := b.2; omega
            · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjj
              obtain ⟨i', hi'⟩ := hx' (.inr ⟨j', b⟩)
              refine ⟨⟨i'.1 + 1, by omega⟩, ?_⟩
              have hrad : (B - 1 - (i'.1 + 1)) / W = (B - 1 - 1 - i'.1) / W := by congr 1; omega
              simp only [x, dif_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, hrad]
              cases hxi : x' i' with
              | inl _ => rw [hxi] at hi'; simpa [lift, absSpiderBall] using hi'
              | inr jb =>
                rcases jb with ⟨j₁, a⟩; rw [hxi] at hi'
                simp only [lift, absSpiderBall, Fin.succAbove_right_inj] at hi' ⊢; exact hi'
        · -- Shorten leg j₀ by 2q + 1!
          let len' : Fin d → ℕ := fun j => if j = j₀ then len j - (2 * q + 1) else len j
          have hpos' : ∀ j, 1 ≤ len' j := fun j => by
            dsimp [len']; split_ifs with h
            · subst h; omega
            · exact hpos j
          have hsum' : 1 + ∑ j, len' j ≤ pathCapacity W (B - 1) := by
            have : (∑ j, len' j) + (2 * q + 1) = ∑ j, len j := by
              rw [← Finset.add_sum_erase _ len' (Finset.mem_univ j₀),
                ← Finset.add_sum_erase _ len (Finset.mem_univ j₀)]
              have heq : ∑ j ∈ Finset.univ.erase j₀, len' j =
                  ∑ j ∈ Finset.univ.erase j₀, len j :=
                Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
              rw [heq]; simp only [len', if_pos rfl]; omega
            omega
          obtain ⟨x', hx'⟩ := ih (B - 1) (by omega) (by omega) d len' hpos' hsum'
          let lift : AbsSpider d len' → AbsSpider d len := fun u =>
            match u with
            | .inl () => .inl ()
            | .inr ⟨j, b⟩ => .inr ⟨j, ⟨b.1, lt_of_lt_of_le b.2 (by
                dsimp [len']; split_ifs <;> omega)⟩⟩
          let x : Fin B → AbsSpider d len := fun i =>
            if i.1 = 0 then .inr ⟨j₀, ⟨len j₀ - 1 - q, by omega⟩⟩
            else lift (x' ⟨i.1 - 1, by omega⟩)
          refine ⟨x, fun v => ?_⟩
          rcases v with ⟨⟩ | ⟨j, b⟩
          · obtain ⟨i', hi'⟩ := hx' (.inl ())
            refine ⟨⟨i'.1 + 1, by omega⟩, ?_⟩
            have hrad : (B - 1 - (i'.1 + 1)) / W = (B - 1 - 1 - i'.1) / W := by congr 1; omega
            simp only [x, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, hrad]
            simp only [Fin.eta]
            rcases hxi : x' i' with ⟨⟩ | ⟨j₁, a⟩
            · trivial
            · rw [hxi] at hi'; exact hi'
          · by_cases htail : j = j₀ ∧ len j₀ - (2 * q + 1) ≤ b.1
            · obtain ⟨rfl, hb_ge⟩ := htail
              refine ⟨⟨0, by omega⟩, ?_⟩
              simp only [x, if_pos rfl, Nat.sub_zero, show (B - 1) / W = q from rfl,
                absSpiderBall, ↓reduceIte]
              have := b.2; omega
            · have hblt : b.1 < len' j := by
                dsimp [len']; split_ifs with h
                · subst h; have := b.2; omega
                · exact b.2
              obtain ⟨i', hi'⟩ := hx' (.inr ⟨j, ⟨b.1, hblt⟩⟩)
              refine ⟨⟨i'.1 + 1, by omega⟩, ?_⟩
              have hrad : (B - 1 - (i'.1 + 1)) / W = (B - 1 - 1 - i'.1) / W := by congr 1; omega
              simp only [x, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, hrad]
              cases hxi : x' i' with
              | inl _ => rw [hxi] at hi'; simpa [lift, absSpiderBall] using hi'
              | inr jb =>
                rcases jb with ⟨j₁, a⟩; rw [hxi] at hi'
                simpa [lift, absSpiderBall] using hi'
      · have hle2q : ∀ j, len j ≤ 2 * q := fun j => by
          by_contra h; exact hlong ⟨j, by omega⟩
        by_cases hq_one : q = 1
        · classical
          have hq1_div : (B - 1) / W = 1 := hq_one
          simp only [hq_one] at hle2q hcap hs1 hsW hB_eq
          let S₂ : Finset (Fin d) := Finset.univ.filter fun j => len j = 2
          have hS₂ : S₂.card ≤ B - 1 := by
            have h2s : 2 * S₂.card ≤ ∑ j, len j := by
              calc 2 * S₂.card = ∑ _ ∈ S₂, 2 := by simp [Nat.mul_comm]
                _ = ∑ j ∈ S₂, len j := Finset.sum_congr rfl fun j hj =>
                    (Finset.mem_filter.mp hj).2.symm
                _ ≤ ∑ j, len j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            omega
          let L₂ := S₂.toList
          let x : Fin B → AbsSpider d len := fun i =>
            if hi0 : i.1 = 0 then .inl ()
            else if hi : i.1 - 1 < L₂.length then
              let j := L₂[i.1 - 1]
              .inr ⟨j, ⟨min 1 (len j - 1), by have := hpos j; omega⟩⟩
            else .inl ()
          refine ⟨x, fun v => ?_⟩
          rcases v with ⟨⟩ | ⟨j, b⟩
          · exact ⟨⟨0, by omega⟩, by simp [x, absSpiderBall]⟩
          · by_cases hb0 : b.1 = 0
            · refine ⟨⟨0, by omega⟩, ?_⟩
              have hx0 : x ⟨0, by omega⟩ = .inl () := dif_pos rfl
              rw [hx0]; dsimp only [absSpiderBall]; rw [Nat.sub_zero, hq1_div]; omega
            · have hlj : len j = 2 := by have := hle2q j; have := b.2; omega
              have hb1 : b.1 = 1 := by have := b.2; omega
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem
                (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlj⟩) : j ∈ L₂)
              have hi_lt : idx + 1 < B := by
                have hll : L₂.length = S₂.card := Finset.length_toList S₂
                have : idx < L₂.length := hidx; omega
              refine ⟨⟨idx + 1, hi_lt⟩, ?_⟩
              have hxi : x ⟨idx + 1, hi_lt⟩ = .inr ⟨j, ⟨1, by omega⟩⟩ := by
                dsimp only [x]
                have hidx' : idx + 1 - 1 < L₂.length := by
                  simpa only [Nat.add_sub_cancel] using hidx
                rw [dif_neg (Nat.succ_ne_zero _), dif_pos hidx']
                have hget' : L₂[idx + 1 - 1] = j := by
                  simpa only [Nat.add_sub_cancel] using hget
                have hm1 : min 1 (len j - 1) = 1 := by omega
                cases hget'
                exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hm1)))
              rw [hxi]; dsimp only [absSpiderBall]; rw [if_pos rfl, hb1]
              exact ⟨Nat.le_add_right 1 _, Nat.le_add_right 1 _⟩
        · have hq2 : 2 ≤ q := by omega
          by_cases hspec :
              W = 1 ∧ s = 1 ∧ (Finset.univ.filter fun j => len j = q + 2).card = q
          · classical
            obtain ⟨rfl, hs_one, hcard_q⟩ := hspec
            simp only [hs_one] at *
            have hBq : B = q + 1 := by omega
            have hsum_le : ∑ j, len j ≤ q * (q + 2) := by
              have : 1 * q ^ 2 + 1 * (2 * q + 1) = 1 + q * (q + 2) := by ring
              omega
            let Sq := Finset.univ.filter fun j : Fin d => len j = q + 2
            have hSq_sum : ∑ j ∈ Sq, len j = q * (q + 2) := by
              calc ∑ j ∈ Sq, len j = ∑ _ ∈ Sq, (q + 2) :=
                    Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
                _ = q * (q + 2) := by simp [Sq, hcard_q]
            have hSq_univ : Sq = Finset.univ := by
              by_contra hne
              obtain ⟨j₁, hj₁⟩ : (Finset.univ \ Sq).Nonempty :=
                Finset.nonempty_iff_ne_empty.mpr fun h =>
                  hne (Finset.Subset.antisymm (Finset.subset_univ _)
                    (Finset.sdiff_eq_empty_iff_subset.mp h))
              have h1 := hpos j₁
              have hsplit : ∑ j, len j = (∑ j ∈ Sq, len j) + ∑ j ∈ Finset.univ \ Sq, len j := by
                rw [← Finset.sum_union Finset.disjoint_sdiff,
                  Finset.union_sdiff_of_subset (Finset.subset_univ _)]
              have hge : len j₁ ≤ ∑ j ∈ Finset.univ \ Sq, len j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₁
              omega
            have hd_eq : d = q := by
              have hc : Sq.card = q := hcard_q
              rwa [hSq_univ, Finset.card_univ, Fintype.card_fin] at hc
            have hlen_all : ∀ j : Fin d, len j = q + 2 := fun j =>
              (Finset.mem_filter.mp (hSq_univ ▸ Finset.mem_univ j : j ∈ Sq)).2
            let j0 : Fin d := ⟨0, by omega⟩
            let x : Fin B → AbsSpider d len := fun i =>
              if i.1 = 0 then .inr ⟨j0, ⟨0, by have := hlen_all j0; omega⟩⟩
              else if hi : i.1 < q then
                let jm : Fin d := ⟨i.1, by omega⟩
                .inr ⟨jm, ⟨q, by have := hlen_all jm; omega⟩⟩
              else .inr ⟨j0, ⟨q + 1, by have := hlen_all j0; omega⟩⟩
            refine ⟨x, fun v => ?_⟩
            rcases v with ⟨⟩ | ⟨j, b⟩
            · refine ⟨⟨0, by omega⟩, ?_⟩
              simp only [x, if_pos rfl, absSpiderBall]; omega
            · by_cases hj0 : j = j0
              · subst hj0
                by_cases hbq : b.1 ≤ q
                · refine ⟨⟨0, by omega⟩, ?_⟩
                  simp only [x, if_pos rfl, absSpiderBall, ↓reduceIte]; omega
                · have hbq1 : b.1 = q + 1 := by have := b.2; have := hlen_all j0; omega
                  refine ⟨⟨q, by omega⟩, ?_⟩
                  simp only [x, if_neg (by omega : q ≠ 0), dif_neg (lt_irrefl q),
                    absSpiderBall, ↓reduceIte, hbq1]; omega
              · have hj1 : 1 ≤ j.1 ∧ j.1 < q := by
                  have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h); omega
                by_cases hblow : b.1 + 2 ≤ q
                · refine ⟨⟨0, by omega⟩, ?_⟩
                  simp only [x, if_pos rfl, absSpiderBall, if_neg (Ne.symm hj0)]; omega
                · refine ⟨⟨j.1, by omega⟩, ?_⟩
                  have hrad : 1 ≤ (B - 1 - j.1) / 1 := by omega
                  simp only [x, if_neg (by omega : j.1 ≠ 0), dif_pos hj1.2, Fin.eta,
                    absSpiderBall, ↓reduceIte]
                  have := b.2; have := hlen_all j; omega
          · obtain ⟨x', hx'⟩ := spider_center_cover hW hq2 hs1 hsW len hpos hle2q (by omega) hspec
            let x : Fin B → AbsSpider d len := fun i =>
              if hi : i.1 = 0 then .inl ()
              else x' ⟨i.1 - 1, by omega⟩
            refine ⟨x, fun v => ?_⟩
            rcases v with ⟨⟩ | ⟨j, b⟩
            · exact ⟨⟨0, by omega⟩, by simp [x, absSpiderBall]⟩
            · by_cases hblt : b.1 < q
              · refine ⟨⟨0, by omega⟩, ?_⟩
                simp only [x, dif_pos rfl, Nat.sub_zero, show (B - 1) / W = q from rfl,
                  absSpiderBall]; omega
              · obtain ⟨i', hi'⟩ := hx' j b (by omega)
                refine ⟨⟨i'.1 + 1, by omega⟩, ?_⟩
                have hrad : (B - 1 - (i'.1 + 1)) / W = (q * W + s - 1 - 1 - i'.1) / W := by
                  congr 1; omega
                simpa [x, Nat.add_sub_cancel, hrad] using hi'

private lemma spider_star_of_paths {V : Type*} [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hsp : IsGeneralizedSpider T) :
    ∃ (d : ℕ) (len : Fin d → ℕ) (_ : ∀ j, 1 ≤ len j) (φ : AbsSpider d len ≃ V),
      (∀ (j : Fin d) (h0 : 0 < len j), T.Adj (φ (.inl ())) (φ (.inr ⟨j, ⟨0, h0⟩⟩))) ∧
      (∀ (j : Fin d) (t : ℕ) (ht : t + 1 < len j),
        T.Adj (φ (.inr ⟨j, ⟨t, by omega⟩⟩)) (φ (.inr ⟨j, ⟨t + 1, ht⟩⟩))) := by
  classical
  obtain ⟨hT, hnc⟩ := hsp
  have hcenter : ∃ c : V, ∀ u : V, u ≠ c → (T.neighborSet u).ncard ≤ 2 := by
    by_cases hex : ∃ c : V, 3 ≤ (T.neighborSet c).ncard
    · obtain ⟨c, hc⟩ := hex
      refine ⟨c, fun u huc => ?_⟩
      by_contra hgt
      have hsub : ({u, c} : Set V) ⊆ {v : V | 3 ≤ (T.neighborSet v).ncard} := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · change 3 ≤ _; omega
        · rw [Set.mem_singleton_iff.mp hz]; exact hc
      have h2 : ({u, c} : Set V).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simp [huc]) (Set.finite_singleton c),
          Set.ncard_singleton]
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · exact ⟨Classical.arbitrary V, fun u _ => by by_contra h; exact hex ⟨u, by omega⟩⟩
  obtain ⟨c, hdeg2⟩ := hcenter
  have hch_le1 : ∀ u : V, u ≠ c → (treeChildren hT c u).card ≤ 1 := by
    intro u huc
    obtain ⟨p, hp_not, hup, _⟩ := tree_parent_of_ne_root hT huc
    have hp_not_ch : p ∉ treeChildren hT c u := fun h => by
      obtain ⟨_, hpw⟩ := (mem_treeChildren_iff hT c u p).mp h
      refine hp_not ((mem_treeDesc_iff hT c u p).mpr ?_)
      rw [hpw, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (treePath hT c u).end_mem_support
    have hsub : insert p (treeChildren hT c u) ⊆ T.neighborFinset u := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hup
      · exact ((mem_treeChildren_iff hT c u z).mp hz).1
    have hle : (insert p (treeChildren hT c u)).card ≤ 2 := (Finset.card_le_card hsub).trans
      (by have := hdeg2 u huc;
          rwa [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at this)
    rw [Finset.card_insert_of_notMem hp_not_ch] at hle; omega
  have hleg_enum : ∀ (m : ℕ) (w : V), w ≠ c → (treeDesc hT c w).card = m →
      (∀ z ∈ treeDesc hT c w, z ≠ c) →
      ∃ g : Fin m → V, Function.Injective g ∧ (∀ t : Fin m, g t ∈ treeDesc hT c w) ∧
        (∀ h0 : 0 < m, g ⟨0, h0⟩ = w) ∧
        (∀ t (ht : t + 1 < m), T.Adj (g ⟨t, by omega⟩) (g ⟨t + 1, ht⟩)) := by
    intro m; induction m with
    | zero =>
      intro w _ hm _
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨w, treeDesc_self hT c w⟩) hm).elim
    | succ m ih =>
      intro w hwc hm hnotc
      obtain ⟨hpart, _⟩ := treeDesc_children_partition hT c w
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨fun _ => w, fun a b _ => Fin.ext (by omega),
          fun _ => treeDesc_self hT c w, fun _ => rfl, fun _ ht => by omega⟩
      · have hch_ne : (treeChildren hT c w).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.biUnion_empty] at hpart
          have := congrArg Finset.card hpart
          rw [Finset.card_erase_of_mem (treeDesc_self hT c w), hm, Finset.card_empty] at this
          omega
        have hch_c : (treeChildren hT c w).card = 1 :=
          le_antisymm (hch_le1 w hwc) (Finset.card_pos.mpr hch_ne)
        obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hch_c
        have hw'_mem : w' ∈ treeChildren hT c w := hw'_eq ▸ Finset.mem_singleton_self w'
        have hadj : T.Adj w w' :=
          ((mem_treeChildren_iff hT c w w').mp hw'_mem).1
        rw [hw'_eq, Finset.singleton_biUnion] at hpart
        have hm' : (treeDesc hT c w').card = m := by
          have := congrArg Finset.card hpart
          rw [Finset.card_erase_of_mem (treeDesc_self hT c w), hm] at this; omega
        have hsub' : ∀ z ∈ treeDesc hT c w', z ∈ (treeDesc hT c w).erase w := fun z hz =>
          hpart ▸ hz
        obtain ⟨g', hg'inj, hg'mem, hg'0, hg'adj⟩ := ih w'
          (hnotc w' (Finset.mem_of_mem_erase (hsub' w' (treeDesc_self hT c w')))) hm'
          (fun z hz => hnotc z (Finset.mem_of_mem_erase (hsub' z hz)))
        let g : Fin (m + 1) → V := Fin.cases w g'
        refine ⟨g, ?_, ?_, fun _ => rfl, ?_⟩
        · intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => rfl
            | succ b' =>
              exact ((Finset.mem_erase.mp (hsub' _ (hg'mem b'))).1 hab.symm).elim
          | succ a' =>
            cases b using Fin.cases with
            | zero =>
              exact ((Finset.mem_erase.mp (hsub' _ (hg'mem a'))).1 hab).elim
            | succ b' => exact congrArg Fin.succ (hg'inj hab)
        · intro t; cases t using Fin.cases with
          | zero => exact treeDesc_self hT c w
          | succ t' => exact Finset.mem_of_mem_erase (hsub' _ (hg'mem t'))
        · intro t ht
          cases t with
          | zero =>
            change T.Adj w (g' ⟨0, by omega⟩)
            rw [hg'0 (by omega)]; exact hadj
          | succ t' => exact hg'adj t' (by omega)
  obtain ⟨hroot_part, hroot_disj⟩ := treeDesc_children_partition hT c c
  rw [treeDesc_root] at hroot_part
  let ch := treeChildren hT c c
  let d := ch.card
  let ech : Fin d ≃ {w // w ∈ ch} := (Fintype.equivFinOfCardEq (Fintype.card_coe ch)).symm
  let len : Fin d → ℕ := fun j => (treeDesc hT c (ech j).1).card
  have hpos : ∀ j, 1 ≤ len j := fun j =>
    Finset.card_pos.mpr ⟨(ech j).1, treeDesc_self hT c (ech j).1⟩
  have hnotc_j : ∀ (j : Fin d) (z : V), z ∈ treeDesc hT c (ech j).1 → z ≠ c := fun j z hz =>
    (Finset.mem_erase.mp (hroot_part ▸ Finset.mem_biUnion.mpr ⟨(ech j).1, (ech j).2, hz⟩)).1
  have hlegs := fun j : Fin d =>
    hleg_enum (len j) (ech j).1 (hnotc_j j _ (treeDesc_self hT c _)) rfl (hnotc_j j)
  choose g hginj hgmem hg0 hgadj using hlegs
  let f : AbsSpider d len → V := fun u =>
    match u with
    | .inl () => c
    | .inr ⟨j, b⟩ => g j b
  have hfinj : Function.Injective f := by
    rintro (⟨⟩ | ⟨j₁, b₁⟩) (⟨⟩ | ⟨j₂, b₂⟩) h
    · rfl
    · exact (hnotc_j j₂ _ (hgmem j₂ b₂) h.symm).elim
    · exact (hnotc_j j₁ _ (hgmem j₁ b₁) h).elim
    · dsimp [f] at h
      by_cases hjj : j₁ = j₂
      · subst hjj; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (hginj j₁ h)))
      · exfalso
        have hwne : (ech j₁).1 ≠ (ech j₂).1 := fun hh => hjj (ech.injective (Subtype.ext hh))
        exact Finset.disjoint_left.mp (hroot_disj (ech j₁).2 (ech j₂).2 hwne)
          (hgmem j₁ b₁) (h ▸ hgmem j₂ b₂)
  have hcard_eq : Fintype.card (AbsSpider d len) = Fintype.card V := by
    have her : ((Finset.univ : Finset V).erase c).card = ∑ j : Fin d, len j := by
      rw [hroot_part, Finset.card_biUnion (fun x hx y hy h => hroot_disj hx hy h)]
      rw [← Finset.sum_attach ch]
      exact Fintype.sum_equiv ech.symm _ _ fun x => by simp [len]
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] at her
    have : 1 ≤ Fintype.card V := Fintype.card_pos
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]
    omega
  let φ : AbsSpider d len ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
  refine ⟨d, len, hpos, φ, fun j h0 => ?_, fun j t ht => hgadj j t ht⟩
  change T.Adj c (g j ⟨0, h0⟩)
  rw [hg0 j h0]
  exact ((mem_treeChildren_iff hT c c (ech j).1).mp (ech j).2).1

/-- Sharp capacity bound for vertex-weighted generalized spiders (unifying paths and strict spiders,
and generalizing Bonato and Lidbetter's 2019 unweighted spider theorem to all positive integer
weights): if `T` is a finite nonempty generalized spider of order `n <= pathCapacity W B` with
positive integer vertex weights `w` satisfying `maxWeight w <= W`, then `b_w(T) <= B`. -/
theorem generalizedSpider_burningNumber_le_of_le_pathCapacity {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hsp : IsGeneralizedSpider T) (w : V → ℕ) (hw : ∀ v, 0 < w v)
    {W B : ℕ} (hW : maxWeight w ≤ W) (hB : 1 ≤ B) (hn : Fintype.card V ≤ pathCapacity W B) :
    burningNumber T w ≤ B := by
  have hWpos : 1 ≤ W := lt_of_lt_of_le (maxWeight_pos hw) hW
  refine (burningNumber_mono_graph_weight (le_refl T) hw (fun _ => hWpos)
    (fun v => (le_maxWeight w v).trans hW)).trans ?_
  obtain ⟨d, len, hpos, φ, hadj0, hadj_step⟩ := spider_star_of_paths hsp
  have hsum : 1 + ∑ j, len j ≤ pathCapacity W B := by
    have hcard : 1 + ∑ j, len j = Fintype.card V := by
      simpa using Fintype.card_congr φ
    omega
  obtain ⟨x, hcov⟩ := absSpider_coverable hWpos B hB d len hpos hsum
  rw [burningNumber_le_iff_const_cover T hWpos hB]
  have hleg_walk : ∀ (j : Fin d) (a b : ℕ) (ha : a ≤ b) (hb : b < len j),
      ∃ p : T.Walk (φ (.inr ⟨j, ⟨a, by omega⟩⟩)) (φ (.inr ⟨j, ⟨b, hb⟩⟩)), p.length = b - a := by
    intro j a b ha
    induction ha with
    | refl => intro _; exact ⟨.nil, by simp⟩
    | @step m ham ih =>
      intro hm1
      obtain ⟨p, hp⟩ := ih (by omega)
      refine ⟨p.append (.cons (hadj_step j m hm1) .nil), ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hp]
      have : a ≤ m := ham; omega
  have hcenter_walk : ∀ (j : Fin d) (b : Fin (len j)),
      ∃ p : T.Walk (φ (.inl ())) (φ (.inr ⟨j, b⟩)), p.length = b.1 + 1 := by
    intro j b
    obtain ⟨p, hp⟩ := hleg_walk j 0 b.1 (Nat.zero_le _) b.2
    exact ⟨.cons (hadj0 j (by have := b.2; omega)) p, by simp [hp]⟩
  have hball : ∀ u r v, absSpiderBall u r v → InGraphBall T (φ u) r (φ v) := by
    intro u r v h
    rcases u with ⟨⟩ | ⟨j₁, a⟩ <;> rcases v with ⟨⟩ | ⟨j₂, b⟩
    · exact ⟨.nil, by simp⟩
    · obtain ⟨p, hp⟩ := hcenter_walk j₂ b; exact ⟨p, hp ▸ h⟩
    · obtain ⟨p, hp⟩ := hcenter_walk j₁ a
      exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse, hp]; exact h⟩
    · dsimp [absSpiderBall] at h
      by_cases hjj : j₁ = j₂
      · subst hjj; rw [if_pos rfl] at h
        rcases le_total a.1 b.1 with hle | hle
        · obtain ⟨p, hp⟩ := hleg_walk j₁ a.1 b.1 hle b.2
          have ha' : (⟨a.1, by omega⟩ : Fin (len j₁)) = a := Fin.ext rfl
          have hb' : (⟨b.1, b.2⟩ : Fin (len j₁)) = b := Fin.ext rfl
          exact ⟨p.copy (by rw [ha']) (by rw [hb']),
            by rw [SimpleGraph.Walk.length_copy]; omega⟩
        · obtain ⟨p, hp⟩ := hleg_walk j₁ b.1 a.1 hle a.2
          have hb' : (⟨b.1, by omega⟩ : Fin (len j₁)) = b := Fin.ext rfl
          have ha' : (⟨a.1, a.2⟩ : Fin (len j₁)) = a := Fin.ext rfl
          exact ⟨(p.copy (by rw [hb']) (by rw [ha'])).reverse, by
            rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy]; omega⟩
      · rw [if_neg hjj] at h
        obtain ⟨p₁, hp₁⟩ := hcenter_walk j₁ a
        obtain ⟨p₂, hp₂⟩ := hcenter_walk j₂ b
        exact ⟨p₁.reverse.append p₂, by simp [hp₁, hp₂]; omega⟩
  refine ⟨fun i => φ (x i), fun v => ?_⟩
  obtain ⟨i, hi⟩ := hcov (φ.symm v)
  exact ⟨i, by simpa using hball (x i) _ (φ.symm v) hi⟩

/-- Conjecture 3.3 holds for every finite nonempty generalized spider (any tree with at most one
vertex of degree at least `3`, including all paths and all strict spiders) and all positive integer
vertex weights. -/
theorem generalizedSpider_burningNumber_le_ceil_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hsp : IsGeneralizedSpider T) (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    burningNumber T w ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ))⌉₊ := by
  set n := Fintype.card V
  set W := maxWeight w
  set B := ⌈Real.sqrt ((n : ℝ) * (W : ℝ))⌉₊
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hW_pos : 1 ≤ W := maxWeight_pos hw
  have hB_pos : 1 ≤ B := Nat.succ_le_of_lt ((lt_ceil_sqrt_mul_iff n W 0).mpr (by nlinarith))
  have hcap : n ≤ pathCapacity W B := by
    have h1 : n * W ≤ B ^ 2 := mul_le_sq_ceil_sqrt n W
    have h2 : B ^ 2 ≤ W * pathCapacity W B := sq_le_mul_pathCapacity hW_pos B
    nlinarith
  exact generalizedSpider_burningNumber_le_of_le_pathCapacity T hsp w hw le_rfl hB_pos hcap

/-- Affirmative resolution of the Section 5 open problem of Abdoli Masinan, Ataiy, Mehrabiun, and
Rahmani (`arXiv:2612.02839v1`): every finite vertex-weighted spider `T` (a tree with exactly one
vertex of degree at least `3`) of order `n` with positive integer vertex weights `w` satisfies
`b_w(T) <= ceil(sqrt(n * w_max))`. -/
theorem spider_burningNumber_le_ceil_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hsp : IsSpider T) (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    burningNumber T w ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * (maxWeight w : ℝ))⌉₊ :=
  generalizedSpider_burningNumber_le_ceil_sqrt T ⟨hsp.1, hsp.2.le⟩ w hw

end Arxiv261202839

end
