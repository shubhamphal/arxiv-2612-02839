# arxiv-2612-02839

Lean 4 / Mathlib formalization resolving two open problems on vertex-weighted
graph burning posed by Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and
Mohammad Reza Rahmani (*Vertex-Weighted Graph Burning: Bounds and Algorithms*,
[arXiv:2612.02839v1](https://arxiv.org/abs/2612.02839v1), 2026), together with
the exact extremal bounds for the two-phase regime `b_w(G) <= 2 w_max`.

## Main results

For a nonempty finite simple graph `G` of order `n` with positive integer
transmission delays `w : V -> Nat` and maximum weight `w_max`, the
vertex-weighted burning number `b_w(G)` is the minimum round by which all
vertices are activated under legal schedules choosing at most one inactive
source per round and propagating from each vertex `u` activated in round `s` to
all neighbors of `u` in round `s + w(u)`. The module `Arxiv261202839.lean`
establishes:

1. **Schedule-cover equivalence and `q`-burning identity**
   (`completesIn_iff_weightedCover`, `burningNumber_le_iff_weightedCover`,
   `qBurningNumber_eq_ceil_div`): equivalence between legal `B`-round schedules
   and directed weighted out-ball covers, and exact equality
   `b_q(G) = floor((b_w(G) + q - 1) / q)` for uniform weight `w = q >= 1`.
2. **Disproof of Conjecture 3.3, linear and multiplicative gaps, and all
   `W >= 5`** (`chainTree_isTree_and_maxDeg`, `burningNumber_chainTree_four`,
   `burningNumber_chainTree_infinite`, `not_arxiv_2612_02839`,
   `unbounded_additive_gap`, `tendsto_burningNumber_ratio`,
   `qBurningNumber_chainTree_gt_ceil_sqrt`,
   `exists_maxDeg4_tree_counterexample_of_five_le`): on the `S(2, 2)`-chain
   trees `G_k` of order `5k` and maximum degree at most `4`, `b_5(G_4) = 11 >
   10 = ceil(sqrt(20 * 5))`, `b_{4m+1}(G_{3m+1}) = 8m + 3 > 8m + 2 >=
   ceil(sqrt((15m + 5)(4m + 1)))` for all `m >= 1` (with linear additive excess
   at least `(8 - 2 * sqrt 15) * m - 1`, limiting ratio `4 / sqrt 15 > 1`, and
   `q`-burning number `3 > 2 = ceil(sqrt(n_m / q_m))`), and tree
   counterexamples of maximum degree at most `4` exist for every uniform weight
   `W >= 5`.
3. **Sharp universal two-phase upper bound and critical ratio**
   (`two_phase_burning_upper_bound`, `burningNumber_le_two_mul_maxWeight`,
   `two_phase_ratio_upper_bound`, `burningNumber_le_ceil_sqrt_of_subcritical`,
   `exists_chainTree_counterexample_near_ratio`): for every connected graph `G`,
   `w_max <= W <= B <= 2W`, `n <= 3B - 2W`, and `4n <= 10B - 5W` imply
   `b_w(G) <= B`; hence `4n <= 15 w_max` implies `b_w(G) <= 2 w_max` and
   `b_w(G) < (4 / sqrt 15) * sqrt(n * w_max) + 1`, and `b_w(G) <=
   ceil(sqrt(n * w_max))` holds for `n <= ((15 + 5 * sqrt 5) / 8) * w_max` and
   fails near every ratio in `((15 + 5 * sqrt 5) / 8, 4)`.
4. **Vertex-weighted spiders (Section 5 open problem)**
   (`generalizedSpider_burningNumber_le_of_le_pathCapacity`,
   `generalizedSpider_burningNumber_le_ceil_sqrt`,
   `spider_burningNumber_le_ceil_sqrt`): every tree with at most one (and in
   particular exactly one) vertex of degree at least `3` satisfies `b_w(T) <= B`
   whenever `n <= sum_{r=0}^{B-1} (2 * floor(r / W) + 1)` and `w_max <= W`, and
   therefore satisfies `b_w(T) <= ceil(sqrt(n * w_max))`.

All exported theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Repository layout

- `Arxiv261202839.lean` - self-contained definitions and proofs (4,756 lines).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/arxiv_2612_02839.tex` and `paper/arxiv_2612_02839.pdf` - mathematical
  exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
