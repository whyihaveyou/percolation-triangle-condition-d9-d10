import PercolationIR.BoxExhaustion

/-! # Clusters for the infinite Bernoulli bond law on the integer lattice

A cluster contains exactly the endpoints of finite open walks from its base.
For a finite threshold `k`, membership of `k` distinct sites witnesses the
volume event, including on configurations with an infinite cluster. Translating
all the bond labels identifies the laws at different base points.
-/

noncomputable section
open scoped Classical
open MeasureTheory SimpleGraph
namespace PercolationIR.BernoulliCluster
open BoxExhaustion FirstEdgeFinite

/-- The same ambient bits as in the free-box exhaustion. -/
abbrev Ω (d : ℕ) := Config (Sym2 (Site d))

/-- Infinite Bernoulli product measure on the unordered pairs of sites. -/
abbrev μ (d : ℕ) (p : unitInterval) : Measure (Ω d) := law (Sym2 (Site d)) p

/-- The open cluster at `x` in the nearest-neighbour graph on `ℤᵈ`. -/
def cluster (d : ℕ) (ω : Ω d) (x : Site d) : Set (Site d) :=
  {y | ω ∈ event (lattice d) x y}

/-- Cluster at the origin. -/
abbrev rootCluster (d : ℕ) (ω : Ω d) := cluster d ω 0

/-- Volume tail at an arbitrary site, with infinite clusters included. -/
def volumeTailAt (d : ℕ) (p : unitInterval) (x : Site d) (k : ℕ) : ℝ :=
  (μ d p).real {ω | ↑k ≤ (cluster d ω x).encard}

/-- Probability that the origin cluster has at least `k` sites. -/
def volumeTail (d : ℕ) (p : unitInterval) : ℕ → ℝ := volumeTailAt d p 0

/-- Probability of an infinite cluster at `x`. -/
def thetaAt (d : ℕ) (p : unitInterval) (x : Site d) : ℝ :=
  (μ d p).real {ω | (cluster d ω x).Infinite}

/-- Probability that the origin belongs to an infinite cluster. -/
def theta (d : ℕ) (p : unitInterval) : ℝ := thetaAt d p 0

/-- Real parameter version for the exponent interface, clamped to `[0,1]`. -/
def thetaReal (d : ℕ) (r : ℝ) : ℝ :=
  theta d (Set.projIcc 0 1 zero_le_one r)

@[simp] theorem thetaReal_coe (d : ℕ) (p : unitInterval) : thetaReal d p = theta d p := by
  unfold thetaReal
  rw [Set.projIcc_val]

/-- Point membership is the same event as the one used to define `fullTau`. -/
theorem measurable_mem (d : ℕ) (x y : Site d) :
    MeasurableSet {ω | y ∈ cluster d ω x} :=
  measurable_event (lattice d) x y

/-- The law of point membership uses the very same kernel as the box limit. -/
theorem measureReal_mem (d : ℕ) (p : unitInterval) (x y : Site d) :
    (μ d p).real {ω | y ∈ cluster d ω x} = kernel (lattice d) p (x - y) :=
  fullTau_eq_kernel lattice_adj p x y

/-- A finite witness exists also when the extended cardinality is infinite.
For `k = 0` the empty witness works in every configuration. -/
theorem tail_eq_iUnion (d : ℕ) (x : Site d) (k : ℕ) :
    {ω | ↑k ≤ (cluster d ω x).encard} =
      ⋃ F : {s : Finset (Site d) // s.card = k}, ⋂ y : F.val, event (lattice d) x y := by
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := Set.exists_subset_encard_eq h
    have hf := Set.finite_of_encard_le_coe he.le
    have hc : hf.toFinset.card = k := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [← Set.encard_coe_eq_coe_finsetCard, hf.coe_toFinset, he]
    refine ⟨⟨hf.toFinset, hc⟩, Set.mem_iInter.mpr fun y => ?_⟩
    exact hs (hf.mem_toFinset.mp y.property)
  · rintro ⟨⟨s, hs⟩, h⟩
    have sub : (s : Set (Site d)) ⊆ cluster d ω x :=
      fun y hy => Set.mem_iInter.mp h ⟨y, hy⟩
    have hcard := Set.encard_mono sub
    rwa [Set.encard_coe_eq_coe_finsetCard, hs] at hcard

/-- The index set of finite witnesses is countable in every finite dimension. -/
theorem measurable_tail_at (d : ℕ) (x : Site d) (k : ℕ) :
    MeasurableSet {ω | ↑k ≤ (cluster d ω x).encard} := by
  rw [tail_eq_iUnion]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => measurable_event _ _ _

/-- Root form used by the cluster Laplace and magnetic exponent lemmas. -/
theorem measurable_tail (d : ℕ) (k : ℕ) :
    MeasurableSet {ω | ↑k ≤ (cluster d ω 0).encard} :=
  measurable_tail_at d 0 k

/-- Infinitude is the intersection of all finite volume tails. -/
theorem measurable_infinite (d : ℕ) (x : Site d) :
    MeasurableSet {ω | (cluster d ω x).Infinite} := by
  have h : {ω | (cluster d ω x).Infinite} = ⋂ k : ℕ, {ω | ↑k ≤ (cluster d ω x).encard} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hi k
      rw [hi.encard_eq]
      exact le_top
    · intro hall hf
      obtain ⟨k, hk⟩ := hf.exists_encard_eq_coe
      have hle := hall (k + 1)
      rw [hk, ENat.natCast_le_natCast] at hle
      exact Nat.not_succ_le_self k hle
  rw [h]
  exact MeasurableSet.iInter (measurable_tail_at d x)

section Translation
variable {d : ℕ}

/-- Pull back each bit along translation of both endpoints by `x`. -/
def shiftConfig (x : Site d) (ω : Ω d) : Ω d :=
  fun e => ω (Sym2.map (fun z => z + x) e)

/-- Translation is an injective relabeling of the independent coordinates. -/
theorem shift_preserving (p : unitInterval) (x : Site d) :
    MeasurePreserving (shiftConfig x) (μ d p) (μ d p) :=
  law_pull p (Sym2.map.injective (Equiv.addRight x).injective)

private theorem shift_cancel (x : Site d) (ω : Ω d) :
    shiftConfig (-x) (shiftConfig x ω) = ω := by
  funext e
  unfold shiftConfig
  have hc : (fun z : Site d => z + x) ∘ (fun z => z + -x) = id := by
    funext z
    simp
  rw [Sym2.map_map, hc, Sym2.map_id, id_eq]

private theorem translate_mem (x : Site d) (ω : Ω d) (a b : Site d)
    (h : b ∈ cluster d (shiftConfig x ω) a) : b + x ∈ cluster d ω (a + x) := by
  let φ : openGraph (lattice d) (shiftConfig x ω) →g openGraph (lattice d) ω :=
    ⟨fun z => z + x, by
      intro u v huv
      refine ⟨?_, huv.2⟩
      rw [lattice_adj, add_sub_add_right_eq_sub]
      exact huv.1⟩
  exact Reachable.map φ (show (openGraph (lattice d) (shiftConfig x ω)).Reachable a b from h)

/-- Translation and its inverse send all finite open walks to open walks. -/
theorem cluster_shift (x : Site d) (ω : Ω d) (a : Site d) :
    cluster d (shiftConfig x ω) a = (fun z => z + x) ⁻¹' cluster d ω (a + x) := by
  ext b
  change b ∈ cluster d (shiftConfig x ω) a ↔ b + x ∈ cluster d ω (a + x)
  refine ⟨translate_mem x ω a b, fun h => ?_⟩
  have h' := translate_mem (-x) (shiftConfig x ω) (a + x) (b + x)
  rw [shift_cancel] at h'
  simpa only [add_neg_cancel_right] using h' h

/-- Pathwise equality of extended cardinalities, including the value `⊤`. -/
theorem encard_root_shift (x : Site d) (ω : Ω d) :
    (rootCluster d (shiftConfig x ω)).encard = (cluster d ω x).encard := by
  unfold rootCluster
  rw [cluster_shift, zero_add]
  exact Set.encard_preimage_of_bijective (Equiv.addRight x).bijective _

/-- Every base point has the same volume tails. -/
theorem measure_tail_eq_root (p : unitInterval) (x : Site d) (k : ℕ) :
    μ d p {ω | ↑k ≤ (cluster d ω x).encard} = μ d p {ω | ↑k ≤ (rootCluster d ω).encard} := by
  have h : {ω | ↑k ≤ (cluster d ω x).encard} =
      shiftConfig x ⁻¹' {ω | ↑k ≤ (rootCluster d ω).encard} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, encard_root_shift]
  rw [h]
  exact (shift_preserving p x).measure_preimage (measurable_tail d k).nullMeasurableSet

/-- The full infinite-cluster event has translation-invariant probability. -/
theorem measure_infinite_eq_root (p : unitInterval) (x : Site d) :
    μ d p {ω | (cluster d ω x).Infinite} = μ d p {ω | (rootCluster d ω).Infinite} := by
  have h : {ω | (cluster d ω x).Infinite} =
      shiftConfig x ⁻¹' {ω | (rootCluster d ω).Infinite} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← Set.encard_eq_top_iff, encard_root_shift]
  rw [h]
  exact (shift_preserving p x).measure_preimage (measurable_infinite d 0).nullMeasurableSet

theorem volumeTailAt_eq (p : unitInterval) (x : Site d) (k : ℕ) :
    volumeTailAt d p x k = volumeTail d p k :=
  congrArg ENNReal.toReal (measure_tail_eq_root p x k)

theorem thetaAt_eq (p : unitInterval) (x : Site d) :
    thetaAt d p x = theta d p :=
  congrArg ENNReal.toReal (measure_infinite_eq_root p x)

end Translation

/-- The cluster-law interface is valid at every Bernoulli parameter. In
particular, specializing to the critical parameter needs no finiteness input. -/
theorem criticalClusterLaw (d : ℕ) (p : unitInterval) :
    CriticalClusterLaw (μ d p) (cluster d) (theta d p) (volumeTail d p) where
  root := rfl
  tail _ := rfl
  invariant := measure_infinite_eq_root p

/-- Direct specialization for a real-parameter order function. -/
theorem criticalClusterLaw_real (d : ℕ) (p : unitInterval) :
    CriticalClusterLaw (μ d p) (cluster d) (thetaReal d p) (volumeTail d p) := by
  rw [thetaReal_coe]
  exact criticalClusterLaw d p

end PercolationIR.BernoulliCluster
