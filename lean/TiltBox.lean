import PercolationIR.BoxDerivative

/-! # Finite-volume tails and the infinite-lattice comparison

A common configuration supplies the bond variables for all induced graphs.
Each finite threshold has a finite collection of witnessing open walks,
even on configurations with an infinite root cluster. This gives convergence
at both parameters. Only the susceptibility at the lower parameter needs a
summability assumption in the comparison.
-/

noncomputable section
open Filter Topology MeasureTheory SimpleGraph
open scoped Classical
namespace PercolationIR.TiltBox
open FirstEdgeFinite BoxExhaustion BernoulliCluster KernelLimit LatticeApplication

variable {d : ℕ}

/-- The free-boundary root cluster as a set of ambient vertices. -/
def boxCluster (S : Set (Site d)) (ω : Ω d) : Set (Site d) :=
  {x | ω ∈ boxEvent (lattice d) S 0 x}

def tailEvent (S : Set (Site d)) (k : ℕ) : Set (Ω d) :=
  {ω | ↑k ≤ (boxCluster S ω).encard}

theorem tailEvent_mono {S T : Set (Site d)} (h : S ⊆ T) (k : ℕ) :
    tailEvent S k ⊆ tailEvent T k := by
  intro ω hω
  have sub : boxCluster S ω ⊆ boxCluster T ω :=
    fun x hx => boxEvent_mono (lattice d) h 0 x hx
  exact le_trans hω (Set.encard_mono sub)

theorem tailEvent_subset (S : Set (Site d)) (k : ℕ) :
    tailEvent S k ⊆ {ω | ↑k ≤ (cluster d ω 0).encard} := by
  intro ω hω
  have sub : boxCluster S ω ⊆ cluster d ω 0 :=
    fun x hx => boxEvent_subset (lattice d) S 0 x hx
  exact le_trans hω (Set.encard_mono sub)

/-- Any `k` distinct sites in the cluster are simultaneously reached inside
some single box. This includes `k = 0` and infinite ambient clusters. -/
theorem iUnion_tailEvent (K : Set.FiniteExhaustion (Set.univ : Set (Site d))) (k : ℕ) :
    (⋃ n, tailEvent (K n) k) = {ω | ↑k ≤ (cluster d ω 0).encard} := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n => tailEvent_subset (K n) k) ?_
  intro ω hω
  change ↑k ≤ (cluster d ω 0).encard at hω
  obtain ⟨s, hsub, hcard⟩ := Set.exists_subset_encard_eq hω
  have hs := Set.finite_of_encard_le_coe hcard.le
  have he : ∀ᶠ n in atTop, ∀ x ∈ s, x ∈ boxCluster (K n) ω := by
    refine hs.eventually_all.mpr fun x hx => ?_
    exact (OrientedLimit.eventually_mem_boxEvent_iff (lattice d) K 0 x ω).mono
      fun _ hh => hh.mpr (hsub hx)
  obtain ⟨n, hn⟩ := he.exists
  have hinc : s ⊆ boxCluster (K n) ω := fun x hx => hn x hx
  exact Set.mem_iUnion.mpr ⟨n, hcard.ge.trans (Set.encard_mono hinc)⟩

/-- Continuity from below for a general finite exhaustion. -/
theorem tail_convergence (K : Set.FiniteExhaustion (Set.univ : Set (Site d)))
    (p : unitInterval) (k : ℕ) :
    Monotone (fun n => (μ d p).real (tailEvent (K n) k)) ∧
    Tendsto (fun n => (μ d p).real (tailEvent (K n) k)) atTop (𝓝 (volumeTail d p k)) := by
  have hm : Monotone (fun n => tailEvent (K n) k) :=
    fun _ _ h => tailEvent_mono (K.mono h) k
  refine ⟨fun _ _ h => measureReal_mono (hm h), ?_⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ d p) hm
  rw [iUnion_tailEvent] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- Identifying the ambient vertex set with the image of the actual finite
cluster keeps all connections on one restriction of the same sample. -/
theorem boxCluster_eq (S : Set (Site d)) [Fintype S] (h0 : 0 ∈ S) (ω : Ω d) :
    boxCluster S ω = ↑((PivotalBridge.cluster ((lattice d).induce S) ⟨0,h0⟩
      (fun e => ω (Sym2.map Subtype.val e))).image Subtype.val) := by
  ext x
  rw [Finset.mem_coe, Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨_, hxs, _⟩ := (show ω ∈ boxEvent (lattice d) S 0 x from hx)
    refine ⟨⟨x,hxs⟩, PivotalBridge.mem_cluster.mpr ?_, rfl⟩
    change ω ∈ boxEvent (lattice d) S 0 x at hx
    rw [boxEvent_eq_preimage (lattice d) S ⟨0,h0⟩ ⟨x,hxs⟩] at hx
    exact hx
  · rintro ⟨y, hy, rfl⟩
    change ω ∈ boxEvent (lattice d) S 0 y.val
    rw [boxEvent_eq_preimage (lattice d) S ⟨0,h0⟩ y]
    exact PivotalBridge.mem_cluster.mp hy

theorem tailEvent_eq_preimage (S : Set (Site d)) [Fintype S] (h0 : 0 ∈ S) (k : ℕ) :
    tailEvent S k = (fun ω : Ω d => fun e => ω (Sym2.map Subtype.val e)) ⁻¹'
      {η | k ≤ (PivotalBridge.cluster ((lattice d).induce S) ⟨0,h0⟩ η).card} := by
  ext ω
  rw [tailEvent, Set.mem_ofPred_eq, boxCluster_eq S h0, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ Subtype.val_injective, ENat.natCast_le_natCast]
  rfl

/-- Exact finite product law of the induced-graph tail at each threshold. -/
theorem prob_induce_eq (S : Set (Site d)) [Fintype S] [DecidableEq S]
    (h0 : 0 ∈ S) (p : unitInterval) (k : ℕ) :
    prob p (fun ω => k ≤ (PivotalBridge.cluster ((lattice d).induce S) ⟨0,h0⟩ ω).card) =
      (μ d p).real (tailEvent S k) := by
  rw [tailEvent_eq_preimage S h0]
  have hf := law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S))))
  rw [hf.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  exact (law_finite p (fun ω =>
    k ≤ (PivotalBridge.cluster ((lattice d).induce S) ⟨0,h0⟩ ω).card)).symm

/-- The finite graph may have arbitrary shape at each stage of the exhaustion. -/
theorem tendsto_prob_induce (K : Set.FiniteExhaustion (Set.univ : Set (Site d)))
    [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)] (h0 : ∀ n, 0 ∈ K n)
    (p : unitInterval) (k : ℕ) :
    Tendsto (fun n => prob p (fun ω =>
      k ≤ (PivotalBridge.cluster ((lattice d).induce (K n)) ⟨0,h0 n⟩ ω).card))
      atTop (𝓝 (volumeTail d p k)) := by
  simp only [prob_induce_eq]
  exact (tail_convergence K p k).2

/-- The cube version supplies the finite vertex type internally, as in `boxChi`. -/
def boxTail (d n : ℕ) (p : ℝ) (k : ℕ) : ℝ := by
  letI := Fintype.ofFinite (cubes d n)
  exact prob p (fun ω => k ≤ (PivotalBridge.cluster ((lattice d).induce (cubes d n))
    ⟨0,BoxDerivative.zero_mem d n⟩ ω).card)

theorem boxTail_eq (d n : ℕ) (p : unitInterval) (k : ℕ) :
    boxTail d n p k = (μ d p).real (tailEvent (cubes d n) k) := by
  let := Fintype.ofFinite (cubes d n)
  exact prob_induce_eq (cubes d n) (BoxDerivative.zero_mem d n) p k

theorem boxTail_limit (d : ℕ) (p : unitInterval) (k : ℕ) :
    Tendsto (fun n => boxTail d n p k) atTop (𝓝 (volumeTail d p k)) := by
  simp only [boxTail_eq]
  exact (tail_convergence (cubes d) p k).2

/-- At any root the finite row sum is bounded by the summable ambient row.
No translation of the finite set itself is required. -/
theorem row_le (S : Set (Site d)) [Fintype S] [DecidableEq S] (a : S)
    {p : unitInterval} (ht : Summable (realKernel d p)) :
    (∑ x : S, tau ((lattice d).induce S) p a x) ≤ susceptibility d p := by
  let g (x : Site d) := realKernel d p (a.val - x)
  have hs : Summable g := (Equiv.subLeft a.val).summable_iff.mpr ht
  have he : (∑' x, g x) = susceptibility d p :=
    (Equiv.subLeft a.val).tsum_eq (realKernel d p)
  rw [← he]
  refine le_trans ?_ (hs.sum_le_tsum S.toFinset (fun x _ => realKernel_nonneg d p (a.val - x)))
  rw [Finset.sum_subtype S.toFinset (p := (· ∈ S)) (fun _ => Set.mem_toFinset)]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold g
  rw [tau_induce_eq, realKernel_eq, ← fullTau_eq_kernel lattice_adj]
  exact measureReal_mono (boxEvent_subset (lattice d) S a x)

theorem chi_le (S : Set (Site d)) [Fintype S] [DecidableEq S] (h0 : 0 ∈ S)
    {p : unitInterval} (ht : Summable (realKernel d p)) :
    BoxDerivative.chi S h0 p ≤ susceptibility d p :=
  row_le S ⟨0,h0⟩ ht

theorem boxChi_le (n : ℕ) {p : unitInterval} (ht : Summable (realKernel d p)) :
    BoxDerivative.boxChi d n p ≤ susceptibility d p := by
  let := Fintype.ofFinite (cubes d n)
  exact chi_le (cubes d n) (BoxDerivative.zero_mem d n) ht

/-- A neighbour injects into the set of signed coordinate directions. -/
theorem degree_le (S : Set (Site d)) [Fintype S] (x : S) :
    ((lattice d).induce S).degree x ≤ 2*d := by
  rw [← card_neighborFinset_eq_degree, ← card_directions d]
  refine Finset.card_le_card_of_injOn (fun y : S => y.val - x.val) ?_ ?_
  · intro y hy
    exact (mem_neighborFinset _ x y).mp hy
  · exact fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h)

theorem card_neighborFinset_le (S : Set (Site d)) [Fintype S] (x : S) :
    (((lattice d).induce S).neighborFinset x).card ≤ 2*d :=
  degree_le S x

/-- The finite input is at a single pair of parameters and a single threshold.
Its susceptibility is the finite sum of the actual connection probabilities. -/
def FiniteBound (D k : ℕ) (p q : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V),
    (∀ x, (G.neighborFinset x).card ≤ D) →
    prob q (fun ω => k ≤ (PivotalBridge.cluster G r ω).card) ≤
      2 * prob p (fun ω => k ≤ (PivotalBridge.cluster G r ω).card) +
      2 * (q-p)^2 / (q*(1-q)) * (D : ℝ) * ∑ t, tau G p r t

/-- Pass both tail probabilities and the finite susceptibility to the limit.
There is no summability assumption at `q`. Restrictions on `p,q` needed by
the finite inequality may be discharged when supplying `hfin`. -/
theorem volumeTail_le_of_finite {p q : unitInterval} {D k : ℕ}
    (ht : Summable (realKernel d p)) (hD : 2*d ≤ D) (hfin : FiniteBound D k p q) :
    volumeTail d q k ≤ 2 * volumeTail d p k +
      2 * ((q:ℝ)-p)^2 / ((q:ℝ)*(1-q)) * (D:ℝ) * susceptibility d p := by
  have hp := boxTail_limit d p k
  have hq := boxTail_limit d q k
  have hchi := BoxDerivative.boxChi_limit p ht
  refine le_of_tendsto_of_tendsto' hq ((hp.const_mul 2).add
    (hchi.const_mul (2 * ((q:ℝ)-p)^2 / ((q:ℝ)*(1-q)) * (D:ℝ)))) fun n => ?_
  let := Fintype.ofFinite (cubes d n)
  have h0 := BoxDerivative.zero_mem d n
  exact hfin ((lattice d).induce (cubes d n)) ⟨0,h0⟩
    (fun x => (card_neighborFinset_le (cubes d n) x).trans hD)

/-- The nearest-neighbour comparison with the exact degree bound `2*d`. -/
theorem tilt {p q : unitInterval} {k : ℕ} (ht : Summable (realKernel d p))
    (hfin : FiniteBound (2*d) k p q) :
    volumeTail d q k ≤ 2 * volumeTail d p k +
      2 * ((q:ℝ)-p)^2 / ((q:ℝ)*(1-q)) * (2*(d:ℝ)) * susceptibility d p := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using volumeTail_le_of_finite ht le_rfl hfin

end PercolationIR.TiltBox
