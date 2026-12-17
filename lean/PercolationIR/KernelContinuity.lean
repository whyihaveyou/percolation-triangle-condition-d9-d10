import PercolationIR.KernelLimit
import PercolationIR.BernoulliCluster
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Two-sided continuity of lattice connectivity probabilities

Use one family of marks for all parameters and all the events. A finite
cluster at a larger parameter confines every walk from its base. Only the
marks on pairs of its vertices need to be stable. This also gives continuity
for finite Boolean combinations, including nonmonotone events.
-/

noncomputable section
open scoped Classical
open Filter Topology SimpleGraph MeasureTheory ProbabilityTheory
namespace PercolationIR.KernelContinuity
open FirstEdgeFinite BoxExhaustion KernelLimit BernoulliCluster

variable {d : ℕ} {p q : unitInterval}

/-- The only probabilistic input needed at the larger parameter. -/
def FiniteRoot (d : ℕ) (q : unitInterval) : Prop :=
  ∀ᵐ ω ∂μ d q, (rootCluster d ω).Finite

theorem finiteRoot_of_summable (h : Summable (realKernel d q)) : FiniteRoot d q := by
  rw [realKernel_eq] at h
  apply ae_finite_setOfPred_mem (μ := μ d q) (s := event (lattice d) 0)
  have hn : ∀ x, 0 ≤ kernel (lattice d) q x := fun _ => measureReal_nonneg
  have he := ENNReal.ofReal_tsum_of_nonneg hn h
  simp only [kernel, fullTau, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  rw [← he]
  exact ENNReal.ofReal_ne_top

theorem FiniteRoot.at_site (h : FiniteRoot d q) (x : Site d) :
    ∀ᵐ ω ∂μ d q, (cluster d ω x).Finite := by
  unfold FiniteRoot at h
  rw [ae_iff] at h ⊢
  exact (measure_infinite_eq_root q x).trans h

abbrev Marks (d : ℕ) := Sym2 (Site d) → unitInterval
abbrev marksLaw (d : ℕ) : Measure (Marks d) :=
  Measure.infinitePi (fun _ : Sym2 (Site d) => (volume : Measure unitInterval))

/-- The common coupling used in `KernelLimit.threshold_law`. -/
def bits (t : unitInterval) (u : Marks d) : Ω d := fun e => threshold t (u e)

theorem ae_marks_ne (d : ℕ) (p : unitInterval) :
    ∀ᵐ u ∂marksLaw d, ∀ e, u e ≠ p := by
  refine ae_all_iff.mpr fun e => ?_
  have h : ∀ᵐ v ∂(volume : Measure unitInterval), v ≠ p := by
    rw [ae_iff]
    simp
  exact (measurePreserving_eval_infinitePi
    (fun _ : Sym2 (Site d) => (volume : Measure unitInterval)) e).quasiMeasurePreserving.ae h

theorem threshold_stable {v : unitInterval} (h : v ≠ p) :
    ∀ᶠ t in 𝓝 p, threshold t v = threshold p v := by
  rcases lt_or_gt_of_ne h with hv | hv
  · filter_upwards [lt_mem_nhds hv] with t ht
    simp [threshold, hv, ht]
  · filter_upwards [gt_mem_nhds hv] with t ht
    simp [threshold, hv.not_gt, ht.not_gt]

theorem bits_graph_mono (u : Marks d) (h : p ≤ q) :
    openGraph (lattice d) (bits p u) ≤ openGraph (lattice d) (bits q u) := by
  intro a b hab
  have hu : u s(a,b) < p := by simpa [bits, threshold] using hab.2
  exact ⟨hab.1, ite_eq_left (hu.trans_le h)⟩

/-- Transfer a walk using agreement only inside a dominating cluster. -/
theorem cluster_subset_of_agree {ω η ξ : Ω d} {x : Site d}
    (h : openGraph (lattice d) ω ≤ openGraph (lattice d) ξ)
    (he : ∀ a ∈ cluster d ξ x, ∀ b ∈ cluster d ξ x, ω s(a,b) = η s(a,b)) :
    cluster d ω x ⊆ cluster d η x := by
  intro y hy
  change (openGraph (lattice d) ω).Reachable x y at hy
  change (openGraph (lattice d) η).Reachable x y
  rw [reachable_iff_reflTransGen] at hy
  induction hy with
  | refl => exact Reachable.rfl
  | @tail a b ha hab ih =>
    have hx := Reachable.mono h ((reachable_iff_reflTransGen _ _).mpr ha)
    have hb := hx.trans (Adj.reachable (h hab))
    exact ih.trans (Adj.reachable ⟨hab.1, (he a hx b hb).symm.trans hab.2⟩)

/-- A single random neighbourhood works for every target of a fixed root. -/
theorem cluster_stable (hpq : p < q) (x : Site d) {u : Marks d}
    (hf : (cluster d (bits q u) x).Finite) (hu : ∀ e, u e ≠ p) :
    ∀ᶠ t in 𝓝 p, cluster d (bits t u) x = cluster d (bits p u) x := by
  have hagree : ∀ᶠ t in 𝓝 p, ∀ a ∈ cluster d (bits q u) x,
      ∀ b ∈ cluster d (bits q u) x, bits t u s(a,b) = bits p u s(a,b) := by
    refine (eventually_all_finite hf).mpr fun a _ => ?_
    exact (eventually_all_finite hf).mpr fun b _ => threshold_stable (hu s(a,b))
  filter_upwards [gt_mem_nhds hpq, hagree] with t ht he
  exact Set.Subset.antisymm (cluster_subset_of_agree (bits_graph_mono u ht.le) he)
    (cluster_subset_of_agree (bits_graph_mono u hpq.le) fun a ha b hb => (he a ha b hb).symm)

theorem ae_cluster_stable (hpq : p < q) (hf : FiniteRoot d q) (x : Site d) :
    ∀ᵐ u ∂marksLaw d, ∀ᶠ t in 𝓝 p, cluster d (bits t u) x = cluster d (bits p u) x := by
  have hx : ∀ᵐ u ∂marksLaw d, (cluster d (bits q u) x).Finite :=
    (threshold_law (Sym2 (Site d)) q).quasiMeasurePreserving.ae (hf.at_site x)
  filter_upwards [hx, ae_marks_ne d p] with u h1 h2
  exact cluster_stable hpq x h1 h2

/-- A measurable event whose membership is locally constant at `p` for
almost every family of marks. The neighbourhood can depend on the marks. -/
structure Stable (p : unitInterval) (A : Set (Ω d)) : Prop where
  measurable : MeasurableSet A
  local_iff : ∀ᵐ u ∂marksLaw d, ∀ᶠ t in 𝓝 p, bits t u ∈ A ↔ bits p u ∈ A

variable {A B : Set (Ω d)}

theorem stable_event (hpq : p < q) (hf : FiniteRoot d q) (x y : Site d) :
    Stable p (event (lattice d) x y) := by
  refine ⟨measurable_event _ _ _, ?_⟩
  filter_upwards [ae_cluster_stable hpq hf x] with u hu
  filter_upwards [hu] with t ht
  exact Set.ext_iff.mp ht y

theorem Stable.inter (ha : Stable p A) (hb : Stable p B) : Stable p (A ∩ B) := by
  refine ⟨ha.measurable.inter hb.measurable, ?_⟩
  filter_upwards [ha.local_iff, hb.local_iff] with u hu hv
  filter_upwards [hu, hv] with t ht hs
  exact and_congr ht hs

theorem Stable.diff (ha : Stable p A) (hb : Stable p B) : Stable p (A \ B) := by
  refine ⟨ha.measurable.diff hb.measurable, ?_⟩
  filter_upwards [ha.local_iff, hb.local_iff] with u hu hv
  filter_upwards [hu, hv] with t ht hs
  exact and_congr ht (not_congr hs)

theorem Stable.compl (ha : Stable p A) : Stable p Aᶜ := by
  refine ⟨ha.measurable.compl, ?_⟩
  filter_upwards [ha.local_iff] with u hu
  exact hu.mono fun _ ht => not_congr ht

theorem Stable.union (ha : Stable p A) (hb : Stable p B) : Stable p (A ∪ B) := by
  refine ⟨ha.measurable.union hb.measurable, ?_⟩
  filter_upwards [ha.local_iff, hb.local_iff] with u hu hv
  filter_upwards [hu, hv] with t ht hs
  exact or_congr ht hs

theorem Stable.iInter {ι : Type*} [Finite ι] {E : ι → Set (Ω d)}
    (h : ∀ i, Stable p (E i)) : Stable p (⋂ i, E i) := by
  refine ⟨MeasurableSet.iInter fun i => (h i).measurable, ?_⟩
  have hall := ae_all_iff.mpr fun i => (h i).local_iff
  filter_upwards [hall] with u hu
  filter_upwards [eventually_all.mpr hu] with t ht
  simp only [Set.mem_iInter]
  exact forall_congr' ht

/-- Integrate the coupled indicator under a single probability measure. -/
theorem Stable.continuousAt (ha : Stable p A) :
    ContinuousAt (fun t : unitInterval => (μ d t).real A) p := by
  let S := fun t : unitInterval => bits (d := d) t ⁻¹' A
  have hm (t) : MeasurableSet (S t) := ha.measurable.preimage (threshold_law _ t).measurable
  let F := fun t : unitInterval => (S t).indicator (1 : Marks d → ℝ)
  have he (t) : (μ d t).real A = ∫ u, F t u ∂marksLaw d := by
    exact ((threshold_law _ t).measureReal_preimage ha.measurable.nullMeasurableSet).symm.trans
      (integral_indicator_one (hm t)).symm
  simp only [ContinuousAt, he]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := F p)
    (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun t => (measurable_one.indicator (hm t)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ S t <;> simp [F, hu]
  · filter_upwards [ha.local_iff] with u hu
    apply Filter.EventuallyEq.tendsto
    filter_upwards [hu] with t ht
    change u ∈ S t ↔ u ∈ S p at ht
    simp only [F, Set.indicator, ht]

/-- Two arbitrary endpoints, with the full neighbourhood in `unitInterval`. -/
theorem continuousAt_fullTau (hpq : p < q) (hf : FiniteRoot d q) (x y : Site d) :
    ContinuousAt (fun t => fullTau (lattice d) t x y) p :=
  (stable_event hpq hf x y).continuousAt

theorem continuousAt_fullTau_of_summable (hpq : p < q) (h : Summable (realKernel d q))
    (x y : Site d) : ContinuousAt (fun t => fullTau (lattice d) t x y) p :=
  continuousAt_fullTau hpq (finiteRoot_of_summable h) x y

/-- Difference of two finite intersections. Both families use the same
configuration, and each index type may be empty. -/
theorem continuousAt_inter_diff {ι κ : Type*} [Finite ι] [Finite κ]
    (hpq : p < q) (hf : FiniteRoot d q) (a b : ι → Site d) (c e : κ → Site d) :
    ContinuousAt (fun t => (μ d t).real
      ((⋂ i, event (lattice d) (a i) (b i)) \ (⋂ j, event (lattice d) (c j) (e j)))) p :=
  ((Stable.iInter fun i => stable_event hpq hf (a i) (b i)).diff
    (Stable.iInter fun j => stable_event hpq hf (c j) (e j))).continuousAt

/-- Oriented event in a single configuration, without assumptions on the
relative positions of the four endpoints. -/
theorem continuousAt_oriented (hpq : p < q) (hf : FiniteRoot d q) (b e x : Site d) :
    ContinuousAt (fun t => (μ d t).real
      ((event (lattice d) 0 b ∩ event (lattice d) (b + e) x) \ event (lattice d) 0 x)) p :=
  (((stable_event hpq hf 0 b).inter (stable_event hpq hf (b + e) x)).diff
    (stable_event hpq hf 0 x)).continuousAt

theorem continuousAt_oriented_of_summable (hpq : p < q) (h : Summable (realKernel d q))
    (b e x : Site d) : ContinuousAt (fun t => (μ d t).real
      ((event (lattice d) 0 b ∩ event (lattice d) (b + e) x) \ event (lattice d) 0 x)) p :=
  continuousAt_oriented hpq (finiteRoot_of_summable h) b e x

/-- Real parameter interface for any stable event, using the same clamping
convention as `BernoulliCluster.thetaReal`. -/
theorem Stable.continuousAt_real (ha : Stable p A) :
    ContinuousAt (fun r : ℝ => (μ d (Set.projIcc 0 1 zero_le_one r)).real A) (p : ℝ) := by
  have h : ContinuousAt (fun t => (μ d t).real A)
      (Set.projIcc 0 1 zero_le_one (p : ℝ)) := by
    rw [Set.projIcc_val]
    exact ha.continuousAt
  exact h.comp continuous_projIcc.continuousAt

theorem continuousAt_oriented_real (hpq : p < q) (hf : FiniteRoot d q) (b e x : Site d) :
    ContinuousAt (fun r : ℝ => (μ d (Set.projIcc 0 1 zero_le_one r)).real
      ((event (lattice d) 0 b ∩ event (lattice d) (b + e) x) \ event (lattice d) 0 x)) (p : ℝ) :=
  (((stable_event hpq hf 0 b).inter (stable_event hpq hf (b + e) x)).diff
    (stable_event hpq hf 0 x)).continuousAt_real

/-- The zero extension in `realKernel` agrees with the clamped law locally
at interior points. In particular this is ordinary two-sided continuity. -/
theorem continuousAt_realKernel (hp : 0 < (p : ℝ)) (hpq : p < q) (hf : FiniteRoot d q)
    (x : Site d) : ContinuousAt (fun r : ℝ => realKernel d r x) (p : ℝ) := by
  apply (stable_event hpq hf 0 x).continuousAt_real.congr_of_eventuallyEq
  have hp1 : (p : ℝ) < 1 := lt_of_lt_of_le (show (p : ℝ) < q from hpq) q.property.2
  filter_upwards [Ioo_mem_nhds hp hp1] with r hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  rw [Set.projIcc_of_mem _ hr', realKernel, dite_eq_left hr']
  rfl

theorem continuousAt_realKernel_of_summable (hp : 0 < (p : ℝ)) (hpq : p < q)
    (h : Summable (realKernel d q)) (x : Site d) :
    ContinuousAt (fun r : ℝ => realKernel d r x) (p : ℝ) :=
  continuousAt_realKernel hp hpq (finiteRoot_of_summable h) x

end PercolationIR.KernelContinuity
