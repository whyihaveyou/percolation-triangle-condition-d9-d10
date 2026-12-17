import PercolationIR.BoxExhaustion
import PercolationIR.ClusterResampling
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Oriented exits along a finite exhaustion

All three connections are tested on the same configuration. The oriented
exit can disappear when an enlarged box connects `r` to `t`. For each
configuration the three connection tests stabilize separately, which gives
convergence of the indicator and hence of its probability.
-/

noncomputable section
open scoped Classical
open Filter Topology SimpleGraph MeasureTheory
namespace PercolationIR.OrientedLimit
open FirstEdgeFinite BoxExhaustion PivotalBridge ClusterResampling

variable {V : Type*}

/-- Free boundary, using the ambient bits. The order of the vertices agrees
with `PivotalBridge.oriented`. -/
def boxOriented (H : SimpleGraph V) (S : Set V) (r t a b : V) : Set (Config (Sym2 V)) :=
  (boxEvent H S r a ∩ boxEvent H S b t) \ boxEvent H S r t

/-- The full-graph exit in one sample, with no forced edge. -/
def fullOriented (H : SimpleGraph V) (r t a b : V) : Set (Config (Sym2 V)) :=
  {ω | oriented H r t a b ω}

theorem fullOriented_eq (H : SimpleGraph V) (r t a b : V) :
    fullOriented H r t a b = (event H r a ∩ event H b t) \ event H r t := by
  ext ω
  simp only [fullOriented, oriented, event, Set.mem_ofPred_eq, Set.mem_sdiff,
    Set.mem_inter_iff, and_assoc]

theorem boxOriented_eq_empty (H : SimpleGraph V) {S : Set V} {r t a b : V}
    (h : ¬ (r ∈ S ∧ t ∈ S ∧ a ∈ S ∧ b ∈ S)) : boxOriented H S r t a b = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ω ⟨⟨⟨hr, ha, _⟩, ⟨hb, ht, _⟩⟩, _⟩
  exact h ⟨hr, ht, ha, hb⟩

theorem measurable_boxOriented (H : SimpleGraph V) (S : Set V) [Finite S] (r t a b : V) :
    MeasurableSet (boxOriented H S r t a b) :=
  ((measurable_boxEvent H S r a).inter (measurable_boxEvent H S b t)).diff
    (measurable_boxEvent H S r t)

theorem measurable_fullOriented [Countable V] (H : SimpleGraph V) (r t a b : V) :
    MeasurableSet (fullOriented H r t a b) := by
  rw [fullOriented_eq]
  exact ((measurable_event H r a).inter (measurable_event H b t)).diff (measurable_event H r t)

/-- A positive connection has a finite witness. A negative one holds in no box. -/
theorem eventually_mem_boxEvent_iff (H : SimpleGraph V)
    (K : Set.FiniteExhaustion (Set.univ : Set V)) (x y : V) (ω : Config (Sym2 V)) :
    ∀ᶠ n in atTop, ω ∈ boxEvent H (K n) x y ↔ ω ∈ event H x y := by
  by_cases h : ω ∈ event H x y
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ((iUnion_boxEvent H K x y).symm ▸ h :
      ω ∈ ⋃ n, boxEvent H (K n) x y)
    exact (eventually_ge_atTop m).mono fun _ hmn =>
      ⟨fun _ => h, fun _ => boxEvent_mono H (K.mono hmn) x y hm⟩
  · exact Eventually.of_forall fun n =>
      ⟨fun hn => boxEvent_subset H (K n) x y hn, fun he => (h he).elim⟩

/-- Stabilization is pointwise in the configuration, including on null sets. -/
theorem eventually_mem_boxOriented_iff (H : SimpleGraph V)
    (K : Set.FiniteExhaustion (Set.univ : Set V)) (r t a b : V) (ω : Config (Sym2 V)) :
    ∀ᶠ n in atTop, ω ∈ boxOriented H (K n) r t a b ↔ ω ∈ fullOriented H r t a b := by
  rw [fullOriented_eq]
  filter_upwards [eventually_mem_boxEvent_iff H K r a ω, eventually_mem_boxEvent_iff H K b t ω,
    eventually_mem_boxEvent_iff H K r t ω] with n hra hbt hrt
  exact and_congr (and_congr hra hbt) (not_congr hrt)

/-- No condition on the initial boxes or the size of the root cluster. -/
theorem boxOriented_convergence (H : SimpleGraph V) (p : unitInterval)
    (K : Set.FiniteExhaustion (Set.univ : Set V)) (r t a b : V) :
    Tendsto (fun n => (law (Sym2 V) p).real (boxOriented H (K n) r t a b)) atTop
      (𝓝 ((law (Sym2 V) p).real (fullOriented H r t a b))) := by
  have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (law (Sym2 V) p)
    (fun n => measurable_boxOriented H (K n) r t a b) (eventually_mem_boxOriented_iff H K r t a b)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- The *same* restriction of the ambient configuration is used in all three tests. -/
theorem boxOriented_eq_preimage (H : SimpleGraph V) (S : Set V) (r t a b : S) :
    boxOriented H S r t a b = (fun ω : Config (Sym2 V) => fun e => ω (Sym2.map Subtype.val e)) ⁻¹'
      fullOriented (H.induce S) r t a b := by
  rw [boxOriented, fullOriented_eq, boxEvent_eq_preimage H S r a, boxEvent_eq_preimage H S b t,
    boxEvent_eq_preimage H S r t, Set.preimage_sdiff, Set.preimage_inter]

/-- Exact finite product probability on the induced graph, including `p = 0, 1`. -/
theorem prob_oriented_induce_eq (H : SimpleGraph V) (p : unitInterval) (S : Set V)
    [Fintype S] [DecidableEq S] (r t a b : S) :
    prob p (oriented (H.induce S) r t a b) = (law (Sym2 V) p).real (boxOriented H S r t a b) := by
  rw [boxOriented_eq_preimage]
  have hf := law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S))))
  rw [hf.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  exact (law_finite p (oriented (H.induce S) r t a b)).symm

/-- Direct limit of the finite sums on an exhaustion containing the four vertices. -/
theorem tendsto_prob_oriented_induce (H : SimpleGraph V) (p : unitInterval)
    (K : Set.FiniteExhaustion (Set.univ : Set V)) [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    {r t a b : V} (hr : ∀ n, r ∈ K n) (ht : ∀ n, t ∈ K n)
    (ha : ∀ n, a ∈ K n) (hb : ∀ n, b ∈ K n) :
    Tendsto (fun n => prob p (oriented (H.induce (K n))
      ⟨r, hr n⟩ ⟨t, ht n⟩ ⟨a, ha n⟩ ⟨b, hb n⟩)) atTop
      (𝓝 ((law (Sym2 V) p).real (fullOriented H r t a b))) := by
  simp only [prob_oriented_induce_eq]
  exact boxOriented_convergence H p K r t a b

/-- The fresh sample only needs to connect `b` to `t` off the root cluster.
Dropping that restriction gives an upper bound on each summand. -/
theorem prob_oriented_le_tau_mul [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (r t a b : V) :
    prob p (oriented H r t a b) ≤ tau H p r a * tau H p b t := by
  have hoff (K : Finset V) : tauOff H p K b t ≤ tau H p b t :=
    prob_mono hp hp' fun _ h => offConn_conn h
  rw [prob_oriented_resampled, tau, prob, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : conn H r a ω
  · rw [ite_eq_left (mem_cluster.mpr h), ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (hoff _) (mass_nonneg hp hp' ω)
  · rw [ite_eq_right (mt mem_cluster.mp h), ite_eq_right h, zero_mul]

/-- A bound by the two probabilities in the *same box*, also valid when
an endpoint is absent. No independence of the two connections is assumed. -/
theorem boxOriented_le_box_mul (H : SimpleGraph V) (p : unitInterval) (S : Set V) [Finite S]
    (r t a b : V) :
    (law (Sym2 V) p).real (boxOriented H S r t a b) ≤
      (law (Sym2 V) p).real (boxEvent H S r a) * (law (Sym2 V) p).real (boxEvent H S b t) := by
  by_cases h : r ∈ S ∧ t ∈ S ∧ a ∈ S ∧ b ∈ S
  · obtain ⟨hr, ht, ha, hb⟩ := h
    let := Fintype.ofFinite S
    have hbox := prob_oriented_le_tau_mul (H.induce S) p.property.1 p.property.2
      ⟨r, hr⟩ ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩
    rw [prob_oriented_induce_eq, tau_induce_eq, tau_induce_eq] at hbox
    exact hbox
  · rw [boxOriented_eq_empty H h, measureReal_empty]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- A single majorant independent of the finite vertex set. -/
theorem boxOriented_le_fullTau_mul (H : SimpleGraph V) (p : unitInterval) (S : Set V) [Finite S]
    (r t a b : V) :
    (law (Sym2 V) p).real (boxOriented H S r t a b) ≤ fullTau H p r a * fullTau H p b t :=
  (boxOriented_le_box_mul H p S r t a b).trans <|
    mul_le_mul (measureReal_mono (boxEvent_subset H S r a))
      (measureReal_mono (boxEvent_subset H S b t)) measureReal_nonneg measureReal_nonneg

/-- The same uniform bound directly for the finite sum used in the Russo identity. -/
theorem prob_oriented_induce_le_fullTau_mul (H : SimpleGraph V) (p : unitInterval) (S : Set V)
    [Fintype S] [DecidableEq S] (r t a b : S) :
    prob p (oriented (H.induce S) r t a b) ≤ fullTau H p r a * fullTau H p b t := by
  rw [prob_oriented_induce_eq]
  exact boxOriented_le_fullTau_mul H p S r t a b

/-- The full-graph probability has the same bound by passage to the limit. -/
theorem fullOriented_le_fullTau_mul [Countable V] (H : SimpleGraph V) (p : unitInterval)
    (r t a b : V) :
    (law (Sym2 V) p).real (fullOriented H r t a b) ≤ fullTau H p r a * fullTau H p b t := by
  let K := (Set.countable_univ : (Set.univ : Set V).Countable).finiteExhaustion
  exact le_of_tendsto (boxOriented_convergence H p K r t a b)
    (Eventually.of_forall fun n => boxOriented_le_fullTau_mul H p (K n) r t a b)

end PercolationIR.OrientedLimit
