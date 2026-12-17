import PercolationIR.BoxExhaustion
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Parameter dependence of the Bernoulli two-point function

A uniform mark on each unordered pair couples all parameters. Continuity of
finite probabilities and exhaustion by free boxes then give left continuity
of the unrestricted two-point function at every parameter in `(0,1]`.
-/

noncomputable section
open scoped Classical
open Filter Topology SimpleGraph MeasureTheory ProbabilityTheory
namespace PercolationIR.KernelLimit
open FirstEdgeFinite BoxExhaustion

/-- Real-parameter version for the window and limit interfaces. -/
def realKernel (d : ℕ) (p : ℝ) : Site d → ℝ :=
  if hp : p ∈ Set.Icc (0 : ℝ) 1 then kernel (lattice d) ⟨p, hp⟩ else 0

theorem realKernel_eq (d : ℕ) (p : unitInterval) :
    realKernel d p = kernel (lattice d) p := by
  rw [realKernel, dite_eq_left p.property]

/-- Every event on a finite family of bits is a finite sum of products of
`p` and `1-p`. Its polynomial expression is continuous on all of `ℝ`. -/
theorem continuous_prob {E : Type*} [Fintype E] [DecidableEq E] (A : Config E → Prop) :
    Continuous (fun p : ℝ => prob p A) := by
  unfold prob
  refine continuous_finsetSum _ fun ω _ => ?_
  by_cases h : A ω
  · simp only [ite_eq_left h, mass]
    refine continuous_finsetProd _ fun i _ => ?_
    cases ω i
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  · simp only [ite_eq_right h]
    exact continuous_const

theorem continuous_tau {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (x y : V) :
    Continuous (fun p : ℝ => tau H p x y) := continuous_prob (conn H x y)

/-- A bit opens exactly when its uniform mark is below the parameter. -/
def threshold (p u : unitInterval) : Bool := if u < p then true else false

theorem measurable_threshold (p : unitInterval) : Measurable (threshold p) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem threshold_map (p : unitInterval) :
    Measure.map (threshold p) volume = bernoulliMeasure true false p := by
  let : Zero Bool := ⟨false⟩
  have h := (hasLaw_indicator_bernoulliMeasure true
    (measurableSet_Iio (a := p)).nullMeasurableSet (P := volume)).map_eq
  have hv : (volume : Measure unitInterval).real (Set.Iio p) = (p : ℝ) := by
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal p.property.1]
  have hi : (Set.Iio p).indicator (fun _ => true) = threshold p := by
    funext u
    by_cases hu : u < p <;> simp [threshold, Set.indicator, hu]
    rfl
  rw [hi] at h
  exact h.trans (congrArg (bernoulliMeasure true false) (Subtype.ext hv))

/-- Apply the same threshold to all independent marks. The image measure is
exactly the product law from `BoxExhaustion`. -/
theorem threshold_law (E : Type*) (p : unitInterval) :
    MeasurePreserving (fun u : E → unitInterval => fun e => threshold p (u e))
      (Measure.infinitePi (fun _ : E => (volume : Measure unitInterval))) (law E p) where
  measurable := Measurable.of_eval fun e => (measurable_threshold p).comp (measurable_pi_apply e)
  map_eq := by
    rw [Measure.infinitePi_map_pi _ (f := fun _ => threshold p) (fun _ => measurable_threshold p)]
    simp only [threshold_map, law]

/-- Monotone coupling at any two parameters on the full countable graph. -/
theorem fullTau_mono {V : Type*} [Countable V] (H : SimpleGraph V) (x y : V)
    {p q : unitInterval} (hpq : p ≤ q) : fullTau H p x y ≤ fullTau H q x y := by
  have hm := measurable_event H x y
  unfold fullTau
  rw [← (threshold_law _ p).measureReal_preimage hm.nullMeasurableSet,
    ← (threshold_law _ q).measureReal_preimage hm.nullMeasurableSet]
  refine measureReal_mono ?_
  intro u hu
  have h : openGraph H (fun e => threshold p (u e)) ≤
      openGraph H (fun e => threshold q (u e)) := by
    intro a b hab
    refine ⟨hab.1, ?_⟩
    have hp : u s(a, b) < p := by simpa [threshold] using hab.2
    exact ite_eq_left (hp.trans_le hpq)
  exact Reachable.mono h hu

/-- Parameter monotonicity for the explicit finite product sum. -/
theorem tau_mono {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (x y : V)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : tau H p x y ≤ tau H q x y := by
  simpa only [fullTau_finite] using fullTau_mono H x y
    (p := ⟨p, hp, hpq.trans hq⟩) (q := ⟨q, hp.trans hpq, hq⟩) hpq

theorem realKernel_mono (d : ℕ) (x : Site d) :
    MonotoneOn (fun p => realKernel d p x) (Set.Icc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  change realKernel d p x ≤ realKernel d q x
  simp only [realKernel, dite_eq_left hp, dite_eq_left hq]
  exact fullTau_mono (lattice d) 0 x hpq

/-- Every strict lower bound at `c` is witnessed by a single finite box.
That same box gives a continuous minorant throughout the parameter interval. -/
theorem exists_finite_lower {V : Type*} (H : SimpleGraph V)
    (K : Set.FiniteExhaustion (Set.univ : Set V)) (c : unitInterval) (x y : V)
    {a : ℝ} (ha : a < fullTau H c x y) :
    ∃ f : ℝ → ℝ, Continuous f ∧ a < f c ∧ ∀ p : unitInterval, f p ≤ fullTau H p x y := by
  have hbox := (box_convergence H c K x y).2.eventually_const_lt ha
  have hxy := eventually_inside K ((Set.finite_singleton y).insert x)
  obtain ⟨n, hn, hmem⟩ := (hbox.and hxy).exists
  let u : K n := ⟨x, hmem (Set.mem_insert _ _)⟩
  let v : K n := ⟨y, hmem (Set.mem_insert_of_mem _ (Set.mem_singleton y))⟩
  let : Fintype (K n) := Fintype.ofFinite _
  refine ⟨_, continuous_tau (H.induce (K n)) u v, ?_, ?_⟩
  · rw [tau_induce_eq]
    exact hn
  · intro p
    rw [tau_induce_eq]
    exact measureReal_mono (boxEvent_subset H (K n) x y)

/-- Left continuity at every positive parameter up to and including `1`.
Only monotonicity is needed for the upper bound. For the lower bound, fix
a box at `pc` first and keep it fixed as `p` varies. -/
theorem leftLimit {d : ℕ} {pc : ℝ} (hc : 0 < pc) (hc1 : pc ≤ 1) (x : Site d) :
    Tendsto (fun p => realKernel d p x) (𝓝[<] pc) (𝓝 (realKernel d pc x)) := by
  let c : unitInterval := ⟨pc, hc.le, hc1⟩
  have hi : ∀ᶠ p in 𝓝[<] pc, p ∈ Set.Ioo (0 : ℝ) pc := Ioo_mem_nhdsLT hc
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have heq : realKernel d pc = kernel (lattice d) c := realKernel_eq d c
    rw [heq] at ha
    obtain ⟨f, hf, hfc, hle⟩ := exists_finite_lower (lattice d) (cubes d) c 0 x ha
    have hv : ∀ᶠ p in 𝓝[<] pc, a < f p :=
      eventually_nhdsWithin_of_eventually_nhds ((hf.tendsto pc).eventually_const_lt hfc)
    filter_upwards [hi, hv] with p hp hfp
    let q : unitInterval := ⟨p, hp.1.le, hp.2.le.trans hc1⟩
    have hq : realKernel d p = kernel (lattice d) q := realKernel_eq d q
    rw [hq]
    exact hfp.trans_le (hle q)
  · intro a ha
    filter_upwards [hi] with p hp
    exact (realKernel_mono d x ⟨hp.1.le, hp.2.le.trans hc1⟩ ⟨hc.le, hc1⟩ hp.2.le).trans_lt ha

/-- An open adjacent bond is a one-step witness of connectivity. -/
theorem adjacent_lower {V : Type*} {H : SimpleGraph V} {x y : V} (p : unitInterval)
    (hxy : H.Adj x y) : (p : ℝ) ≤ fullTau H p x y := by
  have hm := measurePreserving_eval_infinitePi
    (fun _ : Sym2 V => bernoulliMeasure true false p) s(x, y)
  calc
    (p : ℝ) = (bernoulliMeasure true false p).real {true} :=
      (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp)).symm
    _ = (law (Sym2 V) p).real (Function.eval s(x, y) ⁻¹' {true}) :=
      (hm.measureReal_preimage (measurableSet_singleton _).nullMeasurableSet).symm
    _ ≤ fullTau H p x y := by
      refine measureReal_mono ?_
      intro ω hω
      exact (show (openGraph H ω).Adj x y from ⟨hxy, hω⟩).reachable

theorem neighbour_lower {d : ℕ} (p : unitInterval) (i : Fin d) :
    (p : ℝ) ≤ kernel (lattice d) p (axis i) := by
  apply adjacent_lower
  rw [lattice_adj, sub_zero, mem_directions]
  exact .inl ⟨i, rfl⟩

end PercolationIR.KernelLimit
