import PercolationIR.BoxExhaustion
import PercolationIR.FiniteBK

/-! The finite powerset probabilities agree with marginals of the ambient
Bernoulli product law. A countable exhaustion suffices for all events
certified by a finite set of open coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace PercolationIR.ActiveLaw
open BoxExhaustion FirstEdgeFinite FiniteBK
variable {E : Type*}

def active (s : Finset E) (ω : Config E) : Set E := {e | e ∈ s ∧ ω e = true}

def patternSet (s : Finset E) (v : Config s) : Set E :=
  {e | ∃ h : e ∈ s, v ⟨e,h⟩ = true}

def encode (s w : Finset E) : Config s := fun e => decide (e.val ∈ w)

theorem pattern_encode {s w : Finset E} (hw : w ⊆ s) : patternSet s (encode s w) = ↑w := by
  ext e
  simp only [patternSet, encode, Set.mem_ofPred_eq, decide_eq_true_eq, Finset.mem_coe]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨hw h,h⟩⟩

theorem mass_encode (p : ℝ) (s w : Finset E) : mass p (encode s w) = weight p s w := by
  rw [mass, weight, Finset.univ_eq_attach, ← Finset.prod_attach s]
  exact Finset.prod_congr rfl fun i _ => by simp [factor, encode]

theorem finite_eq (p : ℝ) (s : Finset E) (A : Set E → Prop) :
    probOn p s A = prob p (fun v => A (patternSet s v)) := by
  unfold probOn prob
  refine Finset.sum_bij (fun w _ => encode s w) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u hu v hv he
    have hh := congrArg (patternSet s) he
    rw [pattern_encode (Finset.mem_powerset.mp hu), pattern_encode (Finset.mem_powerset.mp hv)] at hh
    exact Finset.coe_injective hh
  · intro v _
    let w := s.filter fun e => e ∈ patternSet s v
    refine ⟨w, Finset.mem_powerset.mpr (Finset.filter_subset ..), ?_⟩
    funext e
    have he : e.val ∈ w ↔ v e = true := by
      refine ⟨fun h => ?_, fun h => Finset.mem_filter.mpr ⟨e.property, e.property, h⟩⟩
      obtain ⟨_,hh⟩ := (Finset.mem_filter.mp h).2
      exact hh
    apply Bool.eq_iff_iff.mpr
    simpa only [encode, decide_eq_true_eq] using he
  · intro w hw
    simp only [pattern_encode (Finset.mem_powerset.mp hw), mass_encode]

theorem cylinder (p : unitInterval) (s : Finset E) (A : Set E → Prop) :
    (law E p).real {ω | A (active s ω)} = probOn p s A := by
  let π : Config E → Config s := fun ω e => ω e.val
  let B : Set (Config s) := {v | A (patternSet s v)}
  have he : {ω | A (active s ω)} = π ⁻¹' B := by
    ext ω
    change A (active s ω) ↔ A (patternSet s (π ω))
    have eq : active s ω = patternSet s (π ω) := by
      ext e
      simp [active,patternSet,π]
    rw [eq]
  have hf : MeasurePreserving π (law E p) (law s p) := law_pull p Subtype.val_injective
  rw [he, hf.measureReal_preimage (Set.toFinite B).measurableSet.nullMeasurableSet, finite_eq]
  exact law_finite p _

/-- This event only asks for a finite open subset on which `A` holds. -/
def certified (A : Set E → Prop) : Set (Config E) :=
  {ω | ∃ s : Finset E, (∀ e ∈ s, ω e = true) ∧ A s}

theorem active_subset (s : Finset E) (A : Set E → Prop) :
    {ω | A (active s ω)} ⊆ certified A := by
  intro ω h
  exact ⟨s.filter (fun e => ω e = true), fun e he => (Finset.mem_filter.mp he).2,
    by rw [Finset.coe_filter]; exact h⟩

theorem certified_bound [Countable E] {A : Set E → Prop} (hA : Increasing A) (p : unitInterval)
    (c : ℝ) (h : ∀ s, probOn p s A ≤ c) : (law E p).real (certified A) ≤ c := by
  let K := (Set.countable_univ (α := E)).finiteExhaustion
  let s := fun n => (K.finite n).toFinset
  let C := fun n => {ω | A (active (s n) ω)}
  have hm : Monotone C := by
    intro m n hmn ω hw
    exact hA (fun _ he => ⟨Set.Finite.toFinset_mono (K.mono hmn) he.1,he.2⟩) hw
  have hc : certified A ⊆ ⋃ n, C n := by
    rintro ω ⟨w,hop,hw⟩
    obtain ⟨n,hn⟩ := (eventually_inside K w.finite_toSet).exists
    exact Set.mem_iUnion.mpr ⟨n,hA (fun e he => ⟨(K.finite n).mem_toFinset.mpr (hn he),hop e he⟩) hw⟩
  have ht := tendsto_measure_iUnion_atTop (μ := law E p) hm
  refine (measureReal_mono hc).trans (le_of_tendsto' ((ENNReal.tendsto_toReal
    (measure_ne_top _ _)).comp ht) fun n => ?_)
  change (law E p).real {ω | A (active (s n) ω)} ≤ c
  rw [cylinder]
  exact h _

theorem finite_le (p : unitInterval) (s : Finset E) (A : Set E → Prop) :
    probOn p s A ≤ (law E p).real (certified A) := by
  rw [← cylinder]
  exact measureReal_mono (active_subset _ _)

theorem bk [Countable E] {A B : Set E → Prop} (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (ha : Increasing A) (hb : Increasing B) :
    (law E p).real (certified (DisjointOccur A B)) ≤
      (law E p).real (certified A) * (law E p).real (certified B) := by
  refine certified_bound (increasing_disjointOccur _ _) p _ fun s => ?_
  exact (probOn_bk p.property.1 hp s ha hb).trans (mul_le_mul (finite_le p s A)
    (finite_le p s B) (probOn_nonneg p.property.1 p.property.2 s B) measureReal_nonneg)

theorem bk_three [Countable E] {A B C : Set E → Prop} (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (ha : Increasing A) (hb : Increasing B) (hc : Increasing C) :
    (law E p).real (certified (DisjointOccurThree A B C)) ≤
      (law E p).real (certified A) * (law E p).real (certified B) * (law E p).real (certified C) := by
  rw [disjointOccurThree_eq]
  exact (bk p hp (increasing_disjointOccur _ _) hc).trans
    (mul_le_mul_of_nonneg_right (bk p hp ha hb) measureReal_nonneg)

end PercolationIR.ActiveLaw
