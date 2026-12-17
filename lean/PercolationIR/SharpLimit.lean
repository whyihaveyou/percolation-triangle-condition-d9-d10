import PercolationIR.LatticeCore
import PercolationIR.ExitPath

/-! # From finite escape events to the infinite cluster

All finite sets are ordered by inclusion. The events of reaching their
complements decrease to infinitude of the root cluster. For a fixed set
containing the origin, a path stopped on first exit stays in the induced
graph obtained by adding one layer of neighbours.
-/

noncomputable section
open Filter Topology MeasureTheory SimpleGraph
open scoped Classical
namespace PercolationIR.SharpLimit
open BoxExhaustion BernoulliCluster LatticeApplication FirstEdgeFinite

variable {d : ℕ}

/-- The open cluster of the origin reaches a vertex outside `S`. -/
def out (d : ℕ) (S : Finset (Site d)) : Set (BernoulliCluster.Ω d) :=
  {ω | ∃ y, y ∉ S ∧ y ∈ BernoulliCluster.cluster d ω 0}

theorem measurable_out (S : Finset (Site d)) : MeasurableSet (out d S) := by
  have he : out d S = ⋃ y : {y : Site d // y ∉ S}, event (lattice d) 0 y.val := by
    ext ω
    constructor
    · rintro ⟨y, hy, hw⟩
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hw⟩
    · intro hw
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hw
      exact ⟨y.val, y.property, hy⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurable_event _ _ _

theorem out_antitone (d : ℕ) : Antitone (out d) := by
  rintro S T hST ω ⟨y, hy, hw⟩
  exact ⟨y, fun h => hy (hST h), hw⟩

/-- A finite cluster is itself contained in one of the indexing sets. -/
theorem iInter_out (d : ℕ) : (⋂ S, out d S) =
    {ω | (BernoulliCluster.cluster d ω 0).Infinite} := by
  ext ω
  rw [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h hf
    obtain ⟨y, hy, hw⟩ := h hf.toFinset
    exact hy (hf.mem_toFinset.mpr hw)
  · intro h S
    obtain ⟨y, hy, hout⟩ := h.exists_notMem_finset S
    exact ⟨y, hout, hy⟩

/-- Continuity from above on the directed family of all finite vertex sets. -/
theorem out_limit (d : ℕ) (q : unitInterval) :
    Tendsto (fun S => (μ d q).real (out d S)) atTop (𝓝 (theta d q)) := by
  have ht := tendsto_measure_iInter_atTop (μ := μ d q) (s := out d)
    (fun S => (measurable_out S).nullMeasurableSet) (out_antitone d) ⟨∅, measure_ne_top _ _⟩
  rw [iInter_out] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- The numerical lower bound survives the limit unchanged. -/
theorem le_theta_of_out {q : unitInterval} {c : ℝ}
    (h : ∀ S : Finset (Site d), 0 ∈ S → c ≤ (μ d q).real (out d S)) : c ≤ theta d q := by
  refine ge_of_tendsto (out_limit d q) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset (Site d))] with S hS
  exact h S (Finset.singleton_subset_iff.mp hS)

theorem theta_pos_of_out {q : unitInterval} {c : ℝ} (hc : 0 < c)
    (h : ∀ S : Finset (Site d), 0 ∈ S → c ≤ (μ d q).real (out d S)) : 0 < theta d q :=
  hc.trans_le (le_theta_of_out h)

theorem critical_le_of_out {q : unitInterval} {c : ℝ} (hc : 0 < c)
    (h : ∀ S : Finset (Site d), 0 ∈ S → c ≤ (μ d q).real (out d S)) : critical d ≤ q :=
  sInf_le (s := {p : unitInterval | 0 < theta d p}) (theta_pos_of_out hc h)

section Layer

/-- Add exactly the exterior endpoints of the nearest-neighbour boundary. -/
def enlarge (S : Finset (Site d)) : Finset (Site d) :=
  S ∪ (ExitPath.boundary S).image Prod.snd

variable {S : Finset (Site d)}

theorem subset_enlarge (S : Finset (Site d)) : S ⊆ enlarge S := Finset.subset_union_left

theorem neighbor_mem_enlarge {a b : Site d} (ha : a ∈ S) (hab : (lattice d).Adj a b) :
    b ∈ enlarge S := by
  by_cases hb : b ∈ S
  · exact subset_enlarge S hb
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a,b), ExitPath.mem_boundary.mpr ⟨ha, hb, hab⟩, rfl⟩)

theorem mem_enlarge {b : Site d} :
    b ∈ enlarge S ↔ b ∈ S ∨ ∃ a ∈ S, (lattice d).Adj a b := by
  constructor
  · intro hb
    rcases Finset.mem_union.mp hb with h | h
    · exact .inl h
    obtain ⟨⟨a, y⟩, hay, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha, _, hadj⟩ := ExitPath.mem_boundary.mp hay
    exact .inr ⟨a, ha, hadj⟩
  · exact fun h => h.elim (fun hb => subset_enlarge S hb)
      (fun ⟨_, ha, hab⟩ => neighbor_mem_enlarge ha hab)

/-- Free boundary on the enlarged set, with no identification of vertices. -/
abbrev graph (S : Finset (Site d)) : SimpleGraph (enlarge S) :=
  (lattice d).induce (enlarge S : Set (Site d))

def root (S : Finset (Site d)) (h0 : 0 ∈ S) : ↥(enlarge S) :=
  ⟨0, subset_enlarge S h0⟩

@[simp] theorem root_val (h0 : 0 ∈ S) : (root S h0).val = 0 := rfl

/-- The target set in the induced graph consists of the added vertices. -/
def outer (S : Finset (Site d)) : Set ↥(enlarge S) := {y | y.val ∉ S}

@[simp] theorem mem_outer (y : ↥(enlarge S)) : y ∈ outer S ↔ y.val ∉ S := Iff.rfl

theorem root_notMem_outer (h0 : 0 ∈ S) : root S h0 ∉ outer S :=
  fun h => (mem_outer _).mp h h0

/-- Every lattice exit from a set avoiding the target is represented in the
finite graph. This supplies the coverage hypothesis of the finite-set sum. -/
theorem cover_of_disjoint {A : Set ↥(enlarge S)} (h : Disjoint A (outer S)) :
    ∀ x ∈ A, ∀ y : Site d, (lattice d).Adj x.val y → y ∈ enlarge S := by
  intro x hx y hxy
  have hin : x.val ∈ S := by
    by_contra hout
    exact Set.disjoint_left.mp h hx ((mem_outer x).mpr hout)
  exact neighbor_mem_enlarge hin hxy

/-- Finite event for the differentiation step, evaluated on finite bits. -/
def finiteOut (S : Finset (Site d)) (h0 : 0 ∈ S)
    (η : Config (Sym2 ↥(enlarge S))) : Prop :=
  ∃ y ∈ outer S, conn (graph S) (root S h0) y η

/-- Stop a witnessing full-space walk at the first step leaving `S`. -/
theorem out_iff_box (h0 : 0 ∈ S) (ω : Ω d) :
    ω ∈ out d S ↔ ∃ y ∈ outer S, ω ∈ boxEvent (lattice d) (enlarge S) 0 y.val := by
  constructor
  · rintro ⟨x, hx, ⟨w⟩⟩
    obtain ⟨a, b, ha, hb, u, hab, _, hu, _⟩ :=
      ExitPath.first_exit (S := (S : Set (Site d))) w h0 hx
    have ha' : a ∈ enlarge S := subset_enlarge S ha
    have hb' : b ∈ enlarge S := neighbor_mem_enlarge (S := S) ha hab.1
    have hed : ((openGraph (lattice d) ω).induce (enlarge S : Set (Site d))).Adj
        ⟨a, ha'⟩ ⟨b, hb'⟩ := hab
    refine ⟨⟨b, hb'⟩, (mem_outer _).mpr hb, subset_enlarge S h0, hb', ?_⟩
    exact Reachable.trans ⟨u.induce (enlarge S : Set (Site d))
      (fun y hy => subset_enlarge S (hu y hy))⟩ hed.reachable
  · rintro ⟨y, hy, hw⟩
    exact ⟨y.val, (mem_outer y).mp hy, boxEvent_subset _ _ _ _ hw⟩

/-- Every finite unordered pair reads its own ambient bit. -/
theorem out_eq_preimage (h0 : 0 ∈ S) :
    out d S = (fun ω : Ω d => fun e : Sym2 ↥(enlarge S) => ω (Sym2.map Subtype.val e)) ⁻¹'
      {η | finiteOut S h0 η} := by
  ext ω
  rw [out_iff_box h0]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  exact Set.ext_iff.mp (boxEvent_eq_preimage (lattice d) (enlarge S) (root S h0) y) ω

/-- Exact agreement with the explicit finite product sum at every parameter. -/
theorem out_eq_prob (h0 : 0 ∈ S) (q : unitInterval) :
    (μ d q).real (out d S) = prob q (finiteOut S h0) := by
  rw [out_eq_preimage h0]
  have hp := law_pull q (Sym2.map.injective (Subtype.val_injective (p := (· ∈ enlarge S))))
  rw [hp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  exact law_finite q (finiteOut S h0)

end Layer

/-- Direct interface for a uniform bound obtained from finite differentiation. -/
theorem of_finiteOut {q : unitInterval} {c : ℝ} (hc : 0 < c)
    (h : ∀ (S : Finset (Site d)) (h0 : 0 ∈ S), c ≤ prob q (finiteOut S h0)) :
    c ≤ theta d q ∧ critical d ≤ q := by
  have ho (S : Finset (Site d)) (h0 : 0 ∈ S) : c ≤ (μ d q).real (out d S) := by
    rw [out_eq_prob h0]
    exact h S h0
  exact ⟨le_theta_of_out ho, critical_le_of_out hc ho⟩

end PercolationIR.SharpLimit
