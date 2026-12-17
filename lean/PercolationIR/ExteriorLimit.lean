import PercolationIR.ClusterResampling
import PercolationIR.DeletionLattice

/-! # Free-box limit of a directed exit with an independent exterior

Keep the test walk in a fixed finite window while exhausting the root box.
Only finitely many cluster membership tests then need to stabilize. Finite
resampling identifies the two laws at this scale. Exhausting the window gives
the infinite-volume identity. The equal-box probabilities converge by the
single-configuration formula, without a finiteness hypothesis on clusters.
-/

noncomputable section
open scoped Classical
open MeasureTheory SimpleGraph Filter Topology Set
namespace PercolationIR.ExteriorLimit
open BoxExhaustion FirstEdgeFinite BernoulliCluster DeletionLattice ClusterResampling

variable {d : ℕ}

/-- Root cluster computed using only vertices in `S`. -/
def boxRoot (S : Set (Site d)) (ω : Ω d) : Set (Site d) :=
  {y | ω ∈ boxEvent (lattice d) S 0 y}

/-- The root set is read from sample one. Both endpoints and the whole walk
in sample two must be in the undeleted part of `W`. -/
def exterior (C : Ω d → Set (Site d)) (W : Set (Site d)) (e : Site d)
    (bx : Site d × Site d) : Set (Ω d × Ω d) :=
  {z | bx.1 ∈ C z.1 ∧ z.2 ∈ boxEvent (lattice d) (W \ C z.1) (bx.1 + e) bx.2}

/-- The corresponding event before resampling, with the same walk window. -/
def single (C : Ω d → Set (Site d)) (W : Set (Site d)) (e : Site d)
    (bx : Site d × Site d) : Set (Ω d) :=
  {ω | bx.1 ∈ C ω ∧ bx.1 + e ∉ C ω ∧ ω ∈ boxEvent (lattice d) W (bx.1 + e) bx.2}

def boxSurviving (S : Set (Site d)) (e : Site d) (bx : Site d × Site d) :=
  exterior (boxRoot S) S e bx

def boxDeleted (S : Set (Site d)) (p : unitInterval) (e : Site d) (bx : Site d × Site d) : ℝ :=
  ((μ d p).prod (μ d p)).real (boxSurviving S e bx)

private theorem box_walk (S : Set (Site d)) (ω : Ω d) (u x : Site d) :
    ω ∈ boxEvent (lattice d) S u x ↔
      ∃ w : (openGraph (lattice d) ω).Walk u x, ∀ y ∈ w.support, y ∈ S := by
  constructor
  · rintro ⟨_, _, ⟨w⟩⟩
    refine ⟨w.map (SimpleGraph.Embedding.induce S).toHom, ?_⟩
    intro y hy
    erw [Walk.support_map] at hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact z.property
  · rintro ⟨w, hw⟩
    exact ⟨hw _ w.start_mem_support, hw _ w.end_mem_support, ⟨w.induce S hw⟩⟩

/-- A walk inside the root box starting outside its root component cannot
enter that component. This includes the empty walk. -/
theorem box_diff_iff {S W : Set (Site d)} (hWS : W ⊆ S) (ω : Ω d) (u x : Site d) :
    ω ∈ boxEvent (lattice d) (W \ boxRoot S ω) u x ↔
      u ∉ boxRoot S ω ∧ ω ∈ boxEvent (lattice d) W u x := by
  constructor
  · exact fun h => ⟨h.choose.2, boxEvent_mono _ sdiff_subset _ _ h⟩
  rintro ⟨hu, hw⟩
  obtain ⟨w, hw⟩ := (box_walk W ω u x).mp hw
  have hs (y : Site d) (hy : y ∈ w.support) := hWS (hw y hy)
  refine (box_walk _ ω u x).mpr ⟨w, fun y hy => ⟨hw y hy, fun h => hu ?_⟩⟩
  obtain ⟨h0, hyS, hr⟩ := h
  let v : S := ⟨y, hyS⟩
  have hv : v ∈ (w.induce S hs).support := by
    rw [Walk.support_induce]
    simpa [v] using hy
  exact ⟨h0, hs _ w.start_mem_support, hr.trans (Reachable.symm ⟨(w.induce S hs).takeUntil v hv⟩)⟩

private theorem box_agree (S : Set (Site d)) (ω η : Ω d)
    (h : ∀ u ∈ S, ∀ v ∈ S, ω s(u,v) = η s(u,v)) (u x : Site d) :
    ω ∈ boxEvent (lattice d) S u x ↔ η ∈ boxEvent (lattice d) S u x := by
  have he : (openGraph (lattice d) ω).induce S = (openGraph (lattice d) η).induce S := by
    apply SimpleGraph.ext
    funext a b
    change ((lattice d).Adj a.val b.val ∧ ω s(a.val,b.val) = true) =
      ((lattice d).Adj a.val b.val ∧ η s(a.val,b.val) = true)
    rw [h a a.property b b.property]
  simp only [boxEvent, mem_ofPred_eq, he]

/-- A finite pair of independent samples, expressed as an iterated mass sum. -/
theorem law_finite_pair {E : Type*} [Fintype E] [DecidableEq E] (p : unitInterval)
    (B : Config E → Config E → Prop) :
    ((law E p).prod (law E p)).real {z | B z.1 z.2} =
      ∑ ω, mass p ω * prob p (B ω) := by
  let s := Finset.univ.filter (fun z : Config E × Config E => B z.1 z.2)
  have hs : (s : Set (Config E × Config E)) = {z | B z.1 z.2} := by ext; simp [s]
  rw [← hs, ← sum_measureReal_singleton, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [prob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← singleton_prod_singleton, measureReal_prod_prod, law_singleton, law_singleton,
    mul_ite, mul_zero]

section Restriction
variable (S : Set (Site d))

/-- Restrict the two samples to exactly the same unordered pairs. -/
def pull (ω : Ω d) : Config (Sym2 S) := fun i => ω (Sym2.map Subtype.val i)

private def liftBits (σ : Config (Sym2 S)) : Ω d :=
  Function.extend (Sym2.map (Subtype.val : S → Site d)) σ (fun _ => false)

private theorem pull_lift (σ : Config (Sym2 S)) : pull S (liftBits S σ) = σ := by
  funext i
  exact (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S)))).extend_apply σ (fun _ => false) i

private theorem mem_boxRoot [Fintype S] (r : S) (hr : r.val = 0) (ω : Ω d) (y : S) :
    y.val ∈ boxRoot S ω ↔ y ∈ PivotalBridge.cluster ((lattice d).induce S) r (pull S ω) := by
  change ω ∈ boxEvent (lattice d) S 0 y.val ↔ _
  rw [← hr, boxEvent_eq_preimage _ _ r y, PivotalBridge.mem_cluster]
  rfl

private theorem boxRoot_eq [Fintype S] (r : S) (hr : r.val = 0) (ω η : Ω d)
    (h : PivotalBridge.cluster ((lattice d).induce S) r (pull S ω) =
      PivotalBridge.cluster ((lattice d).induce S) r (pull S η)) : boxRoot S ω = boxRoot S η := by
  ext y
  by_cases hy : y ∈ S
  · rw [mem_boxRoot S r hr ω ⟨y, hy⟩, mem_boxRoot S r hr η ⟨y, hy⟩, h]
  · exact iff_of_false (fun h => hy h.choose_spec.choose) (fun h => hy h.choose_spec.choose)

end Restriction

/-- Finite resampling in a possibly smaller walk window. -/
theorem resample_window {S W : Set (Site d)} [Fintype S] (h0 : 0 ∈ S) (hWS : W ⊆ S)
    (p : unitInterval) (e : Site d) (bx : Site d × Site d) :
    ((μ d p).prod (μ d p)).real (exterior (boxRoot S) W e bx) =
      (μ d p).real (single (boxRoot S) W e bx) := by
  let G := (lattice d).induce S
  let r : S := ⟨0,h0⟩
  let A (σ : Config (Sym2 S)) := liftBits S σ ∈ single (boxRoot S) W e bx
  let B (σ τ : Config (Sym2 S)) := A (mix (PivotalBridge.cluster G r σ) σ τ)
  have hpull : MeasurePreserving (pull S) (μ d p) (law (Sym2 S) p) :=
    law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S))))
  have hA : single (boxRoot S) W e bx = pull S ⁻¹' {σ | A σ} := by
    ext ω
    have he := boxRoot_eq S r rfl (liftBits S (pull S ω)) ω (by rw [pull_lift])
    have hw := box_agree W (liftBits S (pull S ω)) ω (by
      intro u hu v hv
      exact congrFun (pull_lift S (pull S ω)) s((⟨u,hWS hu⟩ : S), (⟨v,hWS hv⟩ : S)))
    simp only [A, single, mem_preimage, mem_ofPred_eq, he, hw]
  have hB : exterior (boxRoot S) W e bx =
      Prod.map (pull S) (pull S) ⁻¹' {z | B z.1 z.2} := by
    ext z
    let K := PivotalBridge.cluster G r (pull S z.1)
    let ξ := liftBits S (mix K (pull S z.1) (pull S z.2))
    have hξ : pull S ξ = mix K (pull S z.1) (pull S z.2) := pull_lift S _
    have he := boxRoot_eq S r rfl ξ z.1 (by rw [hξ]; exact cluster_mix G r _ _)
    have hw := box_agree (W \ boxRoot S z.1) ξ z.2 (by
      intro u hu v hv
      let a : S := ⟨u, hWS hu.1⟩
      let b : S := ⟨v, hWS hv.1⟩
      have hn : s(a,b) ∉ touching K := fun h => (touching_pair.mp h).elim
        (fun ha => hu.2 ((mem_boxRoot S r rfl z.1 a).mpr ha))
        (fun hb => hv.2 ((mem_boxRoot S r rfl z.1 b).mpr hb))
      exact (congrFun hξ s(a,b)).trans (ite_eq_right hn))
    change (bx.1 ∈ boxRoot S z.1 ∧ z.2 ∈ boxEvent _ _ _ _) ↔
      bx.1 ∈ boxRoot S ξ ∧ bx.1 + e ∉ boxRoot S ξ ∧ ξ ∈ boxEvent _ W _ _
    rw [← box_diff_iff hWS, he, hw]
  rw [hA, hB, (hpull.prod hpull).measureReal_preimage
    (Set.toFinite _).measurableSet.nullMeasurableSet,
    hpull.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet,
    law_finite_pair p B, law_finite p A]
  exact (prob_resample G r p A).symm

/-- For a box containing all four vertices this is precisely the finite
oriented probability, with the same graph and parameter as `ClusterResampling`. -/
theorem boxDeleted_eq_oriented (S : Set (Site d)) [Fintype S] [DecidableEq S]
    (p : unitInterval) (e : Site d) (bx : Site d × Site d) (h0 : 0 ∈ S)
    (hb : bx.1 ∈ S) (hu : bx.1 + e ∈ S) (hx : bx.2 ∈ S) :
    boxDeleted S p e bx = prob p (PivotalBridge.oriented ((lattice d).induce S)
      ⟨0,h0⟩ ⟨bx.2,hx⟩ ⟨bx.1,hb⟩ ⟨bx.1 + e,hu⟩) := by
  let G := (lattice d).induce S
  let r : S := ⟨0,h0⟩
  let a : S := ⟨bx.1,hb⟩
  let u : S := ⟨bx.1 + e,hu⟩
  let t : S := ⟨bx.2,hx⟩
  have hpull : MeasurePreserving (pull S) (μ d p) (law (Sym2 S) p) :=
    law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S))))
  have he : single (boxRoot S) S e bx = pull S ⁻¹' {σ | PivotalBridge.oriented G r t a u σ} := by
    ext ω
    change (ω ∈ boxEvent (lattice d) S r.val a.val ∧ ω ∉ boxEvent (lattice d) S r.val u.val ∧
      ω ∈ boxEvent (lattice d) S u.val t.val) ↔ PivotalBridge.oriented G r t a u (pull S ω)
    rw [boxEvent_eq_preimage, boxEvent_eq_preimage, boxEvent_eq_preimage,
      PivotalBridge.oriented_iff_exit, and_assoc]
    rfl
  rw [boxDeleted, boxSurviving, resample_window h0 (Set.Subset.rfl) p e bx, he,
    hpull.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet, law_finite]

/-- The explicit `tauOff` sum on the induced finite graph. -/
theorem boxDeleted_eq_tauOff (S : Set (Site d)) [Fintype S] [DecidableEq S]
    (p : unitInterval) (e : Site d) (bx : Site d × Site d) (h0 : 0 ∈ S)
    (hb : bx.1 ∈ S) (hu : bx.1 + e ∈ S) (hx : bx.2 ∈ S) :
    boxDeleted S p e bx =
      ∑ ω : Config (Sym2 S),
        let K := PivotalBridge.cluster ((lattice d).induce S) ⟨0,h0⟩ ω
        if (⟨bx.1,hb⟩ : S) ∈ K then mass p ω *
          tauOff ((lattice d).induce S) p K ⟨bx.1 + e,hu⟩ ⟨bx.2,hx⟩ else 0 := by
  rw [boxDeleted_eq_oriented S p e bx h0 hb hu hx, prob_oriented_resampled]

section Measurability
variable {C : Ω d → Set (Site d)}

theorem measurable_exterior (hC : ∀ y, MeasurableSet {ω | y ∈ C ω})
    (W : Set (Site d)) (e : Site d) (bx : Site d × Site d) :
    MeasurableSet (exterior C W e bx) := by
  have he : exterior C W e bx = ⋃ F : Finset (Site d),
      ({ω | bx.1 ∈ C ω} ∩ ⋂ y ∈ F, {ω | y ∈ C ω}ᶜ) ×ˢ
        boxEvent (lattice d) (W ∩ ↑F) (bx.1 + e) bx.2 := by
    ext z
    constructor
    · rintro ⟨hb, hw⟩
      obtain ⟨w, hw⟩ := (box_walk _ _ _ _).mp hw
      refine mem_iUnion.mpr ⟨w.support.toFinset, ⟨hb, mem_iInter₂.mpr ?_⟩,
        (box_walk _ _ _ _).mpr ⟨w, ?_⟩⟩
      · exact fun y hy => (hw y (List.mem_toFinset.mp hy)).2
      · exact fun y hy => ⟨(hw y hy).1, List.mem_toFinset.mpr hy⟩
    · intro h
      obtain ⟨F, ⟨hb, hf⟩, hw⟩ := mem_iUnion.mp h
      exact ⟨hb, boxEvent_mono (lattice d) (S := W ∩ ↑F) (T := W \ C z.1) (fun y hy => ⟨hy.1, mem_iInter₂.mp hf y hy.2⟩) _ _ hw⟩
  rw [he]
  refine MeasurableSet.iUnion fun F => ?_
  let : Finite (↥(W ∩ (F : Set (Site d)))) := (F.finite_toSet.inter_of_right W).to_subtype
  exact ((hC _).inter (MeasurableSet.biInter F.countable_toSet (fun y _ =>
    (hC y).compl))).prod (measurable_boxEvent _ _ _ _)

theorem measurable_boxSurviving (S : Set (Site d)) [Finite S] (e : Site d)
    (bx : Site d × Site d) : MeasurableSet (boxSurviving S e bx) :=
  measurable_exterior (C := boxRoot S) (fun y => measurable_boxEvent _ S 0 y) S e bx

private theorem measurable_single (hC : ∀ y, MeasurableSet {ω | y ∈ C ω})
    (W : Set (Site d)) [Finite W] (e : Site d) (bx : Site d × Site d) :
    MeasurableSet (single C W e bx) :=
  (hC _).inter ((hC _).compl.inter (measurable_boxEvent _ W _ _))

private theorem prob_limit {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {A : ℕ → Set α} {B : Set α} (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (h : ∀ z, ∀ᶠ n in atTop, z ∈ A n ↔ z ∈ B) :
    Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real B)) := by
  have lim := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n => (A n).indicator (1 : α → ℝ)) (f := B.indicator 1) (fun _ => (1 : ℝ))
    (fun n => (stronglyMeasurable_const.indicator (hA n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun z => by
      by_cases hz : z ∈ A n <;> simp [hz])
    (ae_of_all _ fun z => tendsto_nhds_of_eventually_eq ((h z).mono fun n hn => by
      simp only [Set.indicator, hn]))
  simpa only [integral_indicator_one (hA _), integral_indicator_one hB] using lim

end Measurability

section Limits
variable (L : FiniteExhaustion (univ : Set (Site d)))

private theorem eventually_conn (ω : Ω d) (a b : Site d) :
    ∀ᶠ n in atTop, ω ∈ boxEvent (lattice d) (L n) a b ↔ ω ∈ event (lattice d) a b := by
  by_cases h : ω ∈ event (lattice d) a b
  · obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_boxEvent (lattice d) L a b).symm ▸ h :
        ω ∈ ⋃ n, boxEvent (lattice d) (L n) a b)
    exact (eventually_ge_atTop i).mono fun _ hn =>
      iff_of_true (boxEvent_mono _ (L.mono hn) _ _ hi) h
  · exact Eventually.of_forall fun _ => iff_of_false (fun hs => h (boxEvent_subset _ _ _ _ hs)) h

theorem eventually_mem_boxRoot (ω : Ω d) (y : Site d) :
    ∀ᶠ n in atTop, y ∈ boxRoot (L n) ω ↔ y ∈ rootCluster d ω :=
  eventually_conn L ω 0 y

/-- Stabilization in a fixed walk window, including configurations with two
infinite clusters. The index need not be uniform in the samples. -/
theorem eventually_exterior (W : Set (Site d)) (hW : W.Finite) (e : Site d)
    (bx : Site d × Site d) (z : Ω d × Ω d) :
    ∀ᶠ n in atTop, z ∈ exterior (boxRoot (L n)) W e bx ↔ z ∈ exterior (rootCluster d) W e bx := by
  have hw : ∀ᶠ n in atTop, ∀ y ∈ W, y ∈ boxRoot (L n) z.1 ↔ y ∈ rootCluster d z.1 :=
    hW.eventually_all.mpr fun y _ => eventually_mem_boxRoot L z.1 y
  filter_upwards [hw, eventually_mem_boxRoot L z.1 bx.1] with n hn hb
  have he : W \ boxRoot (L n) z.1 = W \ rootCluster d z.1 := by
    ext y
    by_cases hy : y ∈ W
    · simp only [Set.mem_sdiff, hn y hy]
    · simp [hy]
  simp only [exterior, mem_ofPred_eq, he, hb]

/-- Exhaust the first box while keeping the walk inside a finite window. -/
theorem resample_full_window (W : Set (Site d)) (hW : W.Finite) (p : unitInterval)
    (e : Site d) (bx : Site d × Site d) :
    ((μ d p).prod (μ d p)).real (exterior (rootCluster d) W e bx) =
      (μ d p).real (single (rootCluster d) W e bx) := by
  let : Fintype W := hW.fintype
  let K := cubes d
  have hc (n : ℕ) (y : Site d) : MeasurableSet {ω | y ∈ boxRoot (K n) ω} :=
    measurable_boxEvent _ _ _ _
  have h1 := prob_limit ((μ d p).prod (μ d p))
    (fun n => measurable_exterior (hc n) W e bx)
    (measurable_exterior (C := rootCluster d) (measurable_mem d 0) W e bx)
    (eventually_exterior K W hW e bx)
  have h2 := prob_limit (μ d p) (fun n => measurable_single (hc n) W e bx)
    (measurable_single (C := rootCluster d) (measurable_mem d 0) W e bx) (fun ω => by
      filter_upwards [eventually_mem_boxRoot K ω bx.1, eventually_mem_boxRoot K ω (bx.1 + e)]
        with n hb hu
      simp only [single, mem_ofPred_eq, hb, hu])
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_inside K (hW.insert 0)] with n hn
  let := (K.finite n).fintype
  exact resample_window (hn (mem_insert _ _)) (fun y hy => hn (mem_insert_of_mem _ hy)) p e bx

/-- With the full root cluster already fixed, each surviving walk fits in
some finite window. -/
theorem eventually_surviving (e : Site d) (bx : Site d × Site d) (z : Ω d × Ω d) :
    ∀ᶠ n in atTop, z ∈ exterior (rootCluster d) (L n) e bx ↔ z ∈ surviving d e bx := by
  have hsub (n : ℕ) : z ∈ exterior (rootCluster d) (L n) e bx → z ∈ surviving d e bx := by
    rintro ⟨hb, hw⟩
    obtain ⟨w, hw⟩ := (box_walk _ _ _ _).mp hw
    exact ⟨hb, (hw _ w.start_mem_support).2, (hw _ w.end_mem_support).2,
      w, fun y hy => (hw y hy).2⟩
  by_cases h : z ∈ surviving d e bx
  · obtain ⟨hb, _, _, w, hw⟩ := h
    filter_upwards [eventually_inside L w.support.finite_toSet] with n hn
    exact ⟨hsub n, fun _ => ⟨hb, (box_walk _ _ _ _).mpr ⟨w, fun y hy => ⟨hn hy, hw y hy⟩⟩⟩⟩
  · exact Eventually.of_forall fun n => ⟨hsub n, fun hh => (h hh).elim⟩

/-- In a sample with finite first root cluster the equal-box event itself
stabilizes. The probability theorem below does not require this assumption. -/
theorem eventually_boxSurviving_of_finite (e : Site d) (bx : Site d × Site d)
    (z : Ω d × Ω d) (hf : (rootCluster d z.1).Finite) :
    ∀ᶠ n in atTop, z ∈ boxSurviving (L n) e bx ↔ z ∈ surviving d e bx := by
  have h : ∀ᶠ n in atTop, ∀ y ∈ rootCluster d z.1, y ∈ boxRoot (L n) z.1 :=
    hf.eventually_all.mpr fun y hy => (eventually_mem_boxRoot L z.1 y).mono
      fun _ hn => hn.mpr hy
  filter_upwards [h, eventually_surviving L e bx z] with n hn hw
  have he : boxRoot (L n) z.1 = rootCluster d z.1 :=
    Subset.antisymm (fun y hy => boxEvent_subset _ _ _ _ hy) (fun y hy => hn y hy)
  simp only [boxSurviving, exterior, mem_ofPred_eq, he]
  exact hw

private theorem measurable_oriented (e : Site d) (bx : Site d × Site d) :
    MeasurableSet {ω | PivotalBridge.oriented (lattice d) 0 bx.2 bx.1 (bx.1 + e) ω} :=
  (measurable_event (lattice d) 0 bx.1).inter
    ((measurable_event (lattice d) (bx.1 + e) bx.2).inter (measurable_event (lattice d) 0 bx.2).compl)

/-- For each fixed pair the infinite two-sample probability equals the
one-sample directed exit probability, even above the critical point. -/
theorem deleted_eq_oriented (p : unitInterval) (e : Site d) (bx : Site d × Site d) :
    deleted p e bx = (μ d p).real {ω | PivotalBridge.oriented (lattice d) 0 bx.2 bx.1 (bx.1 + e) ω} := by
  let K := cubes d
  have h1 := prob_limit ((μ d p).prod (μ d p))
    (fun n => measurable_exterior (C := rootCluster d) (measurable_mem d 0) (K n) e bx)
    (measurable_surviving e bx) (eventually_surviving K e bx)
  have hm := measurable_oriented e bx
  have h2 := prob_limit (μ d p)
    (fun n => measurable_single (C := rootCluster d) (measurable_mem d 0) (K n) e bx) hm
    (fun ω => by
      filter_upwards [eventually_conn K ω (bx.1 + e) bx.2] with n hn
      simp only [single, mem_ofPred_eq, hn, PivotalBridge.oriented_iff_exit, and_assoc]
      rfl)
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun n =>
    resample_full_window (K n) (K.finite n) p e bx)) h2

/-- Free boundary, both samples in the same box, any increasing finite
exhaustion. This is convergence of probabilities, not monotonicity of events. -/
theorem tendsto_boxDeleted (p : unitInterval) (e : Site d) (bx : Site d × Site d) :
    Tendsto (fun n => boxDeleted (L n) p e bx) atTop (𝓝 (deleted p e bx)) := by
  rw [deleted_eq_oriented]
  have hm := measurable_oriented e bx
  have ht := prob_limit (μ d p)
    (fun n => measurable_single (C := boxRoot (L n)) (fun y => measurable_boxEvent _ _ 0 y)
      (L n) e bx) hm (fun ω => by
      filter_upwards [eventually_mem_boxRoot L ω bx.1, eventually_mem_boxRoot L ω (bx.1 + e),
        eventually_conn L ω (bx.1 + e) bx.2] with n hb hu hx
      simp only [single, mem_ofPred_eq, hb, hu, hx, PivotalBridge.oriented_iff_exit, and_assoc]
      rfl)
  refine ht.congr' ?_
  filter_upwards [eventually_inside L (finite_singleton 0)] with n hn
  let := (L.finite n).fintype
  exact (resample_window (hn (mem_singleton _)) (Set.Subset.rfl) p e bx).symm

theorem tendsto_cubeDeleted (p : unitInterval) (e b x : Site d) :
    Tendsto (fun n => boxDeleted (cubes d n) p e (b,x)) atTop (𝓝 (deleted p e (b,x))) :=
  tendsto_boxDeleted (cubes d) p e (b,x)

end Limits
end PercolationIR.ExteriorLimit
