import PercolationIR.PathBK

/-! # Harris comparison after choosing the first open path

A candidate is represented by its finite set of unordered edge labels. Candidates
may overlap. Pinning a chosen candidate open leaves a decreasing condition on the
other coordinates. An increasing event insensitive to the pinned edges therefore
has probability at most its original probability after selection. We first prove
the comparison in finite product sums, then pass to finite-witness events under
the countable ambient Bernoulli law. No upper bound of `1/2` on `p` is needed.
-/

noncomputable section
open Filter Topology MeasureTheory SimpleGraph
open scoped Classical
namespace PercolationIR.FirstPathHarris
open FirstEdgeFinite FiniteBK ActiveLaw BoxExhaustion

variable {E : Type*}

/-- A decreasing event on open subsets of the label space. -/
def Decreasing (D : Set E → Prop) : Prop :=
  ∀ ⦃u v : Set E⦄, u ⊆ v → D v → D u

/-- The event is unaffected by setting every label of `P` to open. -/
def Outside (P : Finset E) (B : Set E → Prop) : Prop :=
  ∀ u, B ((P : Set E) ∪ u) ↔ B u

/-- The only algebra in the one-coordinate Harris induction. -/
private theorem mix_le {p a b c d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : b ≤ a) (hc : c ≤ d) :
    (1-p)*(a*c) + p*(b*d) ≤ ((1-p)*a + p*b)*((1-p)*c + p*d) := by
  have h := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1))
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc))
  linarith only [h]

/-- Mixed Harris inequality, proved by induction on the finite active set. -/
theorem probOn_harris {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset E)
    {D B : Set E → Prop} (hd : Decreasing D) (hb : Increasing B) :
    probOn p s (fun u => D u ∧ B u) ≤ probOn p s D * probOn p s B := by
  induction s using Finset.induction_on generalizing D B with
  | empty =>
    by_cases h : D ∅ <;> by_cases h' : B ∅ <;> simp [probOn_empty, h, h']
  | @insert e s he ih =>
    have hd' : Decreasing (sectionOne e D) :=
      fun _ _ h => hd (Set.insert_subset_insert h)
    have h₀ := ih hd hb
    have h₁ := ih hd' (increasing_sectionOne e hb)
    have da : probOn p s (sectionOne e D) ≤ probOn p s D :=
      probOn_mono hp hp1 s (fun u => hd (Set.subset_insert e u))
    have db : probOn p s B ≤ probOn p s (sectionOne e B) :=
      probOn_mono hp hp1 s (fun u => hb (Set.subset_insert e u))
    simp only [probOn_insert p he]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left h₁ hp)).trans (mix_le hp hp1 da db)

/-- One open bit has cost `p`. Its value is set to `true` in the event on the right. -/
private theorem probOn_pin_one (p : ℝ) {s : Finset E} {e : E} (he : e ∈ s)
    (A : Set E → Prop) :
    probOn p s (fun u => e ∈ u ∧ A u) = p * probOn p s (sectionOne e A) := by
  have hn := Finset.notMem_erase e s
  have hz : probOn p (s.erase e) (fun u => e ∈ u ∧ A u) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    exact ite_eq_right (fun h => hn (Finset.mem_powerset.mp hw h.1))
  have ho : sectionOne e (fun u => e ∈ u ∧ A u) = sectionOne e A := by
    funext u
    simp [sectionOne]
  have hi : sectionOne e (sectionOne e A) = sectionOne e A := by
    funext u
    simp [sectionOne]
  rw [← Finset.insert_erase he, probOn_insert p hn, probOn_insert p hn, hz, ho, hi]
  ring

/-- For an arbitrary event, remove the cost of opening all of `P` exactly. -/
theorem probOn_pin (p : ℝ) {s P : Finset E} (hP : P ⊆ s) (A : Set E → Prop) :
    probOn p s (fun u => (P : Set E) ⊆ u ∧ A u) =
      p ^ P.card * probOn p s (fun u => A ((P : Set E) ∪ u)) := by
  induction P using Finset.induction_on generalizing A with
  | empty => simp
  | @insert e P he ih =>
    obtain ⟨hes, hPs⟩ := Finset.insert_subset_iff.mp hP
    have eq : sectionOne e (fun u => (P : Set E) ⊆ u ∧ A u) =
        (fun u => (P : Set E) ⊆ u ∧ sectionOne e A u) := by
      funext u
      exact propext (and_congr (Set.subset_insert_iff_of_notMem (show e ∉ (P : Set E) from he))
        Iff.rfl)
    simp only [Finset.coe_insert, Set.insert_subset_iff, and_assoc]
    rw [probOn_pin_one p hes, eq, ih hPs, Finset.card_insert_of_notMem he, pow_succ', mul_assoc]
    simp only [sectionOne, Set.insert_union]

/-- No earlier candidate is fully open. Earlier candidates may share labels with `P`. -/
def noneOpen (earlier : Finset (Finset E)) (u : Set E) : Prop :=
  ∀ Q ∈ earlier, ¬ (Q : Set E) ⊆ u

/-- First-open selection as a predicate on the set of open labels. -/
def first (P : Finset E) (earlier : Finset (Finset E)) (u : Set E) : Prop :=
  (P : Set E) ⊆ u ∧ noneOpen earlier u

theorem decreasing_noneOpen (earlier : Finset (Finset E)) : Decreasing (noneOpen earlier) :=
  fun _ _ huv hv Q hQ ho => hv Q hQ (ho.trans huv)

/-- The cost of `P` cancels out of the mixed Harris inequality. This also
covers a decreasing condition other than failure of earlier candidates. -/
theorem probOn_pinned_harris {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {s P : Finset E} (hP : P ⊆ s) {D B : Set E → Prop}
    (hd : Decreasing D) (hb : Increasing B) (hout : Outside P B) :
    probOn p s (fun u => ((P : Set E) ⊆ u ∧ D u) ∧ B u) ≤
      probOn p s (fun u => (P : Set E) ⊆ u ∧ D u) * probOn p s B := by
  have hdec : Decreasing (fun u => D ((P : Set E) ∪ u)) :=
    fun _ _ h => hd (Set.union_subset_union (Set.Subset.refl _) h)
  have h := probOn_harris hp hp1 s hdec hb
  unfold Outside at hout
  simp only [and_assoc, probOn_pin p hP, hout, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hp _)

theorem probOn_first {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {s P : Finset E} (hP : P ⊆ s) (earlier : Finset (Finset E))
    {B : Set E → Prop} (hb : Increasing B) (hout : Outside P B) :
    probOn p s (fun u => first P earlier u ∧ B u) ≤
      probOn p s (first P earlier) * probOn p s B :=
  probOn_pinned_harris hp hp1 hP (decreasing_noneOpen earlier) hb hout

/-- Product-sum version for the finite graph probability of `FirstEdgeFinite`. -/
theorem prob_first [Fintype E] [DecidableEq E] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Finset E) (earlier : Finset (Finset E)) {B : Set E → Prop}
    (hb : Increasing B) (hout : Outside P B) :
    prob p (fun ω => first P earlier (openSet ω) ∧ B (openSet ω)) ≤
      prob p (fun ω => first P earlier (openSet ω)) * prob p (fun ω => B (openSet ω)) := by
  simpa only [probOn_univ] using
    probOn_first hp hp1 (Finset.subset_univ P) earlier hb hout

/-- Event on the actual ambient family of bits. -/
def selected (P : Finset E) (earlier : Finset (Finset E)) : Set (Config E) :=
  {ω | first P earlier (openSet ω)}

theorem measurable_allOpen (P : Finset E) :
    MeasurableSet {ω : Config E | (P : Set E) ⊆ openSet ω} := by
  have h : {ω : Config E | (P : Set E) ⊆ openSet ω} =
      ⋂ e ∈ P, {ω : Config E | ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def, Finset.mem_coe, openSet]
  rw [h]
  exact MeasurableSet.biInter P.countable_toSet fun e _ =>
    (measurableSet_singleton true).preimage (measurable_pi_apply e)

theorem measurable_selected (P : Finset E) (earlier : Finset (Finset E)) :
    MeasurableSet (selected P earlier) := by
  have h : selected P earlier = {ω : Config E | (P : Set E) ⊆ openSet ω} ∩
      ⋂ Q ∈ earlier, {ω : Config E | (Q : Set E) ⊆ openSet ω}ᶜ := by
    ext ω
    simp only [selected, first, noneOpen, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [h]
  exact (measurable_allOpen P).inter (MeasurableSet.biInter earlier.countable_toSet
    fun Q _ => (measurable_allOpen Q).compl)

/-- Once the labels of every earlier candidate are active, the finite test
agrees with the actual selection on every configuration. -/
theorem first_active {s P : Finset E} {earlier : Finset (Finset E)} (hP : P ⊆ s)
    (hQ : ∀ Q ∈ earlier, Q ⊆ s) (ω : Config E) :
    first P earlier (active s ω) ↔ ω ∈ selected P earlier := by
  have he (Q : Finset E) (hq : Q ⊆ s) : (Q : Set E) ⊆ active s ω ↔ (Q : Set E) ⊆ openSet ω :=
    ⟨fun h _ hx => (h hx).2, fun h _ hx => ⟨hq hx, h hx⟩⟩
  exact and_congr (he P hP) (forall_congr' fun Q => forall_congr' fun h => not_congr (he Q (hQ Q h)))

theorem selected_cylinder (p : unitInterval) {s P : Finset E}
    {earlier : Finset (Finset E)} (hP : P ⊆ s) (hQ : ∀ Q ∈ earlier, Q ⊆ s)
    {B : Set E → Prop} (hb : Increasing B) (hout : Outside P B) :
    (law E p).real (selected P earlier ∩ {ω | B (active s ω)}) ≤
      (law E p).real (selected P earlier) * (law E p).real (certified B) := by
  have h := probOn_first p.property.1 p.property.2 hP earlier hb hout
  have hi : selected P earlier ∩ {ω | B (active s ω)} =
      {ω | first P earlier (active s ω) ∧ B (active s ω)} := by
    ext ω
    exact and_congr (first_active hP hQ ω).symm Iff.rfl
  have hs : (law E p).real (selected P earlier) = probOn p s (first P earlier) := by
    rw [← ActiveLaw.cylinder]
    exact congrArg (law E p).real (Set.ext fun ω => (first_active hP hQ ω).symm)
  rw [hi, ActiveLaw.cylinder p s (fun u => first P earlier u ∧ B u), hs]
  exact h.trans (mul_le_mul_of_nonneg_left (finite_le p s B)
    (probOn_nonneg p.property.1 p.property.2 _ _))

/-- Countable product law. Only `B` is exhausted by increasing finite witnesses.
The selection event stays fixed, including on configurations of measure zero. -/
theorem selected_harris [Countable E] (p : unitInterval) (P : Finset E)
    (earlier : Finset (Finset E)) {B : Set E → Prop} (hb : Increasing B) (hout : Outside P B) :
    (law E p).real (selected P earlier ∩ certified B) ≤
      (law E p).real (selected P earlier) * (law E p).real (certified B) := by
  let C (s : Finset E) := selected P earlier ∩ {ω | B (active s ω)}
  have hm : Monotone C := by
    intro s t h ω hw
    exact ⟨hw.1, hb (fun _ he => ⟨h he.1, he.2⟩) hw.2⟩
  have he : (⋃ s, C s) = selected P earlier ∩ certified B := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun s ω h =>
      ⟨h.1, active_subset s B h.2⟩) ?_
    rintro ω ⟨hf, w, hop, hw⟩
    exact Set.mem_iUnion.mpr ⟨w, hf, hb (fun e h => ⟨h, hop e h⟩) hw⟩
  have ht := tendsto_measure_iUnion_atTop (μ := law E p) hm
  rw [he] at ht
  refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht) ?_
  filter_upwards [eventually_ge_atTop (P ∪ earlier.biUnion id)] with s hs
  have hP : P ⊆ s := Finset.subset_union_left.trans hs
  have hQ : ∀ Q ∈ earlier, Q ⊆ s := fun Q hQ _ hx =>
    hs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q,hQ,hx⟩))
  exact selected_cylinder p hP hQ hb hout

/-- Conditional form when the selected candidate has positive probability. -/
theorem conditional_le [Countable E] (p : unitInterval) (P : Finset E)
    (earlier : Finset (Finset E)) {B : Set E → Prop} (hb : Increasing B) (hout : Outside P B)
    (hpos : 0 < (law E p).real (selected P earlier)) :
    (law E p).real (selected P earlier ∩ certified B) /
      (law E p).real (selected P earlier) ≤ (law E p).real (certified B) := by
  rw [div_le_iff₀ hpos, mul_comm]
  exact selected_harris p P earlier hb hout

section Ordered

/-- A deterministic enumeration need not be injective. The first successful
index is unique even when two candidates have the same edge set. -/
def firstAt (paths : ℕ → Finset E) (n : ℕ) : Set (Config E) :=
  selected (paths n) ((Finset.range n).image paths)

theorem mem_firstAt (paths : ℕ → Finset E) (n : ℕ) (ω : Config E) :
    ω ∈ firstAt paths n ↔ (paths n : Set E) ⊆ openSet ω ∧
      ∀ m < n, ¬ (paths m : Set E) ⊆ openSet ω := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · exact fun h m hm => h _ (Finset.mem_image_of_mem paths (Finset.mem_range.mpr hm))
  · intro h Q hQ
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hQ
    exact h m (Finset.mem_range.mp hm)

theorem firstAt_disjoint (paths : ℕ → Finset E) :
    Pairwise (fun i j => Disjoint (firstAt paths i) (firstAt paths j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun ω hi hj => ?_
  rw [mem_firstAt] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem iUnion_firstAt (paths : ℕ → Finset E) :
    (⋃ n, firstAt paths n) = {ω | ∃ n, (paths n : Set E) ⊆ openSet ω} := by
  ext ω
  rw [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n, ((mem_firstAt paths n ω).mp hn).1⟩
  · intro h
    exact ⟨Nat.find h, (mem_firstAt paths _ ω).mpr ⟨Nat.find_spec h, fun _ => Nat.find_min h⟩⟩

end Ordered

section Graph
variable {V : Type*}

/-- A connection in a graph with no edge of `P` reads only exterior bits. -/
theorem outside_link (G : SimpleGraph V) (P : Finset (Sym2 V))
    (hoff : ∀ e ∈ P, e ∉ G.edgeSet) (x y : V) : Outside P (PathBK.link G x y) := by
  intro u
  constructor
  · intro h
    have hle : openGraph G (PathBK.flags ((P : Set (Sym2 V)) ∪ u)) ≤
        openGraph G (PathBK.flags u) := by
      intro a b hab
      refine ⟨hab.1, PathBK.flags_true.mpr ?_⟩
      rcases PathBK.flags_true.mp hab.2 with hin | hin
      · exact (hoff _ hin (G.mem_edgeSet.mpr hab.1)).elim
      · exact hin
    exact Reachable.mono hle h
  · exact PathBK.increasing_link G x y Set.subset_union_right

/-- Joint estimate for an actual connection on any path-avoiding subgraph. -/
theorem selected_link [Countable V] (p : unitInterval) (P : Finset (Sym2 V))
    (earlier : Finset (Finset (Sym2 V))) (G : SimpleGraph V)
    (hoff : ∀ e ∈ P, e ∉ G.edgeSet) (x y : V) :
    (law (Sym2 V) p).real (selected P earlier ∩ event G x y) ≤
      (law (Sym2 V) p).real (selected P earlier) * fullTau G p x y := by
  have h := selected_harris p P earlier (PathBK.increasing_link G x y)
    (outside_link G P hoff x y)
  rw [PathBK.certified_link] at h
  exact h

/-- Deleting the chosen edges automatically ensures the required insensitivity. -/
theorem selected_deleteEdges [Countable V] (p : unitInterval) (P : Finset (Sym2 V))
    (earlier : Finset (Finset (Sym2 V))) (G : SimpleGraph V) (x y : V) :
    (law (Sym2 V) p).real (selected P earlier ∩ event (G.deleteEdges ↑P) x y) ≤
      (law (Sym2 V) p).real (selected P earlier) * fullTau (G.deleteEdges ↑P) p x y := by
  refine selected_link p P earlier _ ?_ x y
  rintro ⟨a,b⟩ hP he
  exact (deleteEdges_adj.mp ((G.deleteEdges ↑P).mem_edgeSet.mp he)).2 hP

theorem firstAt_link [Countable V] (p : unitInterval) (paths : ℕ → Finset (Sym2 V))
    (n : ℕ) (G : SimpleGraph V) (hoff : ∀ e ∈ paths n, e ∉ G.edgeSet) (x y : V) :
    (law (Sym2 V) p).real (firstAt paths n ∩ event G x y) ≤
      (law (Sym2 V) p).real (firstAt paths n) * fullTau G p x y := by
  unfold firstAt
  exact selected_link p _ _ G hoff x y

end Graph
end PercolationIR.FirstPathHarris
