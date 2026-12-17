import PercolationIR.PathBK

/-! # Three-terminal tree bound for a countable graph

`joint G a b t` tests whether two vertices reach the same target in a single
sample. For the exterior of the star at `x`, use `G.deleteEdges (G.incidenceSet x)`.
The comparison lemmas also allow the two-point functions to be evaluated on
an ambient graph. All sums are real, with summability proved before summing.
-/

noncomputable section
open SimpleGraph MeasureTheory
open scoped Classical
namespace PercolationIR.SeedGraphTree
open FirstEdgeFinite BoxExhaustion FiniteBK ActiveLaw DisjointPaths PathBK

variable {V : Type*}

/-- Both arms use the same configuration, including at coincident terminals. -/
def joint (G : SimpleGraph V) (a b t : V) : Set (Config (Sym2 V)) :=
  event G a t ∩ event G b t

theorem measurable_joint [Countable V] (G : SimpleGraph V) (a b t : V) :
    MeasurableSet (joint G a b t) :=
  (measurable_event G a t).inter (measurable_event G b t)

/-- Equivalent form with `a` as the root. -/
theorem joint_eq_rooted (G : SimpleGraph V) (a b t : V) :
    joint G a b t = event G a b ∩ event G a t := by
  ext ω
  exact ⟨fun h => ⟨Reachable.trans h.1 (Reachable.symm h.2), h.1⟩,
    fun h => ⟨h.2, Reachable.trans (Reachable.symm h.1) h.2⟩⟩

/-- A subgraph uses the same unordered-pair bits as the ambient graph. -/
theorem joint_mono {H G : SimpleGraph V} (h : H ≤ G) (a b t : V) :
    joint H a b t ⊆ joint G a b t := by
  intro ω hω
  have ho : openGraph H ω ≤ openGraph G ω := fun _ _ e => ⟨h e.1, e.2⟩
  exact ⟨Reachable.mono ho hω.1, Reachable.mono ho hω.2⟩

/-- Three disjoint finite witnesses give a certified event for one branch vertex. -/
theorem joint_subset_three (G : SimpleGraph V) (a b t : V) :
    joint G a b t ⊆ ⋃ z, certified (DisjointOccurThree (link G a z) (link G b z) (link G t z)) := by
  rw [joint_eq_rooted]
  rintro ω ⟨hab, hat⟩
  obtain ⟨z, A, B, C, ha, hb, ht, hAB, hAC, hBC⟩ := branch_witnesses
    (show conn G a b ω from hab) (show conn G a t ω from hat)
  refine Set.mem_iUnion.mpr ⟨z, A ∪ B ∪ C, ?_, A, B, C, ?_, ?_, ?_,
    Finset.disjoint_coe.mpr hAB, Finset.disjoint_coe.mpr hAC, Finset.disjoint_coe.mpr hBC,
    link_of_witness ha, link_of_witness hb, link_of_witness ht⟩
  · intro e he
    simp only [Finset.mem_union] at he
    rcases he with (he | he) | he
    · exact (ha.1 e he).2
    · exact (hb.1 e he).2
    · exact (ht.1 e he).2
  · exact Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)
  · exact Finset.coe_subset.mpr Finset.subset_union_right

/-- One summable row controls all three series below. -/
theorem summable_pair (G : SimpleGraph V) (p : unitInterval) (a b : V)
    (ha : Summable (fullTau G p a)) :
    Summable (fun z => fullTau G p a z * fullTau G p b z) :=
  ha.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)

theorem summable_three (G : SimpleGraph V) (p : unitInterval) (a b t : V)
    (ha : Summable (fullTau G p a)) :
    Summable (fun z => fullTau G p a z * fullTau G p b z * fullTau G p t z) :=
  (summable_pair G p a b ha).of_nonneg_of_le
    (fun _ => mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg)
    (fun _ => mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
      measureReal_le_one)

theorem summable_joint (G : SimpleGraph V) (p : unitInterval) (a b : V)
    (ha : Summable (fullTau G p a)) :
    Summable (fun t => (law (Sym2 V) p).real (joint G a b t)) :=
  ha.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun _ => measureReal_mono Set.inter_subset_left)

/-- The pointwise tree-graph inequality for an arbitrary countable simple graph. -/
theorem joint_le_tree [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1/2) (a b t : V) (ha : Summable (fullTau G p a)) :
    (law (Sym2 V) p).real (joint G a b t) ≤
      ∑' z, fullTau G p a z * fullTau G p b z * fullTau G p t z := by
  refine DeletionPaths.union_bound (joint_subset_three G a b t) (summable_three G p a b t ha) ?_
  intro z
  have h := bk_three p hp (increasing_link G a z) (increasing_link G b z) (increasing_link G t z)
  rw [certified_link, certified_link, certified_link] at h
  exact h

/-- Sum over the common target. Summability on the product is obtained by
summing over targets first, so exchanging the sums is justified even for
non-transitive graphs. -/
theorem tree_sum (G : SimpleGraph V) (p : unitInterval) {χ : ℝ}
    (hs : ∀ z, Summable (fullTau G p z)) (hχ : ∀ z, (∑' t, fullTau G p z t) ≤ χ) (a b : V) :
    Summable (fun t => ∑' z, fullTau G p a z * fullTau G p b z * fullTau G p t z) ∧
    (∑' t, ∑' z, fullTau G p a z * fullTau G p b z * fullTau G p t z) ≤
      χ * ∑' z, fullTau G p a z * fullTau G p b z := by
  let F (z t : V) := fullTau G p a z * fullTau G p b z * fullTau G p t z
  have hn (z t : V) : 0 ≤ F z t :=
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
  have hrow (z : V) : Summable (F z) := by
    have hc : Summable (fun t => fullTau G p t z) :=
      (hs z).congr fun t => fullTau_comm G p z t
    exact hc.mul_left _
  have hbound (z : V) : (∑' t, F z t) ≤ χ * (fullTau G p a z * fullTau G p b z) := by
    dsimp only [F]
    rw [tsum_mul_left, mul_comm χ]
    exact mul_le_mul_of_nonneg_left ((tsum_congr fun t => fullTau_comm G p t z).trans_le (hχ z))
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hmajor := (summable_pair G p a b (hs a)).mul_left χ
  have hsum : Summable (fun z => ∑' t, F z t) :=
    hmajor.of_nonneg_of_le (fun z => tsum_nonneg (hn z)) hbound
  have hprod : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg (fun q => hn q.1 q.2)).mpr ⟨hrow, hsum⟩
  refine ⟨hprod.prod_symm.prod, ?_⟩
  change (∑' t, ∑' z, F z t) ≤ _
  rw [hprod.tsum_comm, ← tsum_mul_left]
  exact hsum.tsum_le_tsum hbound hmajor

/-- The joint probability summed over `t` is at most the row bound times
one two-point product sum. -/
theorem tsum_joint_le [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1/2) {χ : ℝ} (hs : ∀ z, Summable (fullTau G p z))
    (hχ : ∀ z, (∑' t, fullTau G p z t) ≤ χ) (a b : V) :
    (∑' t, (law (Sym2 V) p).real (joint G a b t)) ≤
      χ * ∑' z, fullTau G p a z * fullTau G p b z := by
  obtain ⟨hsum, hle⟩ := tree_sum G p hs hχ a b
  exact ((summable_joint G p a b (hs a)).tsum_le_tsum
    (fun t => joint_le_tree G p hp a b t (hs a)) hsum).trans hle

/-- For a deleted star take `H = G.deleteEdges (G.incidenceSet x)` and
`h = deleteEdges_le _`. Only the ambient graph needs a summable row. -/
theorem joint_le_tree_of_le [Countable V] {H G : SimpleGraph V} (h : H ≤ G) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1/2) (a b t : V) (ha : Summable (fullTau G p a)) :
    (law (Sym2 V) p).real (joint H a b t) ≤
      ∑' z, fullTau G p a z * fullTau G p b z * fullTau G p t z :=
  (measureReal_mono (joint_mono h a b t)).trans (joint_le_tree G p hp a b t ha)

/-- A deleted graph may use the row and susceptibility bounds of the ambient graph. -/
theorem tsum_joint_le_of_le [Countable V] {H G : SimpleGraph V} (h : H ≤ G) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1/2) {χ : ℝ} (hs : ∀ z, Summable (fullTau G p z))
    (hχ : ∀ z, (∑' t, fullTau G p z t) ≤ χ) (a b : V) :
    (∑' t, (law (Sym2 V) p).real (joint H a b t)) ≤
      χ * ∑' z, fullTau G p a z * fullTau G p b z := by
  have hm (t : V) : (law (Sym2 V) p).real (joint H a b t) ≤
      (law (Sym2 V) p).real (joint G a b t) := measureReal_mono (joint_mono h a b t)
  have hg := summable_joint G p a b (hs a)
  have hh := hg.of_nonneg_of_le (fun _ => measureReal_nonneg) hm
  exact (hh.tsum_le_tsum hm hg).trans (tsum_joint_le G p hp hs hχ a b)

end PercolationIR.SeedGraphTree
