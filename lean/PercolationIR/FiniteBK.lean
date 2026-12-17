import PercolationIR.FirstEdgeFinite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! # Finite BK for increasing events at density at most one half

`probOn p s` samples open subsets of the finite active set `s`. All other
coordinates are closed, so removing `e` from the active set leaves the original
event as its zero section. The one section inserts `e` before testing the event.
The proof counts overlapping pairs of sections and inducts on `s`.
`prob_bk` transfers the result to the Bernoulli bits of `FirstEdgeFinite`.
-/

noncomputable section
open scoped Classical
namespace PercolationIR.FiniteBK
open FirstEdgeFinite

variable {E : Type*}

/-- An event persists when more coordinates are opened. -/
def Increasing (A : Set E → Prop) : Prop :=
  ∀ ⦃u v : Set E⦄, u ⊆ v → A u → A v

/-- For increasing events, disjoint open subsets certify disjoint occurrence.
The witnesses may be empty, and need not exhaust the open set. -/
def DisjointOccur (A B : Set E → Prop) (ω : Set E) : Prop :=
  ∃ u v : Set E, u ⊆ ω ∧ v ⊆ ω ∧ Disjoint u v ∧ A u ∧ B v

def sectionOne (e : E) (A : Set E → Prop) (ω : Set E) : Prop := A (insert e ω)

section Witnesses
variable {A B : Set E → Prop}

theorem increasing_sectionOne (e : E) (hA : Increasing A) : Increasing (sectionOne e A) :=
  fun _ _ h => hA (Set.insert_subset_insert h)

theorem increasing_disjointOccur (A B : Set E → Prop) : Increasing (DisjointOccur A B) := by
  rintro _ _ h ⟨u, v, hu, hv, hd, ha, hb⟩
  exact ⟨u, v, hu.trans h, hv.trans h, hd, ha, hb⟩

theorem disjointOccur_empty (A B : Set E → Prop) :
    DisjointOccur A B ∅ ↔ A ∅ ∧ B ∅ := by
  constructor
  · rintro ⟨u, v, hu, hv, _, ha, hb⟩
    rw [Set.subset_empty_iff.mp hu] at ha
    rw [Set.subset_empty_iff.mp hv] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨∅, ∅, Set.empty_subset _, Set.empty_subset _, by simp, ha, hb⟩

/-- The new coordinate can be used by at most one witness. -/
theorem sectionOne_disjointOccur (e : E) (hA : Increasing A) (hB : Increasing B)
    (ω : Set E) (h : sectionOne e (DisjointOccur A B) ω) :
    DisjointOccur (sectionOne e A) B ω ∨ DisjointOccur A (sectionOne e B) ω := by
  obtain ⟨u, v, hu, hv, hd, ha, hb⟩ := h
  by_cases he : e ∈ u
  · have hev : e ∉ v := Set.disjoint_left.mp hd he
    left
    refine ⟨u \ {e}, v, Set.sdiff_singleton_subset_iff.mpr hu,
      (Set.subset_insert_iff_of_notMem hev).mp hv,
      Set.disjoint_of_subset_left Set.sdiff_subset hd, ?_, hb⟩
    unfold sectionOne
    rw [Set.insert_sdiff_singleton]
    exact hA (Set.subset_insert e u) ha
  · right
    refine ⟨u, v \ {e}, (Set.subset_insert_iff_of_notMem he).mp hu,
      Set.sdiff_singleton_subset_iff.mpr hv,
      Set.disjoint_of_subset_right Set.sdiff_subset hd, ha, ?_⟩
    unfold sectionOne
    rw [Set.insert_sdiff_singleton]
    exact hB (Set.subset_insert e v) hb

/-- Configurations already certified with the coordinate closed count on both sides. -/
theorem disjointOccur_overlap (e : E) (hA : Increasing A) (hB : Increasing B)
    (ω : Set E) (h : DisjointOccur A B ω) :
    DisjointOccur (sectionOne e A) B ω ∧ DisjointOccur A (sectionOne e B) ω := by
  obtain ⟨u, v, hu, hv, hd, ha, hb⟩ := h
  exact ⟨⟨u, v, hu, hv, hd, hA (Set.subset_insert e u) ha, hb⟩,
    ⟨u, v, hu, hv, hd, ha, hB (Set.subset_insert e v) hb⟩⟩

end Witnesses

/-- Product mass on the active coordinates, evaluated at the open set `w`. -/
def weight (p : ℝ) (s w : Finset E) : ℝ :=
  ∏ e ∈ s, if e ∈ w then p else 1 - p

/-- Only subsets of `s` are sampled, even if the ambient type is infinite. -/
def probOn (p : ℝ) (s : Finset E) (A : Set E → Prop) : ℝ :=
  ∑ w ∈ s.powerset, if A (w : Set E) then weight p s w else 0

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s w : Finset E) :
    0 ≤ weight p s w := by
  apply Finset.prod_nonneg
  intro e _
  split
  · exact hp
  · exact sub_nonneg.mpr hp'

theorem probOn_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset E)
    (A : Set E → Prop) : 0 ≤ probOn p s A := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact weight_nonneg hp hp' s w
  · exact le_rfl

theorem probOn_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset E)
    {A B : Set E → Prop} (h : ∀ ω, A ω → B ω) : probOn p s A ≤ probOn p s B := by
  apply Finset.sum_le_sum
  intro w _
  by_cases ha : A (w : Set E)
  · rw [ite_eq_left ha, ite_eq_left (h _ ha)]
  · rw [ite_eq_right ha]
    split
    · exact weight_nonneg hp hp' s w
    · exact le_rfl

theorem probOn_empty (p : ℝ) (A : Set E → Prop) :
    probOn p ∅ A = if A ∅ then 1 else 0 := by
  simp only [probOn, Finset.powerset_empty, Finset.sum_singleton, Finset.coe_empty, weight,
    Finset.prod_empty]

section Insert
variable [DecidableEq E] {e : E} {s : Finset E}

private theorem weight_closed (p : ℝ) (he : e ∉ s) {w : Finset E} (hw : w ∈ s.powerset) :
    weight p (insert e s) w = (1 - p) * weight p s w := by
  have hew : e ∉ w := fun h => he (Finset.mem_powerset.mp hw h)
  unfold weight
  rw [Finset.prod_insert he, ite_eq_right hew]

private theorem weight_open (p : ℝ) (he : e ∉ s) (w : Finset E) :
    weight p (insert e s) (insert e w) = p * weight p s w := by
  unfold weight
  rw [Finset.prod_insert he, ite_eq_left (Finset.mem_insert_self e w)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ e := fun h => he (h ▸ hi)
  by_cases hiw : i ∈ w <;> simp [hne, hiw]

/-- Split the product sum into its closed and open sections at a fresh coordinate. -/
theorem probOn_insert (p : ℝ) (he : e ∉ s) (A : Set E → Prop) :
    probOn p (insert e s) A = (1 - p) * probOn p s A + p * probOn p s (sectionOne e A) := by
  unfold probOn
  rw [Finset.sum_powerset_insert he, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro w hw
    rw [weight_closed p he hw]
    split <;> simp
  · apply Finset.sum_congr rfl
    intro w _
    rw [weight_open p he w, Finset.coe_insert]
    unfold sectionOne
    split <;> simp

end Insert

/-- The probability of a covered event plus a lower bound on the overlap is
at most the sum of the two covering probabilities. -/
theorem probOn_cover_overlap {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset E)
    {C D L R : Set E → Prop} (cover : ∀ ω, C ω → L ω ∨ R ω)
    (overlap : ∀ ω, D ω → L ω ∧ R ω) :
    probOn p s C + probOn p s D ≤ probOn p s L + probOn p s R := by
  unfold probOn
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hn := weight_nonneg hp hp' s w
  by_cases hd : D (w : Set E)
  · obtain ⟨hl, hr⟩ := overlap _ hd
    rw [ite_eq_left hd, ite_eq_left hl, ite_eq_left hr]
    split <;> linarith only [hn]
  · rw [ite_eq_right hd, add_zero]
    by_cases hc : C (w : Set E)
    · rw [ite_eq_left hc]
      rcases cover _ hc with hl | hr
      · rw [ite_eq_left hl]
        split <;> linarith only [hn]
      · rw [ite_eq_left hr]
        split <;> linarith only [hn]
    · rw [ite_eq_right hc]
      exact add_nonneg (by split <;> first | exact hn | exact le_rfl)
        (by split <;> first | exact hn | exact le_rfl)

/-- The coefficient of the closed section is nonnegative for `p ≤ 1/2`.
The gap in the last comparison factors into the two section increments. -/
private theorem bk_step {p d d₁ a a₁ b b₁ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (ha : a ≤ a₁) (hb : b ≤ b₁) (hd : d ≤ a * b) (hcover : d₁ + d ≤ a₁ * b + a * b₁) :
    (1 - p) * d + p * d₁ ≤ ((1 - p) * a + p * a₁) * ((1 - p) * b + p * b₁) := by
  have hcoef : 0 ≤ 1 - 2 * p := by linarith only [hp']
  calc
    (1 - p) * d + p * d₁ = (1 - 2 * p) * d + p * (d₁ + d) := by ring
    _ ≤ (1 - 2 * p) * (a * b) + p * (a₁ * b + a * b₁) :=
      add_le_add (mul_le_mul_of_nonneg_left hd hcoef) (mul_le_mul_of_nonneg_left hcover hp)
    _ = ((1 - p) * a + p * a₁) * ((1 - p) * b + p * b₁) -
        p ^ 2 * ((a₁ - a) * (b₁ - b)) := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (sq_nonneg p)
      (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)))

/-- Finite BK with all coordinates outside `s` closed. No finiteness assumption
on the ambient type is needed. Both endpoints `0` and `1/2` are included. -/
theorem probOn_bk {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (s : Finset E)
    {A B : Set E → Prop} (hA : Increasing A) (hB : Increasing B) :
    probOn p s (DisjointOccur A B) ≤ probOn p s A * probOn p s B := by
  have hp1 : p ≤ 1 := by linarith only [hp']
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    by_cases ha : A ∅ <;> by_cases hb : B ∅ <;>
      simp [probOn_empty, disjointOccur_empty, ha, hb]
  | @insert e s he ih =>
    have ha : probOn p s A ≤ probOn p s (sectionOne e A) :=
      probOn_mono hp hp1 s (fun ω => hA (Set.subset_insert e ω))
    have hb : probOn p s B ≤ probOn p s (sectionOne e B) :=
      probOn_mono hp hp1 s (fun ω => hB (Set.subset_insert e ω))
    have hcover := probOn_cover_overlap hp hp1 s (sectionOne_disjointOccur e hA hB)
      (disjointOccur_overlap e hA hB)
    have hleft := ih (increasing_sectionOne e hA) hB
    have hright := ih hA (increasing_sectionOne e hB)
    simp only [probOn_insert p he]
    exact bk_step hp hp' ha hb (ih hA hB) (hcover.trans (add_le_add hleft hright))

/-- Three pairwise disjoint open witnesses in the same configuration. -/
def DisjointOccurThree (A B C : Set E → Prop) (ω : Set E) : Prop :=
  ∃ u v w : Set E, u ⊆ ω ∧ v ⊆ ω ∧ w ⊆ ω ∧
    Disjoint u v ∧ Disjoint u w ∧ Disjoint v w ∧ A u ∧ B v ∧ C w

/-- Group the first two witnesses by taking their union. This is an event
identity, independent of both the law and the monotonicity of the events. -/
theorem disjointOccurThree_eq (A B C : Set E → Prop) :
    DisjointOccurThree A B C = DisjointOccur (DisjointOccur A B) C := by
  funext ω
  apply propext
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, huv, huw, hvw, ha, hb, hc⟩
    exact ⟨u ∪ v, w, Set.union_subset hu hv, hw, Set.disjoint_union_left.mpr ⟨huw, hvw⟩,
      ⟨u, v, Set.subset_union_left, Set.subset_union_right, huv, ha, hb⟩, hc⟩
  · rintro ⟨z, w, hz, hw, hzw, ⟨u, v, hu, hv, huv, ha, hb⟩, hc⟩
    exact ⟨u, v, w, hu.trans hz, hv.trans hz, hw, huv,
      Set.disjoint_of_subset_left hu hzw, Set.disjoint_of_subset_left hv hzw, ha, hb, hc⟩

theorem increasing_disjointOccurThree (A B C : Set E → Prop) :
    Increasing (DisjointOccurThree A B C) := by
  rw [disjointOccurThree_eq]
  exact increasing_disjointOccur _ _

/-- Three-event BK on a single finite active set. -/
theorem probOn_bk_three {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (s : Finset E)
    {A B C : Set E → Prop} (hA : Increasing A) (hB : Increasing B) (hC : Increasing C) :
    probOn p s (DisjointOccurThree A B C) ≤ probOn p s A * probOn p s B * probOn p s C := by
  rw [disjointOccurThree_eq]
  exact (probOn_bk hp hp' s (increasing_disjointOccur A B) hC).trans
    (mul_le_mul_of_nonneg_right (probOn_bk hp hp' s hA hB)
      (probOn_nonneg hp (by linarith only [hp']) s C))

/-- Open labels of a Boolean configuration, with the same orientation as `openGraph`. -/
def openSet (ω : Config E) : Set E := {e | ω e = true}

section Bits
variable [Fintype E] [DecidableEq E]

private def configEquiv : Finset E ≃ Config E where
  toFun w e := decide (e ∈ w)
  invFun ω := Finset.univ.filter (fun e => ω e = true)
  left_inv w := by
    ext e
    simp
  right_inv ω := by
    funext e
    cases h : ω e <;> simp [h]

/-- Under the bijection between subsets and bits the two finite sums agree
term by term. No restriction on the real parameter is needed for this identity. -/
theorem probOn_univ (p : ℝ) (A : Set E → Prop) :
    probOn p Finset.univ A = prob p (fun ω => A (openSet ω)) := by
  unfold probOn prob
  rw [Finset.powerset_univ]
  refine Fintype.sum_equiv configEquiv _ _ ?_
  intro w
  have hset : openSet (configEquiv w) = (w : Set E) := by
    ext e
    simp [openSet, configEquiv]
  have hw : weight p Finset.univ w = mass p (configEquiv w) := by
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ w <;> simp [configEquiv, factor, he]
  simp only [hset, hw]

/-- BK in the finite Bernoulli probability used for graph connections. -/
theorem prob_bk {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    {A B : Set E → Prop} (hA : Increasing A) (hB : Increasing B) :
    prob p (fun ω => DisjointOccur A B (openSet ω)) ≤
      prob p (fun ω => A (openSet ω)) * prob p (fun ω => B (openSet ω)) := by
  simpa only [probOn_univ] using probOn_bk hp hp' Finset.univ hA hB

/-- Three-event BK in the same finite Bernoulli probability. -/
theorem prob_bk_three {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    {A B C : Set E → Prop} (hA : Increasing A) (hB : Increasing B) (hC : Increasing C) :
    prob p (fun ω => DisjointOccurThree A B C (openSet ω)) ≤
      prob p (fun ω => A (openSet ω)) * prob p (fun ω => B (openSet ω)) *
        prob p (fun ω => C (openSet ω)) := by
  simpa only [probOn_univ] using probOn_bk_three hp hp' Finset.univ hA hB hC

end Bits

end PercolationIR.FiniteBK
