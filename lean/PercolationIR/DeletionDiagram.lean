import PercolationIR.FirstEdgeKernel

/-! The five-leg diagram in the deletion estimate, Section 2. We sum over
four independent spatial indices. The change of variables is an equivalence,
so the identification of the shifted triangle has no multiplicity loss. -/
noncomputable section
namespace PercolationIR.DeletionDiagram

variable {G : Type*} [AddCommGroup G] {t : G → ℝ} {e : G}

/-- Index the deletion expansion by `((b,x),(y,z))`. The two free factors
after reindexing are at `z` and `y-x`. The shifted triangle is at `(z-b,y-b)`. -/
def reindex (G : Type*) [AddCommGroup G] : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) where
  toFun q := ((q.2.2, q.2.1-q.1.2), (q.2.2-q.1.1,q.2.1-q.1.1))
  invFun r := ((r.1.1-r.2.1,r.2.2+(r.1.1-r.2.1)-r.1.2),
    (r.2.2+(r.1.1-r.2.1),r.1.1))
  left_inv := by rintro ⟨⟨b,x⟩,y,z⟩; dsimp; congr 2 <;> abel
  right_inv := by rintro ⟨⟨z,v⟩,a,b⟩; dsimp; congr 2 <;> abel

def five (t : G → ℝ) (e : G) (q : (G × G) × (G × G)) : ℝ :=
  let b := q.1.1
  let x := q.1.2
  let y := q.2.1
  let z := q.2.2
  t z * t (b-z) * t (y-z) * t (b+e-y) * t (y-x)

def factored (t : G → ℝ) (e : G) (r : (G × G) × (G × G)) : ℝ :=
  (t r.1.1 * t r.1.2) * shiftedTriangleTerm t e r.2

theorem identity (hsym : ∀ x, t (-x) = t x) (e : G) :
    five t e = factored t e ∘ (reindex G) := by
  funext q
  obtain ⟨⟨b,x⟩,y,z⟩ := q
  simp only [five, factored, shiftedTriangleTerm, Function.comp_apply, reindex, Equiv.coe_fn_mk]
  rw [show z-b = -(b-z) by abel, hsym, show y-b- -(b-z) = y-z by abel,
    show e-(y-b) = b+e-y by abel]
  ring

theorem shifted_summable (ht : Summable t) (hn : ∀ x, 0 ≤ t x) (hu : ∀ x, t x ≤ 1)
    (e : G) : Summable (shiftedTriangleTerm t e) := by
  let f : (G × G) ≃ (G × G) :=
    { toFun := fun xy => (xy.1,xy.2-xy.1)
      invFun := fun xy => (xy.1,xy.2+xy.1)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }
  have h := f.summable_iff.mpr (ht.mul_of_nonneg ht hn hn)
  refine h.of_nonneg_of_le (fun xy => mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)) ?_
  intro xy
  exact mul_le_of_le_one_right (mul_nonneg (hn _) (hn _)) (hu _)

theorem five_sum (ht : Summable t) (hn : ∀ x, 0 ≤ t x) (hsym : ∀ x, t (-x) = t x)
    (hs : Summable (shiftedTriangleTerm t e)) :
    Summable (five t e) ∧ ∑' q, five t e q = (∑' x, t x)^2 * ∑' xy, shiftedTriangleTerm t e xy := by
  have hprod := ht.mul_of_nonneg ht hn hn
  have h : Summable (factored t e) := hprod.mul_of_nonneg hs
    (fun xy => mul_nonneg (hn _) (hn _)) (fun xy => mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _))
  rw [identity hsym]
  refine ⟨(reindex G).summable_iff.mpr h, ?_⟩
  change (∑' q, factored t e ((reindex G) q)) = _
  rw [(reindex G).tsum_eq, h.tsum_prod]
  simp only [factored, tsum_mul_left, tsum_mul_right]
  rw [hprod.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right, sq]

/-- The pointwise comparison is the tree inequality followed by the two
arms at the removed point. No global summability of the loss is assumed. -/
theorem deletion_bound (ht : Summable t) (hn : ∀ x, 0 ≤ t x) (hu : ∀ x, t x ≤ 1)
    (hsym : ∀ x, t (-x) = t x) (loss : G × G → ℝ) (hl : ∀ bx, 0 ≤ loss bx)
    (hb : ∀ bx, loss bx ≤ ∑' yz, five t e (bx,yz)) :
    Summable loss ∧ 0 ≤ ∑' bx, loss bx ∧
    ∑' bx, loss bx ≤ (∑' x, t x)^2 * ∑' xy, shiftedTriangleTerm t e xy := by
  obtain ⟨h,he⟩ := five_sum ht hn hsym (shifted_summable ht hn hu e)
  have hsum := h.prod.of_nonneg_of_le hl hb
  refine ⟨hsum, tsum_nonneg hl, ?_⟩
  rw [← he, h.tsum_prod]
  exact hsum.tsum_le_tsum hb h.prod

end PercolationIR.DeletionDiagram
