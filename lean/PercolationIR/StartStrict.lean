import PercolationIR.SeedLimit
import PercolationIR.SeedComparison
import PercolationIR.ExitSharp

/-! # Summability at the non-backtracking parameter on the lattice

Fix a finite target set `F`. Take a supremum of rows over all starting
vertices and all subgraphs with an adjacent predecessor isolated. Initially
this supremum is bounded by `F.card`. In three steps the continuation around
one unit square would return to the isolated predecessor. Its missing weight
`p^3` gives a bound independent of `F` when `(2*d - 1)*p = 1`.
-/

noncomputable section
open Filter Topology SimpleGraph MeasureTheory
open scoped Classical
namespace PercolationIR.StartStrict
open BoxExhaustion FirstEdgeFinite SeedComparison KernelLimit LatticeApplication

/-- First-step upper bound with the whole starting star deleted in the tail.
The finite set `N` may include additional neighbours of a larger graph. -/
theorem fullTau_le_deleted {V : Type*} [Countable V] (G : SimpleGraph V) (p : unitInterval)
    {x t : V} (hne : x ≠ t) (N : Finset V) (hN : ∀ y, G.Adj x y → y ∈ N) :
    fullTau G p x t ≤ (p : ℝ) * ∑ y ∈ N, fullTau (G.deleteIncidenceSet x) p y t := by
  let K : Set.FiniteExhaustion (Set.univ : Set V) := Set.countable_univ.finiteExhaustion
  refine le_of_tendsto (box_convergence G p K x t).2 ?_
  filter_upwards [eventually_inside K ((Set.finite_singleton t).insert x)] with n hn
  let S := K n
  let : Fintype S := Fintype.ofFinite _
  let a : S := ⟨x, hn (Or.inl rfl)⟩
  let b : S := ⟨t, hn (Or.inr rfl)⟩
  let D := (G.induce S).neighborFinset a
  let f (y : V) := fullTau (G.deleteIncidenceSet x) p y t
  have hsub : D.image Subtype.val ⊆ N := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact hN u.val (((G.induce S).mem_neighborFinset a u).mp hu)
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have h := first_edge_star (G.induce S) p.property.1 p.property.2 hab
  rw [SeedLimit.induce_puncture, tau_induce_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ p.property.1)
  calc
    _ ≤ ∑ u ∈ D, f u.val := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [tau_induce_eq]
      exact measureReal_mono (boxEvent_subset (G.deleteIncidenceSet x) S u.val t)
    _ = ∑ y ∈ D.image Subtype.val, f y :=
      (Finset.sum_image (Subtype.val_injective.injOn)).symm
    _ ≤ ∑ y ∈ N, f y := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => measureReal_nonneg)

variable {d : ℕ} {p : unitInterval} {F : Finset (Site d)} {G : SimpleGraph (Site d)}
  {x y z : Site d} {M : ℝ}

private def row (p : unitInterval) (F : Finset (Site d)) (G : SimpleGraph (Site d))
    (x : Site d) : ℝ := ∑ t ∈ F, fullTau G p x t

private theorem row_le (p : unitInterval) (F : Finset (Site d)) (N : Finset (Site d))
    (hN : ∀ y, G.Adj x y → y ∈ N) :
    row p F G x ≤ 1 + (p : ℝ) * ∑ y ∈ N, row p F (G.deleteIncidenceSet x) y := by
  calc
    row p F G x ≤ ∑ t ∈ F, ((if t = x then (1 : ℝ) else 0) +
        (p : ℝ) * ∑ y ∈ N, fullTau (G.deleteIncidenceSet x) p y t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases ht : t = x
      · rw [ite_eq_left ht, ht, fullTau_self]
        exact le_add_of_nonneg_right (mul_nonneg p.property.1
          (Finset.sum_nonneg fun _ _ => measureReal_nonneg))
      · rw [ite_eq_right ht, zero_add]
        exact fullTau_le_deleted G p (Ne.symm ht) N hN
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, Finset.sum_comm]
      exact add_le_add_left (by split <;> norm_num) _

private theorem reverse_near (hz : z ∈ near x) : x ∈ near z :=
  (near_mem z x).mpr ((near_mem x z).mp hz).symm

/-- Pick one square `z, x, y, w, z` by excluding the two parallel directions. -/
private theorem square (hd : 2 ≤ d) (hz : z ∈ near x) :
    ∃ y w : Site d, y ∈ (near x).erase z ∧ w ∈ (near y).erase x ∧ z ∈ (near w).erase y := by
  let bad : Finset (Site d) := {z - x, x - z}
  have hc : bad.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨e, he, hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (directions d).card by rw [card_directions]; omega)
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hbad
  have h1 : x + e ≠ z := fun h => hbad.1 (by rw [← h, add_sub_cancel_left])
  have h2 : z + e ≠ x := fun h => hbad.2 (by rw [← h, add_sub_cancel_left])
  have hstep (v : Site d) : v + e ∈ near v := by
    rwa [near_mem, lattice_adj, add_sub_cancel_left]
  have hm : z + e ∈ near (x + e) := by
    rw [near_mem, lattice_adj, show z + e - (x + e) = z - x by abel]
    exact (near_mem x z).mp hz
  exact ⟨x + e, z + e, Finset.mem_erase.mpr ⟨h1, hstep x⟩,
    Finset.mem_erase.mpr ⟨h2, hm⟩, Finset.mem_erase.mpr ⟨h1.symm, reverse_near (hstep z)⟩⟩

/-- The same bound on every row after isolating one adjacent predecessor.
Adjacency here is in the lattice, even when `H` is a proper subgraph. -/
private def RowBound (p : unitInterval) (F : Finset (Site d)) (M : ℝ) : Prop :=
  ∀ (H : SimpleGraph (Site d)) (x z : Site d), H ≤ lattice d → z ∈ near x →
    row p F (H.deleteIncidenceSet z) x ≤ M

private theorem branches_le (hb : RowBound p F M) (hG : G ≤ lattice d)
    (N : Finset (Site d)) (hN : N ⊆ near x) :
    ∑ v ∈ N, row p F (G.deleteIncidenceSet x) v ≤ (N.card : ℝ) * M := by
  calc
    _ ≤ ∑ _v ∈ N, M := Finset.sum_le_sum fun v hv => hb G v x hG (reverse_near (hN hv))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exclude the predecessor `z`. Charge all but one of the remaining directions
at `M`, and charge the designated direction `y` at `B`, possibly zero. -/
private theorem step {B : ℝ} (hb : RowBound p F M) (hG : G ≤ lattice d)
    (hz : z ∈ near x) (hy : y ∈ (near x).erase z) (hmiss : ¬ G.Adj x z)
    (hbranch : row p F (G.deleteIncidenceSet x) y ≤ B ∨ (¬ G.Adj x y ∧ B = 0)) :
    row p F G x ≤ 1 + (p : ℝ) * ((2 * (d : ℝ) - 2) * M + B) := by
  have hsub (v : Site d) (hv : G.Adj x v) : v ∈ (near x).erase z := by
    refine Finset.mem_erase.mpr ⟨?_, (near_mem x v).mpr (hG hv)⟩
    exact fun h => hmiss (h ▸ hv)
  have hc : ((((near x).erase z).erase y).card : ℝ) = 2 * (d : ℝ) - 2 := by
    have h1 : 1 ≤ (near x).card := Finset.card_pos.mpr ⟨z, hz⟩
    have h2 : 1 ≤ ((near x).erase z).card := Finset.card_pos.mpr ⟨y, hy⟩
    rw [Finset.card_erase_of_mem hy, Nat.cast_sub h2, Finset.card_erase_of_mem hz,
      Nat.cast_sub h1, card_near, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hr := branches_le hb hG (((near x).erase z).erase y)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  rw [hc] at hr
  rcases hbranch with h | ⟨h, rfl⟩
  · refine (row_le p F _ hsub).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ p.property.1))
    rw [← Finset.sum_erase_add _ _ hy]
    exact add_le_add hr h
  · have hsub' (v : Site d) (hv : G.Adj x v) : v ∈ ((near x).erase z).erase y :=
      Finset.mem_erase.mpr ⟨fun he => h (he ▸ hv), hsub v hv⟩
    rw [add_zero]
    exact (row_le p F _ hsub').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr p.property.1))

/-- Three successive star deletions keep the initial predecessor isolated.
In the last row the returning edge of the selected square is absent. -/
private theorem three_steps (hd : 2 ≤ d) (hr : (2 * (d : ℝ) - 1) * (p : ℝ) = 1)
    (hb : RowBound p F M) (hG : G ≤ lattice d) (hz : z ∈ near x) :
    row p F (G.deleteIncidenceSet z) x ≤
      1 + (p : ℝ) + (p : ℝ)^2 + (1 - (p : ℝ)^3) * M := by
  obtain ⟨y, w, hy, hw, hz'⟩ := square hd hz
  let A := G.deleteIncidenceSet z
  let B := A.deleteIncidenceSet x
  let C := B.deleteIncidenceSet y
  have hA : A ≤ lattice d := (G.deleteIncidenceSet_le z).trans hG
  have hB : B ≤ lattice d := (A.deleteIncidenceSet_le x).trans hA
  have hC : C ≤ lattice d := (B.deleteIncidenceSet_le y).trans hB
  have h1 := step hb hA hz hy (fun h => (deleteIncidenceSet_adj.mp h).2.2 rfl) (Or.inl le_rfl)
  have h2 := step hb hB (reverse_near (Finset.mem_erase.mp hy).2) hw
    (fun h => (deleteIncidenceSet_adj.mp h).2.2 rfl) (Or.inl le_rfl)
  have hret : ¬ C.Adj w z := by
    intro h
    have h' : A.Adj w z := A.deleteIncidenceSet_le x (B.deleteIncidenceSet_le y h)
    exact (deleteIncidenceSet_adj.mp h').2.2 rfl
  have h3 := step (B := 0) hb hC (reverse_near (Finset.mem_erase.mp hw).2) hz'
    (fun h => (deleteIncidenceSet_adj.mp h).2.2 rfl) (Or.inr ⟨hret, rfl⟩)
  have hbase : (p : ℝ) * ((2 * (d : ℝ) - 2) * M) = (1 - (p : ℝ)) * M := by
    linear_combination M * hr
  rw [mul_add, hbase] at h1 h2 h3
  have hp := p.property.1
  dsimp only [C, B, A] at h1 h2 h3
  linear_combination h1 + (p : ℝ) * h2 + (p : ℝ)^2 * h3

/-- Only finite target sums enter the supremum. No a priori susceptibility
bound, nor an assumption about the critical parameter, is used. -/
private theorem row_bound (hd : 2 ≤ d) (hr : (2 * (d : ℝ) - 1) * (p : ℝ) = 1) :
    RowBound p F ((1 + (p : ℝ) + (p : ℝ)^2) / (p : ℝ)^3) := by
  let V : Set ℝ := {r | ∃ (H : SimpleGraph (Site d)) (u v : Site d),
    H ≤ lattice d ∧ v ∈ near u ∧ row p F (H.deleteIncidenceSet v) u = r}
  have hV : V.Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (near (0 : Site d)).card by
      rw [card_near]; omega)
    exact ⟨_, lattice d, 0, v, le_rfl, hv, rfl⟩
  have hbounded : BddAbove V := by
    refine ⟨(F.card : ℝ), ?_⟩
    rintro _ ⟨H, u, v, _, _, rfl⟩
    calc
      _ ≤ ∑ _t ∈ F, (1 : ℝ) := Finset.sum_le_sum fun _ _ => measureReal_le_one
      _ = (F.card : ℝ) := by simp
  have hM : RowBound p F (sSup V) := fun H u v hH hv =>
    le_csSup hbounded ⟨H, u, v, hH, hv, rfl⟩
  have hrec : sSup V ≤ 1 + (p : ℝ) + (p : ℝ)^2 + (1 - (p : ℝ)^3) * sSup V := by
    refine csSup_le hV ?_
    rintro _ ⟨H, u, v, hH, hv, rfl⟩
    exact three_steps hd hr hM hH hv
  have hp : 0 < (p : ℝ) := by
    refine lt_of_le_of_ne p.property.1 ?_
    intro he
    rw [← he, mul_zero] at hr
    exact zero_ne_one hr
  intro H u v hH hv
  refine (hM H u v hH hv).trans ((le_div_iff₀ (pow_pos hp 3)).mpr ?_)
  linarith only [hrec]

/-- Bound for every finite subset of the full lattice, including the root. -/
theorem sum_le (hd : 2 ≤ d) (hr : (2 * (d : ℝ) - 1) * (p : ℝ) = 1) (F : Finset (Site d)) :
    ∑ t ∈ F, realKernel d p t ≤
      1 + (p : ℝ) * (2 * (d : ℝ) * ((1 + (p : ℝ) + (p : ℝ)^2) / (p : ℝ)^3)) := by
  rw [realKernel_eq]
  have h := row_le (G := lattice d) (x := 0) p F (near 0) (fun y hy => (near_mem 0 y).mpr hy)
  have hb := branches_le (F := F) (x := 0) (row_bound hd hr) (G := lattice d) le_rfl
    (near 0) (Finset.Subset.refl _)
  rw [card_near, Nat.cast_mul, Nat.cast_ofNat] at hb
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb p.property.1))

/-- Unit-interval interface for the non-backtracking starting point. -/
theorem summable_of_mul_eq_one (hd : 2 ≤ d) (hr : (2 * (d : ℝ) - 1) * (p : ℝ) = 1) :
    Summable (realKernel d p) :=
  summable_of_sum_le (realKernel_nonneg d p) (sum_le hd hr)

theorem susceptibility_le (hd : 2 ≤ d) (hr : (2 * (d : ℝ) - 1) * (p : ℝ) = 1) :
    susceptibility d p ≤
      1 + (p : ℝ) * (2 * (d : ℝ) * ((1 + (p : ℝ) + (p : ℝ)^2) / (p : ℝ)^3)) :=
  Real.tsum_le_of_sum_le (realKernel_nonneg d p) (sum_le hd hr)

/-- The starting probability as an element of `[0,1]`. -/
def pI (d : ℕ) (hd : 2 ≤ d) : unitInterval := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 2 * (d : ℝ) - 1 := by linarith
  exact ⟨1 / (2 * (d : ℝ) - 1), div_nonneg zero_le_one hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem pI_val (hd : 2 ≤ d) : (pI d hd : ℝ) = 1 / (2 * (d : ℝ) - 1) := rfl

theorem pI_mul (hd : 2 ≤ d) : (2 * (d : ℝ) - 1) * (pI d hd : ℝ) = 1 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [pI_val, one_div, mul_inv_cancel₀ (by linarith : 2 * (d : ℝ) - 1 ≠ 0)]

/-- Unconditional summability at the exact window start in every dimension at least two. -/
theorem summable (hd : 2 ≤ d) : Summable (realKernel d (1 / (2 * (d : ℝ) - 1))) := by
  rw [← pI_val hd]
  exact summable_of_mul_eq_one (p := pI d hd) hd (pI_mul hd)

/-- Strict subcriticality follows from the already proved exit criterion. -/
theorem subcritical (hd : 2 ≤ d) : 1 / (2 * (d : ℝ) - 1) < (critical d : ℝ) := by
  rw [← pI_val hd]
  exact ExitSharp.subcritical (p := pI d hd) ⟨0, by omega⟩
    (summable_of_mul_eq_one (p := pI d hd) hd (pI_mul hd))

theorem summable_nine : Summable (realKernel 9 (1 / 17)) := by
  have h := summable (d := 9) (by decide)
  norm_num at h ⊢
  exact h

theorem summable_ten : Summable (realKernel 10 (1 / 19)) := by
  have h := summable (d := 10) (by decide)
  norm_num at h ⊢
  exact h

end PercolationIR.StartStrict
