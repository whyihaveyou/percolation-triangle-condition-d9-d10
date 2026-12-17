import PercolationIR.SeedMaximum
import PercolationIR.SeedStarDefect
import PercolationIR.SeedSymmetry

/-! # Comparison at the seed parameter on a lattice subgraph

At a positive maximum of `fullTau H p · e - u`, a missing neighbour gives a
strict gap between the local coefficient and the degree. With the full star,
equality propagates the maximum to the next site in direction `axis i`.
-/

noncomputable section
open Filter Topology SimpleGraph MeasureTheory
namespace PercolationIR.SeedComparison
open BoxExhaustion KernelLimit SeedMaximum SeedStarDefect SeedSymmetry

/-- All lattice neighbours, indexed by the displacement from the neighbour to `z`. -/
def near {d : ℕ} (z : Site d) := (directions d).image (fun e => z - e)

theorem near_mem {d : ℕ} (z y : Site d) : y ∈ near z ↔ (lattice d).Adj z y := by
  rw [near, Finset.mem_image, (lattice d).adj_comm z y, lattice_adj]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [sub_sub_cancel]
  · exact fun h => ⟨z - y, h, sub_sub_cancel z y⟩

theorem card_near {d : ℕ} (z : Site d) : (near z).card = 2 * d := by
  have hinj : Function.Injective (fun v : Site d => z - v) :=
    fun _ _ h => sub_right_inj.mp h
  rw [near, Finset.card_image_of_injective _ hinj, card_directions]

/-- The summable unrestricted row dominates the column of any subgraph. -/
private theorem column_tendsto_zero {d : ℕ} (p : unitInterval) (ht : Summable (realKernel d p))
    (H : SimpleGraph (Site d)) (hH : H ≤ lattice d) (e : Site d) :
    Tendsto (fun z => fullTau H p z e) cofinite (𝓝 0) := by
  have hsum : Summable (fun z => fullTau H p z e) := by
    refine (full_sum p ht e).1.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
    intro z
    rw [fullTau_comm H p z e]
    exact fullTau_le_of_injective (H := H) (J := lattice d) p id Function.injective_id
      (fun _ _ h => hH h) e z
  exact hsum.tendsto_cofinite_zero

/-- Normalize the star inequality by `p` and subtract the comparison inequality.
The latter has the neighbour sum on the left. -/
private theorem difference_le_sum {d : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    {H : SimpleGraph (Site d)} {z e : Site d} (hne : z ≠ e) (N : Finset (Site d))
    (hN : ∀ y, y ∈ N ↔ H.Adj z y) {a : ℝ}
    (ha : 1 + ((N.card : ℝ) - 1) * (p : ℝ)^2 = (p : ℝ) * a)
    {u : Site d → ℝ} (hs : (∑ y ∈ N, u y) ≤ a * u z) :
    a * (fullTau H p z e - u z) ≤ ∑ y ∈ N, (fullTau H p y e - u y) := by
  have h := fullTau_star H p hne N hN
  rw [ha, mul_assoc] at h
  rw [mul_sub, Finset.sum_sub_distrib]
  exact sub_le_sub (le_of_mul_le_mul_left h hp) hs

/-- At `(2d - 1)p = 1` a comparison function only needs a local inequality
where it lies strictly below the two-point function, away from the target. -/
theorem compare {d : ℕ} (i : Fin d) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hr : (2 * (d : ℝ) - 1) * (p : ℝ) = 1) (ht : Summable (realKernel d p))
    (H : SimpleGraph (Site d)) (hH : H ≤ lattice d) (e : Site d) (u : Site d → ℝ)
    (hu : Tendsto u cofinite (𝓝 0)) (he : 1 ≤ u e)
    (hs : ∀ z, z ≠ e → u z < fullTau H p z e →
      ((∀ y, H.Adj z y ↔ (lattice d).Adj z y) ∧ (∑ y ∈ near z, u y) ≤ 2 * (d : ℝ) * u z) ∨
      (∃ w, w ∈ near z ∧ (∀ y, H.Adj z y ↔ (lattice d).Adj z y ∧ y ≠ w) ∧
        (∑ y ∈ near z, u y) - u w ≤ (2 * (d : ℝ) - (p : ℝ)) * u z)) :
    ∀ z, fullTau H p z e ≤ u z := by
  let f (z : Site d) := fullTau H p z e - u z
  have hf : Tendsto f cofinite (𝓝 0) := cofinite_sub (column_tendsto_zero p ht H hH e) hu
  intro x
  by_contra! hx
  have hx' : 0 < f x := sub_pos.mpr hx
  obtain ⟨z, hz, hm, htop⟩ := exists_positive_max (fun y : Site d => y i) hf hx'
  have hz' : u z < fullTau H p z e := sub_pos.mp hz
  have hne : z ≠ e := by
    rintro rfl
    rw [fullTau_self] at hz'
    exact (not_lt_of_ge he) hz'
  have hcard : ((near z).card : ℝ) = 2 * (d : ℝ) := by
    rw [card_near, Nat.cast_mul, Nat.cast_ofNat]
  have hbase : 1 + (2 * (d : ℝ) - 1) * (p : ℝ)^2 = (p : ℝ) * (2 * (d : ℝ)) := by
    have hmul := congrArg (fun r : ℝ => r * (p : ℝ)) hr
    linarith only [hr, hmul]
  rcases hs z hne hz' with ⟨hadj, huN⟩ | ⟨w, hw, hadj, huN⟩
  · have hN (y : Site d) : y ∈ near z ↔ H.Adj z y := (near_mem z y).trans (hadj y).symm
    have hlocal : 2 * (d : ℝ) * f z ≤ ∑ y ∈ near z, f y :=
      difference_le_sum hp hne (near z) hN (by rw [hcard, hbase]) huN
    have hall := (equality_at_max hz (fun y _ => hm y) hcard.le hlocal).2
    have hstep : z + axis i ∈ near z := by
      rw [near_mem, lattice_adj, add_sub_cancel_left]
      exact (mem_directions _).mpr (.inl ⟨i, rfl⟩)
    have hle : (z + axis i) i ≤ z i := htop _ (hall _ hstep)
    simp [axis] at hle
  · have hN (y : Site d) : y ∈ (near z).erase w ↔ H.Adj z y := by
      rw [Finset.mem_erase, near_mem, hadj, and_comm]
    have hc : (((near z).erase w).card : ℝ) = 2 * (d : ℝ) - 1 := by
      have hpos : 1 ≤ (near z).card := Finset.card_pos.mpr ⟨w, hw⟩
      rw [Finset.card_erase_of_mem hw, Nat.cast_sub hpos, Nat.cast_one, hcard]
    have ha : 1 + ((((near z).erase w).card : ℝ) - 1) * (p : ℝ)^2 =
        (p : ℝ) * (2 * (d : ℝ) - (p : ℝ)) := by
      rw [hc]
      linarith only [hbase]
    rw [← Finset.sum_erase_eq_sub hw] at huN
    have hlocal : (2 * (d : ℝ) - (p : ℝ)) * f z ≤ ∑ y ∈ (near z).erase w, f y :=
      difference_le_sum hp hne ((near z).erase w) hN ha huN
    have hgap : (((near z).erase w).card : ℝ) < 2 * (d : ℝ) - (p : ℝ) := by
      rw [hc]
      exact sub_lt_sub_left hp' _
    exact hgap.ne' (equality_at_max hz (fun y _ => hm y) hgap.le hlocal).1

end PercolationIR.SeedComparison
