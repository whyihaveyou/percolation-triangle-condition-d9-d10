import PercolationIR.WalkCube
import PercolationIR.WalkReduce
import PercolationIR.WalkFlux

/-! # Simple random walk at cube corners indexed by their number of ones -/

noncomputable section
namespace PercolationIR.WalkRadial
open BoxExhaustion WalkCore WalkCube

/-- The first `j` coordinates in dimension `d`. -/
private def support {d j : ℕ} (hj : j ≤ d) : Finset (Fin d) :=
  Finset.univ.map (Fin.castLEEmb hj)

private theorem support_card {d j : ℕ} (hj : j ≤ d) : (support hj).card = j := by
  rw [support, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Mass at a single corner with `j` ones. Extend by zero for `j > d`. -/
def val (d r j : ℕ) : ℝ :=
  if hj : j ≤ d then walk d r (corner (support hj)) else 0

/-- Coordinate symmetry lets us use any support of the specified size. -/
private theorem walk_corner {d : ℕ} (r : ℕ) (S : Finset (Fin d)) :
    walk d r (corner S) = val d r S.card := by
  have hs : S.card ≤ d := by simpa using S.card_le_univ
  simp only [val, hs, ↓reduceDIte]
  exact corner_eq r S (support hs) (support_card hs).symm

theorem zero (d r : ℕ) : val d r 0 = walk d r 0 := by
  have hc : corner (∅ : Finset (Fin d)) = 0 := by funext i; simp [corner]
  simpa only [Finset.card_empty, hc] using (walk_corner r (∅ : Finset (Fin d))).symm

theorem nonneg (d r j : ℕ) : 0 ≤ val d r j := by
  unfold val
  split
  · exact walk_nonneg _ _ _
  · exact le_rfl

theorem initial (d j : ℕ) (hj : j ≤ d) : val d 0 j = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · subst j
    simp [zero, walk]
  have hp : 0 < (support hj).card := by rw [support_card]; exact Nat.pos_of_ne_zero h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
  have hn : corner (support hj) ≠ 0 := by
    intro he
    simpa [corner, hi] using congrFun he i
  simp [val, hj, walk, hn, h]

/-- At an occupied coordinate use the flux identity. At a vacant coordinate
both signs give the same corner mass by reflection. The coefficients of
absent neighbours vanish at both endpoints of `0 ≤ j ≤ d`. -/
theorem step (d r j : ℕ) (hj : j ≤ d) :
    (d : ℝ) * ((r : ℝ) + 1 + j) * val d (r+1) j =
      ((r : ℝ) + 1) * (((d : ℝ) - j) * val d r (j+1) + (j : ℝ) * val d r (j-1)) := by
  let S := support hj
  have hS : S.card = j := support_card hj
  rw [← hS, ← walk_corner (r+1) S]
  refine WalkReduce.reduce r S (corner S) (val d r (S.card-1)) (val d r (S.card+1)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [corner_sub S i hi, walk_corner, Finset.card_erase_of_mem hi]
  · intro i hi
    rw [corner_add r S i hi, walk_corner, Finset.card_insert_of_notMem hi]
  · intro i hi
    rw [corner_up S i hi, walk_corner, Finset.card_insert_of_notMem hi]
  · intro i hi
    simpa [corner, hi] using WalkFlux.flux i r (corner S)

end PercolationIR.WalkRadial
