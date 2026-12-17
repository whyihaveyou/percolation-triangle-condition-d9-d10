import PercolationIR.WalkPoly
import PercolationIR.WalkAdjoint

/-! Finite coefficient tests for the adjoint inequalities. All lists are in
ascending degree and all computations in the checker use natural numbers. -/
namespace PercolationIR.WalkCheck
open WalkPoly WalkAdjoint
abbrev Table := List (List ℕ)

def row (P : Table) (j : ℕ) := (P[j]?).getD []

def incoming (d : ℕ) (P : Table) (j : ℕ) :=
  plus (if j = 0 then [] else scale (d-j+1) (shift (row P (j-1))))
    (if j = d then [] else scale (j+1) (shift (row P (j+1))))

def lhs (d R : ℕ) (P : Table) (j : ℕ) := scale d (lin (R+j) (row P j))

def rhs (d q : ℕ) (F : List ℕ) (P : Table) (j : ℕ) :=
  plus (lin q (incoming d P j)) (if j = 0 then scale d F else [])

def tests (d R q : ℕ) (D : List ℕ) (L U V : Table) : Bool :=
  decide (0 < D.headD 0) &&
  below (lin q (shift D)) (lin (R+1) D) && below (lin (R+1) D) (lin q (shift D)) &&
  (List.range (d+1)).all fun j =>
    below (lhs d R L j) (rhs d q D L j) &&
    below (rhs d q D U j) (lhs d R U j) &&
    below (rhs d q (lin (R+1) D) V j) (lhs d R V j) &&
    below (lin R (row L j)) (scale 10 (row V j))

noncomputable def atTime (P : Table) (x : ℝ) (j : ℕ) : ℝ := ev (row P j) x

variable {d R q j : ℕ} {D : List ℕ} {L U V : Table}

theorem adjoint (P : Table) (x : ℝ) (hj : j ≤ d) :
    ev (incoming d P j) x = adj d (atTime P (x+1)) j := by
  unfold incoming adj atTime
  rw [ev_plus]
  split_ifs <;> simp only [ev_nil,ev_scale,ev_shift,Nat.cast_add,Nat.cast_sub hj,Nat.cast_one]

theorem left (P : Table) (x : ℝ) :
    ev (lhs d R P j) x = (d:ℝ)*((x+R+j)*atTime P x j) := by
  rw [lhs,ev_scale,ev_lin,Nat.cast_add,← add_assoc]
  rfl

theorem right (P : Table) (x : ℝ) (hj : j ≤ d) :
    ev (rhs d q D P j) x = (x+q)*adj d (atTime P (x+1)) j +
      if j = 0 then (d:ℝ)*ev D x else 0 := by
  rw [rhs,ev_plus,ev_lin,adjoint _ _ hj]
  split <;> simp only [ev_scale,ev_nil]

theorem head_pos (h : tests d R q D L U V = true) : 0 < D.headD 0 := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem positive (h : tests d R q D L U V = true) {x : ℝ} (hx : 0 ≤ x) : 0 < ev D x := by
  have hp := head_pos h
  cases D with
  | nil => simp [List.headD] at hp
  | cons a A =>
    rw [ev]
    exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hp) (mul_nonneg hx (ev_nonneg A hx))

theorem denominator (h : tests d R q D L U V = true) {x : ℝ} (hx : 0 ≤ x) :
    (x+q)*ev D (x+1) = (x+R+1)*ev D x := by
  simp only [tests,Bool.and_eq_true] at h
  have he := (ev_le h.1.1.2 hx).antisymm (ev_le h.1.2 hx)
  rwa [ev_lin,ev_shift,ev_lin,Nat.cast_add,Nat.cast_one,← add_assoc] at he

theorem inequalities (h : tests d R q D L U V = true) {x : ℝ} (hx : 0 ≤ x) (hj : j ≤ d) :
    (d:ℝ)*((x+R+j)*atTime L x j) ≤ (x+q)*adj d (atTime L (x+1)) j +
      (if j = 0 then (d:ℝ)*ev D x else 0) ∧
    (x+q)*adj d (atTime U (x+1)) j + (if j = 0 then (d:ℝ)*ev D x else 0) ≤
      (d:ℝ)*((x+R+j)*atTime U x j) ∧
    (x+q)*adj d (atTime V (x+1)) j + (if j = 0 then (d:ℝ)*(x+R+1)*ev D x else 0) ≤
      (d:ℝ)*((x+R+j)*atTime V x j) ∧
    (x+R)*atTime L x j ≤ 10*atTime V x j := by
  have ht : j ∈ List.range (d+1) := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  unfold tests at h
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j ht
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨a,b⟩,c⟩,g⟩ := he
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [left,right _ _ hj] using ev_le a hx
  · simpa only [left,right _ _ hj] using ev_le b hx
  · simpa only [left,right _ _ hj,ev_lin,Nat.cast_add,Nat.cast_one,← add_assoc,← mul_assoc]
      using ev_le c hx
  · simpa only [ev_lin,ev_scale,Nat.cast_ofNat,atTime] using ev_le g hx

end PercolationIR.WalkCheck
