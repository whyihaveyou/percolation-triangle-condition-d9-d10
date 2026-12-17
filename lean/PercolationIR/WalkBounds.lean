import PercolationIR.WalkCheck
import PercolationIR.WalkMass
import PercolationIR.WalkRatio
import PercolationIR.WalkFinal
import PercolationIR.WalkPrefix

/-! Convert the finite polynomial tests into bounds valid at every time from
R onwards. Then join to the independently checked integer prefix. -/
noncomputable section
namespace PercolationIR.WalkBounds
open WalkCheck WalkMass WalkPoly WalkCore WalkRadial WalkReturn
variable {d R q : ℕ} {D : List ℕ} {L U V : Table}

def remn (d R : ℕ) (D : List ℕ) (P : Table) (r : ℕ) : ℝ :=
  mass d r (fun j => atTime P ((r:ℝ)-R) j / ev D ((r:ℝ)-R))

theorem remn_nonneg (P : Table) (r : ℕ) (hr : R ≤ r) : 0 ≤ remn d R D P r := by
  have hx : 0 ≤ (r:ℝ)-R := sub_nonneg.mpr (Nat.cast_le.mpr hr)
  unfold remn mass
  refine Finset.sum_nonneg fun j _ => mul_nonneg (WalkRadial.nonneg d r j) ?_
  exact mul_nonneg (by positivity : 0 ≤ (r:ℝ)+j) (div_nonneg (ev_nonneg (row P j) hx) (ev_nonneg D hx))

theorem nonnegative (h : tests d R q D L U V = true) (r : ℕ) (hr : R ≤ r) :
    0 ≤ remn d R D L r ∧ 0 ≤ remn d R D U r ∧ 0 ≤ remn d R D V r ∧
      (r:ℝ)*remn d R D L r ≤ 10*remn d R D V r := by
  refine ⟨remn_nonneg _ _ hr,remn_nonneg _ _ hr,remn_nonneg _ _ hr,?_⟩
  have hx : 0 ≤ (r:ℝ)-R := sub_nonneg.mpr (Nat.cast_le.mpr hr)
  unfold remn mass
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hi := (inequalities h hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2.2.2
  rw [sub_add_cancel] at hi
  rw [mul_left_comm (r:ℝ),mul_left_comm (10:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (WalkRadial.nonneg d r j)
  rw [mul_left_comm (r:ℝ),mul_left_comm (10:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi (ev_nonneg D hx)

theorem advance (h : tests d R q D L U V = true) (hd : 0 < d) (r : ℕ) (hr : R ≤ r) :
    remn d R D L r ≤ walk d r 0 + remn d R D L (r+1) ∧
    walk d r 0 + remn d R D U (r+1) ≤ remn d R D U r ∧
    ((r:ℝ)+1)*walk d r 0 + remn d R D V (r+1) ≤ remn d R D V r := by
  let x := (r:ℝ) - R
  have hx : 0 ≤ x := sub_nonneg.mpr (Nat.cast_le.mpr hr)
  have he : x + R = (r:ℝ) := sub_add_cancel _ _
  have hs : ((r+1:ℕ):ℝ)-R = x+1 := by dsimp [x]; push_cast; ring
  have hD := positive h hx
  have hE := positive h (show 0 ≤ x+1 by positivity)
  have hq := denominator h hx
  rw [he] at hq
  have hi (j : ℕ) (hj : j ≤ d) := inequalities h hx hj
  simp only [he] at hi
  unfold remn
  rw [hs]
  have hm (P : Table) (u s : ℝ)
      (H : ∀ j ≤ d, 0 ≤ s*((d:ℝ)*(((r:ℝ)+j)*atTime P x j) -
        ((x+q)*WalkAdjoint.adj d (atTime P (x+1)) j +
         if j = 0 then (d:ℝ)*u*ev D x else 0))) :=
    WalkMass.compare d r hd (fun j => atTime P x j / ev D x)
      (fun j => atTime P (x+1) j / ev D (x+1)) u s (fun j hj =>
        WalkRatio.ratio _ _ _ _ _ _ _ hD hE hq (H j hj))
  refine ⟨?_,?_,?_⟩
  · have ht := hm L 1 (-1) (fun j hj => by
      simpa only [mul_one,neg_one_mul, neg_sub] using sub_nonneg.mpr (hi j hj).1)
    simpa only [one_mul,neg_one_mul,neg_sub,sub_nonneg] using ht
  · have ht := hm U 1 1 (fun j hj => by
      simpa only [mul_one,one_mul] using sub_nonneg.mpr (hi j hj).2.1)
    simpa only [one_mul,sub_nonneg] using ht
  · have ht := hm V ((r:ℝ)+1) 1 (fun j hj => by
      simpa only [one_mul] using sub_nonneg.mpr (hi j hj).2.2.1)
    simpa only [one_mul,sub_nonneg] using ht

theorem recurrence (d : ℕ) : WalkPrefix.Recurrence d (val d) :=
  ⟨initial d,step d⟩

/-- Integer numerator of the remainder evaluated at the cutoff. -/
def remaining (d R : ℕ) (P : Table) : ℕ :=
  ((List.range (d+1)).map fun j => WalkPrefix.cell d R j * ((R+j)*(row P j).headD 0)).sum

private theorem sum_list (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

theorem scaled (P : Table) (hD : 0 < D.headD 0) (hc : WalkPrefix.check d R = true) :
    remn d R D P R * (((2*d)^R : ℕ):ℝ) * (D.headD 0) = (remaining d R P : ℝ) := by
  have hd : (D.headD 0:ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  unfold remn mass atTime remaining
  simp only [sub_self,ev_zero,Finset.sum_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_list]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [WalkPrefix.cell_eq (recurrence d) hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  field_simp

theorem certify {A B l u z T : ℕ} (hd : 0 < d) (ht : 0 < T)
    (h : tests d R q D L U V = true) (hp : WalkPrefix.verify d R A B = true)
    (hlo : l*(2*d)^R*D.headD 0 ≤ T*(A*D.headD 0 + remaining d R L))
    (hup : T*(A*D.headD 0 + remaining d R U) ≤ u*(2*d)^R*D.headD 0)
    (hzz : T*(B*D.headD 0 + remaining d R V) ≤ z*(2*d)^R*D.headD 0) :
    ReturnBounds d ((l:ℝ)/T) ((u:ℝ)/T) ((z:ℝ)/T) := by
  have hc := hp
  simp only [WalkPrefix.verify,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨hc,ha⟩,hb⟩ := hc
  obtain ⟨hA,hB⟩ := WalkPrefix.scaled_sums (recurrence d) hc
  simp only [WalkRadial.zero,ha,hb] at hA hB
  have hD := head_pos h
  exact WalkFinal.conclude (d := d) (R := R) (M := (2*d)^R)
    (l := remn d R D L) (u := remn d R D U) (v := remn d R D V)
    (by positivity) hD ht (by simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using hA)
    (by simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using hB)
    (scaled L hD hc) (scaled U hD hc) (scaled V hD hc) (nonnegative h)
    (fun r hr => (advance h hd r hr).1) (fun r hr => (advance h hd r hr).2.1)
    (fun r hr => (advance h hd r hr).2.2) hlo hup hzz

end PercolationIR.WalkBounds
