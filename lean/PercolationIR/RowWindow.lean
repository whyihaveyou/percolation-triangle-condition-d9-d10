import PercolationIR.PrefixEnvelope8

/-! The three percolation estimates and the deterministic walk tests can be
checked separately. A row test includes the polynomial majorization on the
whole interval and two-sided bounds for the weighted return series. -/
noncomputable section
open Set
namespace PercolationIR.RowWindow
open BoxExhaustion KernelLimit LatticeApplication SpatialWindow SpatialContinuity
open PairedGain OrbitPhase7 FourierWindow FourierDiagram PrefixPower PrefixEnvelope8
variable {d : ℕ} {ι : Type*} {b : Test} {x : ι → Site d} {cap : ι → ℝ}
    {a m₁ m₂ m₃ : ℝ}

structure Bootstrap (b : Test) (x : ι → Site d) (cap : ι → ℝ) (a : ℝ) : Prop where
  initial : ∀ j, W d a (x j) ≤ cap j
  columns : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ j, W d q (x j) ≤ cap j) →
    (q = a ∨ infrared d q 1.30) → ∃ μ : ℝ, ∃ I J : Type,
      ∃ v : Columns d I q, ∃ w : Columns d J q, Columns.Physical b μ v w
  spatial : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ j, W d q (x j) ≤ cap j) →
    (q = a ∨ infrared d q 1.30) → infrared d q b.cap →
    ∃ η : ℝ, 0 < η ∧ ∀ j, W d q (x j) ≤ cap j - η

/-- These tests depend only on dimension, prefix length, and the fixed constants. -/
def Rows (d : ℕ) (P m₁ m₂ m₃ : ℝ) : Prop :=
  ∃ (lo hi : ℕ → ℝ) (v : ℕ → ℕ → Expansion),
    (∀ l, 1 ≤ l → l ≤ 3 → returnSum d l ∈ Icc (lo l) (hi l)) ∧
    (∀ r, 1 ≤ r → r ≤ 3 → polynomialTests d P 16 r (v r)) ∧
    upperRow d 1.30 1 (v 1) lo hi ≤ m₁ ∧
    upperRow d 1.30 2 (v 2) lo hi ≤ m₂ ∧
    upperRow d 1.30 3 (v 3) lo hi ≤ m₃

theorem toPhysical (hd : 6 < d) (i : Fin d) (h : Bootstrap b x cap a)
    (w : Rows d b.P m₁ m₂ m₃) : PhysicalWindow.Inputs b x cap i a m₁ m₂ m₃ := by
  obtain ⟨lo,hi,v,hG,hpoly,h₁,h₂,h₃⟩ := w
  exact ⟨h.initial, h.columns, h.spatial, powers_of_rows hd i v hG hpoly h₁ h₂ h₃⟩

theorem nine (h : Bootstrap row9 (id : Site 9 → Site 9) cap9 (1/17))
    (w : Rows 9 (3/50) 0.06541305 0.02838761 0.08476043) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 := by
  apply PhysicalWindow.nine
  have hp : row9.P = 3/50 := by norm_num [Test.P, row9, pairedNine]
  apply toPhysical (by decide) 0 h
  rw [hp]
  exact w

theorem ten (h : Bootstrap row10 (fun z : Outside10 => z.val) (fun _ => 0.046) (1/19))
    (w : Rows 10 0.053978375397 0.05818372 0.02092135 0.04640206) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 := by
  apply PhysicalWindow.ten
  exact toPhysical (by decide) 0 h w

end PercolationIR.RowWindow
