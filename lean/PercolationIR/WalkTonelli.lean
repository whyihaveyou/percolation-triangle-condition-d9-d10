import PercolationIR.SeedHarmonic

/-! # From pair sums to the square sum of a nonnegative series

First sum over sites for each ordered pair of times. Tonelli makes the entire
family summable, so it can also be grouped by site. A nonzero entry in a column
then recovers summability of that column from a single row of its product.
-/

namespace PercolationIR.WalkTonelli

/-- The total mass of the pair sums is the square sum of the pointwise series.
The site type is arbitrary, and columns that vanish identically are allowed. -/
theorem squares {X : Type*} (w : ℕ → X → ℝ) (h : ∀ k z, 0 ≤ w k z) (r : ℕ → ℝ) (C : ℝ)
    (hpair : ∀ k l, HasSum (fun z => w k z * w l z) (r (k + l)))
    (hC : HasSum (fun kl : ℕ × ℕ => r (kl.1 + kl.2)) C) :
    (∀ z, Summable (fun k => w k z)) ∧ HasSum (fun z => (∑' k, w k z)^2) C := by
  let F (q : (ℕ × ℕ) × X) := w q.1.1 q.2 * w q.1.2 q.2
  have hn : 0 ≤ F := fun q => mul_nonneg (h _ _) (h _ _)
  have hiter : HasSum (fun kl => ∑' z, F (kl, z)) C :=
    hC.congr_fun fun kl => (hpair kl.1 kl.2).tsum_eq
  have hprod : Summable F := (summable_prod_of_nonneg hn).mpr
    ⟨fun kl => (hpair kl.1 kl.2).summable, hiter.summable⟩
  have htotal : HasSum F C := by
    have hs := hprod.hasSum
    rw [hprod.tsum_prod, hiter.tsum_eq] at hs
    exact hs
  have hswap : HasSum (fun q : X × (ℕ × ℕ) => F q.swap) C :=
    (Equiv.prodComm X (ℕ × ℕ)).hasSum_iff.mpr htotal
  have hsite (z : X) : Summable (fun kl : ℕ × ℕ => w kl.1 z * w kl.2 z) :=
    hswap.summable.prod_factor z
  have hcol (z : X) : Summable (fun k => w k z) := by
    by_cases hz : ∀ k, w k z = 0
    · exact summable_zero.congr fun k => (hz k).symm
    · obtain ⟨k, hk⟩ := not_forall.mp hz
      exact (summable_mul_left_iff hk).mp ((hsite z).prod_factor k)
  refine ⟨hcol, hswap.prod_fiberwise ?_⟩
  intro z
  rw [sq]
  exact (hcol z).hasSum.mul (hcol z).hasSum (hsite z)

end PercolationIR.WalkTonelli
