import PercolationIR.StarGraph
import PercolationIR.StarBound
import PercolationIR.BoxExhaustion

/-! The star inequality for the infinite product law. The proof first works
on a general countable Cayley graph and then specializes to the lattice. -/
open Filter Topology SimpleGraph
open scoped Classical
noncomputable section
namespace PercolationIR
open FirstEdgeFinite BoxExhaustion

/-- On a finite simple graph the constant only uses the degree at the source. -/
theorem star_finite {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {x t : V} (hne : x ≠ t) {n : ℕ}
    (hdegree : H.degree x = n) :
    (1+((n:ℝ)-1)*p^2)*tau H p x t ≤ p*∑ y ∈ H.neighborFinset x, tau H p y t := by
  classical
  exact first_edge_star_of_scalar H hp hp' hne hdegree (fun k _ => star_scalar hp hp' n k)

variable {G : Type} [AddCommGroup G] {D : Finset G} {t : G → ℝ}

theorem star_of_box_approximation {x : G} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (b : BoxApproximation D t p x) :
    (1+((D.card:ℝ)-1)*p^2)*t (-x) ≤ p * ∑ e ∈ D, t (e-x) := by
  classical
  let := b.finite
  let := b.eq
  have ht := (tendsto_const_nhds (x := p)).mul (tendsto_finsetSum D b.stepLimit)
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := 1+((D.card:ℝ)-1)*p^2)).mul
    b.rootLimit) ht (Eventually.of_forall fun i => ?_)
  have hstep : ∀ e ∈ D, b.step i e ∈ (b.graph i).neighborFinset (b.a i) := by
    intro e he
    exact ((b.graph i).mem_neighborFinset (b.a i) _).mpr ((b.bij i).mapsTo he)
  have hinj : ∀ e ∈ D, ∀ f ∈ D, b.step i e = b.step i f → e = f :=
    fun _ h₁ _ h₂ h => (b.bij i).injOn h₁ h₂ h
  have hsur : ∀ y ∈ (b.graph i).neighborFinset (b.a i), ∃ e, ∃ _ : e ∈ D, b.step i e = y := by
    intro y hy
    obtain ⟨e, he, h⟩ := (b.bij i).surjOn (((b.graph i).mem_neighborFinset (b.a i) _).mp hy)
    exact ⟨e, he, h⟩
  have hdeg : (b.graph i).degree (b.a i) = D.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_bij (fun e _ => b.step i e) hstep hinj hsur).symm
  refine (star_finite (b.graph i) hp hp' (b.distinct i) hdeg).trans_eq ?_
  congr 1
  symm
  exact Finset.sum_bij (fun e _ => b.step i e) hstep hinj hsur (fun _ _ => rfl)

variable [Countable G] {H : SimpleGraph G}

/-- This inequality has no model estimates as hypotheses. -/
theorem kernel_star (hD : ∀ a b, H.Adj a b ↔ b-a ∈ D) (p : unitInterval)
    {x : G} (hx : x ≠ 0) :
    (1+((D.card:ℝ)-1)*(p:ℝ)^2)*kernel H p (-x) ≤ (p:ℝ)*∑ e ∈ D, kernel H p (e-x) :=
  star_of_box_approximation p.property.1 p.property.2 (boxApproximation hD p hx)

/-- For a real-parameter family only identify the kernel on the unit interval. -/
theorem star_input_of_kernel (hD : ∀ a b, H.Adj a b ↔ b-a ∈ D)
    {τ : ℝ → G → ℝ} {n pc s : ℝ} (hdeg : (D.card:ℝ) = n) (hs : 0 ≤ s) (hc : pc ≤ 1)
    (hid : ∀ p : unitInterval, τ p = kernel H p) : StarInput τ D pc s n := by
  intro p hsp hpc x hx
  let r : unitInterval := ⟨p,hs.trans hsp,(hpc.trans_le hc).le⟩
  have h := kernel_star hD r hx
  rw [← hid r, hdeg] at h
  exact h

/-- Nearest-neighbour bond percolation on `Fin d → ℤ`. All parameters and
all dimensions are allowed. -/
theorem lattice_star {d : ℕ} (p : unitInterval) {x : Site d} (hx : x ≠ 0) :
    (1+(2*(d:ℝ)-1)*(p:ℝ)^2)*kernel (lattice d) p (-x) ≤
    (p:ℝ)*∑ e ∈ directions d, kernel (lattice d) p (e-x) := by
  simpa only [card_directions, Nat.cast_mul, Nat.cast_ofNat] using
    star_of_box_approximation p.property.1 p.property.2 (latticeBoxApproximation p hx)

end PercolationIR
