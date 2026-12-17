import PercolationIR.FirstEdgeFinite
import PercolationIR.FirstEdgeKernel

/-! A transfer from finite Bernoulli graphs to a limit kernel. The exhaustion
may depend on the fixed nonzero displacement. Only convergence of finitely many
two-point functions and the incident edges at the root are needed. -/
open Filter Topology SimpleGraph
noncomputable section
namespace PercolationIR
open FirstEdgeFinite

variable {G : Type*} [AddCommGroup G] {t : G → ℝ} {D : Finset G} {p v m u : ℝ}

/-- `a` is the root, `b` is the target, and `step` labels the neighbours.
The map `step` is arbitrary off `D`. No translation invariance in a box is used. -/
structure BoxApproximation (D : Finset G) (t : G → ℝ) (p : ℝ) (x : G) where
  V : ℕ → Type
  finite : ∀ i, Fintype (V i)
  eq : ∀ i, DecidableEq (V i)
  graph : ∀ i, SimpleGraph (V i)
  a : ∀ i, V i
  b : ∀ i, V i
  step : ∀ i, G → V i
  distinct : ∀ i, a i ≠ b i
  bij : ∀ i, Set.BijOn (step i) (D : Set G) ((graph i).neighborSet (a i))
  rootLimit : by
    letI := finite
    letI := eq
    exact Tendsto (fun i => tau (graph i) p (a i) (b i)) atTop (𝓝 (t (-x)))
  stepLimit : by
    letI := finite
    letI := eq
    exact ∀ e ∈ D, Tendsto (fun i => tau (graph i) p (step i e) (b i)) atTop (𝓝 (t (e-x)))

theorem first_edge_of_box_approximation {x : G} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (b : BoxApproximation D t p x) : t (-x) ≤ p * ∑ e ∈ D, t (e-x) := by
  classical
  let := b.finite
  let := b.eq
  have ht := (tendsto_const_nhds (x := p)).mul (tendsto_finsetSum D b.stepLimit)
  refine le_of_tendsto_of_tendsto b.rootLimit ht (Eventually.of_forall fun i => ?_)
  refine (first_edge (b.graph i) hp hp' (b.distinct i)).trans_eq ?_
  congr 1
  symm
  refine Finset.sum_bij (fun e _ => b.step i e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact ((b.graph i).mem_neighborFinset (b.a i) _).mpr ((b.bij i).mapsTo he)
  · exact fun _ h₁ _ h₂ h => (b.bij i).injOn h₁ h₂ h
  · intro y hy
    obtain ⟨e, he, h⟩ := (b.bij i).surjOn (((b.graph i).mem_neighborFinset (b.a i) _).mp hy)
    exact ⟨e, he, h⟩

/-- It suffices to know the prefix bounds, symmetry of neighbour values,
normalization, positivity and convergence on finite graphs. -/
theorem first_edge_kernel_of_boxes (hp : 0 ≤ p) (hp' : p ≤ 1)
    (box : ∀ x, x ≠ 0 → Nonempty (BoxApproximation D t p x))
    (hn : ∀ x, 0 ≤ t x) (hz : t 0 = 1) (hd : D.Nonempty)
    (he : ∀ e ∈ D, e ≠ 0 ∧ t e = v)
    (pair : ∀ e ∈ D, ∀ S : Finset G, 0 ∉ S → e ∉ S → ∑ x ∈ S, t x * t (e-x) ≤ m)
    (shift : ∀ e ∈ D, ∀ F : Finset (G × G), ∑ xy ∈ F, shiftedTriangleTerm t e xy ≤ u) :
    FirstEdgeKernel t D p v m u := by
  refine ⟨hn, hz, hd, he, ?_, pair, shift⟩
  intro x hx
  obtain ⟨b⟩ := box x hx
  exact first_edge_of_box_approximation hp hp' b

end PercolationIR
