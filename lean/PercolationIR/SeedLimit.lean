import PercolationIR.SeedBonferroni
import PercolationIR.SeedGraphTree
import PercolationIR.SeedSymmetry

/-! The second-order star estimate on the infinite lattice. The pair term
has negative sign, so its finite probability can be enlarged to the joint
probability on the full punctured graph before taking limits. -/
noncomputable section
open Filter Topology SimpleGraph Set MeasureTheory
open scoped Classical
namespace PercolationIR.SeedLimit
open FirstEdgeFinite BoxExhaustion SeedBonferroni SeedSymmetry SeedGraphTree
variable {V : Type*} {d : ℕ}

theorem induce_puncture (G : SimpleGraph V) (S : Set V) (v : S) :
    (G.induce S).deleteEdges ((G.induce S).incidenceSet v) =
    (G.deleteIncidenceSet v.val).induce S := by
  change (G.induce S).deleteIncidenceSet v = _
  apply SimpleGraph.ext
  funext a b
  apply propext
  rw [deleteIncidenceSet_adj]
  change _ ↔ (G.deleteIncidenceSet v.val).Adj a.val b.val
  rw [deleteIncidenceSet_adj]
  simp only [ne_eq, Subtype.val_inj]
  rfl

theorem joint_induce (G : SimpleGraph V) (p : unitInterval) (S : Set V)
    [Fintype S] [DecidableEq S] (a b x : S) :
    prob p (fun ω => conn (G.induce S) a x ω ∧ conn (G.induce S) b x ω) ≤
      (law (Sym2 V) p).real (joint G a b x) := by
  rw [← law_finite]
  change (law (Sym2 S) p).real (joint (G.induce S) a b x) ≤ _
  have hf := law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S))))
  rw [← hf.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet,
    joint,preimage_inter,← boxEvent_eq_preimage,← boxEvent_eq_preimage]
  exact measureReal_mono (Set.inter_subset_inter (boxEvent_subset G S a x) (boxEvent_subset G S b x))

def pairLoss (p : unitInterval) (x : Site d) :=
  ∑ ef ∈ (directions d).offDiag, (law (Sym2 (Site d)) p).real (joint (puncture 0) ef.1 ef.2 x)

theorem box_lower (p : unitInterval) (S : Set (Site d)) [Fintype S] [DecidableEq S]
    (h0 : 0 ∈ S) (x : Site d) (hx : x ∈ S) (hd : ↑(directions d) ⊆ S) :
    (p:ℝ) * (∑ e ∈ directions d, (law (Sym2 (Site d)) p).real (boxEvent (puncture 0) S e x)) -
      (p:ℝ)^2/2 * pairLoss p x ≤ (law (Sym2 (Site d)) p).real (boxEvent (lattice d) S 0 x) := by
  let G := (lattice d).induce S
  let a : S := ⟨0,h0⟩
  let b : S := ⟨x,hx⟩
  let D := G.neighborFinset a
  have hmem (u : S) : u ∈ D ↔ u.val ∈ directions d := by
    change u ∈ G.neighborFinset a ↔ _
    rw [SimpleGraph.mem_neighborFinset]
    change (lattice d).Adj 0 u.val ↔ _
    rw [lattice_adj, sub_zero]
  have h := first_edge_star_bonferroni G p.property.1 p.property.2 a b
  unfold G at h
  rw [induce_puncture, tau_induce_eq] at h
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (le_of_eq ?_) p.property.1)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) h
  · symm
    refine Finset.sum_bij (fun y _ => y.val) (fun y hy => (hmem y).mp hy)
      (fun _ _ _ _ he => Subtype.ext he) (fun e he => ⟨⟨e,hd he⟩,(hmem _).mpr he,rfl⟩) ?_
    intro u _
    exact tau_induce_eq (puncture 0) p S u b
  · let f := fun yz : S × S => (yz.1.val, yz.2.val)
    have hm (yz : S × S) : yz ∈ D.offDiag ↔ f yz ∈ (directions d).offDiag := by
      simp only [f, Finset.mem_offDiag, hmem, ne_eq, Subtype.val_inj]
    have hi : Function.Injective f := fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have he : D.offDiag.image f = (directions d).offDiag := by
      ext ef
      constructor
      · rintro h
        obtain ⟨yz,hyz,rfl⟩ := Finset.mem_image.mp h
        exact (hm yz).mp hyz
      · intro h
        obtain ⟨hy,hz,_⟩ := Finset.mem_offDiag.mp h
        let yz : S × S := (⟨ef.1,hd hy⟩,⟨ef.2,hd hz⟩)
        exact Finset.mem_image.mpr ⟨yz,(hm yz).mpr h,rfl⟩
    unfold pairLoss
    rw [← he, Finset.sum_image hi.injOn]
    exact Finset.sum_le_sum fun yz _ => joint_induce (puncture 0) p S yz.1 yz.2 b

theorem lattice_lower (p : unitInterval) (x : Site d) :
    (p:ℝ) * (∑ e ∈ directions d, fullTau (puncture 0) p e x) -
      (p:ℝ)^2/2 * pairLoss p x ≤ fullTau (lattice d) p 0 x := by
  have hs := tendsto_finsetSum (directions d) fun e _ =>
    (box_convergence (puncture 0) p (cubes d) e x).2
  refine le_of_tendsto_of_tendsto ((hs.const_mul (p:ℝ)).sub_const _)
    (box_convergence (lattice d) p (cubes d) 0 x).2 ?_
  filter_upwards [eventually_inside (cubes d) (Set.finite_singleton 0),
    eventually_inside (cubes d) (Set.finite_singleton x),
    eventually_inside (cubes d) (directions d).finite_toSet] with n hn hx hd
  let := Fintype.ofFinite (cubes d n)
  exact box_lower p (cubes d n) (hn (mem_singleton _)) x (hx (mem_singleton _)) hd

end PercolationIR.SeedLimit
