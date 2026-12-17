import PercolationIR.SharpPivot
import PercolationIR.ClusterResampling
import PercolationIR.BoxExhaustion

/-! Independence of the Duminil-Copin–Tassion safe-set fibre and the open
induced graph inside that set, by exchanging internal bits of two samples. -/
noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.SharpResample
open FirstEdgeFinite PivotalBridge ClusterResampling BoxExhaustion

variable {V : Type*}

open SharpPivot

theorem mem_safe {G : SimpleGraph V} {B : Set V} {ω : Config (Sym2 V)} {x : V} :
    x ∈ safe G B ω ↔ ¬ ∃ y ∈ B, conn G x y ω := Iff.rfl

variable [Fintype V]

/-- If the safe set is `S`, changing any collection of bits internal to `S`
preserves every cluster rooted in `B`, and hence the safe set. -/
theorem safe_eq_of_agree {G : SimpleGraph V} {B S : Set V} {ω η : Config (Sym2 V)}
    (hs : safe G B ω = S) (h : ∀ e ∈ touching Sᶜ.toFinset, η e = ω e) :
    safe G B η = S := by
  have hc (y : V) (hy : y ∈ B) : cluster G y η = cluster G y ω := by
    apply cluster_eq_of_agree
    rintro e ⟨x, hx, hxy⟩
    refine h e ⟨x, hx, Set.mem_toFinset.mpr ?_⟩
    rw [← hs]
    exact fun hx' => hx' ⟨y, hy, Reachable.symm (mem_cluster.mp hxy)⟩
  rw [← hs]
  ext x
  rw [mem_safe, mem_safe]
  apply not_congr
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hx := mem_cluster.mpr (Reachable.symm hxy)
    rw [hc y hy] at hx
    exact ⟨y, hy, Reachable.symm (mem_cluster.mp hx)⟩
  · rintro ⟨y, hy, hxy⟩
    have hx := mem_cluster.mpr (Reachable.symm hxy)
    rw [← hc y hy] at hx
    exact ⟨y, hy, Reachable.symm (mem_cluster.mp hx)⟩

/-- The fixed fibre is invariant in both directions. -/
theorem safe_mix_iff (G : SimpleGraph V) (B S : Set V) (ω η : Config (Sym2 V)) :
    safe G B (mix Sᶜ.toFinset ω η) = S ↔ safe G B ω = S := by
  constructor
  · intro hs
    exact safe_eq_of_agree hs (fun _ he => (ite_eq_left he).symm)
  · intro hs
    exact safe_eq_of_agree hs (fun _ he => ite_eq_left he)

/-- The induced graph uses entirely the second sample. -/
theorem induce_mix (G : SimpleGraph V) (S : Set V) (ω η : Config (Sym2 V)) :
    (openGraph G (mix Sᶜ.toFinset ω η)).induce S = (openGraph G η).induce S := by
  apply SimpleGraph.ext
  funext x y
  have h : s(x.val, y.val) ∉ touching Sᶜ.toFinset := by
    simp only [touching_pair, Set.mem_toFinset, Set.mem_compl_iff, x.property, y.property,
      not_true_eq_false, or_self, not_false_eq_true]
  apply propext
  simp only [induce_adj, openGraph, mix, ite_eq_right h]

variable [DecidableEq V]

/-- Resample all bits with both endpoints outside `K` using a second copy.
This fixed-set swap is a permutation preserving the joint product mass. -/
private theorem prob_mix (p : ℝ) (K : Finset V) (A : Config (Sym2 V) → Prop) :
    prob p A = ∑ ω, mass p ω * prob p (fun η => A (mix K ω η)) := by
  let swap (z : Config (Sym2 V) × Config (Sym2 V)) := (mix K z.1 z.2, mix K z.2 z.1)
  have hi : Function.Involutive swap := by
    rintro ⟨ω, η⟩
    simp only [swap, mix_twice]
  have hm (ω η : Config (Sym2 V)) :
      mass p (mix K ω η) * mass p (mix K η ω) = mass p ω * mass p η := by
    unfold mass
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h : e ∈ touching K <;> simp [mix, h, mul_comm]
  let F (z : Config (Sym2 V) × Config (Sym2 V)) :=
    if A z.1 then mass p z.1 * mass p z.2 else 0
  have total : (∑ η : Config (Sym2 V), mass p η) = 1 := by
    simpa only [prob, ite_true] using prob_univ (E := Sym2 V) p
  calc
    prob p A = ∑ z, F z := by
      rw [Fintype.sum_prod_type, prob]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : A ω <;> simp [F, h, ← Finset.mul_sum, total]
    _ = ∑ z, F (swap z) := (Equiv.sum_comp (hi.toPerm swap) F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [prob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      dsimp only [F, swap]
      rw [hm, mul_ite, mul_zero]

/-- The entire induced open graph is independent of the fixed safe-set event.
No conditioning or division by the mass of that event is used. -/
theorem prob_safe_induce (G : SimpleGraph V) (B S : Set V) (p : ℝ)
    (A : SimpleGraph S → Prop) :
    prob p (fun ω => safe G B ω = S ∧ A ((openGraph G ω).induce S)) =
      prob p (fun ω => safe G B ω = S) * prob p (fun ω => A ((openGraph G ω).induce S)) := by
  rw [prob_mix p Sᶜ.toFinset, prob, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [safe_mix_iff, induce_mix]
  by_cases h : safe G B ω = S <;> simp [h, prob]

/-- Internal connection of two ambient vertices, with both endpoints required
in `S` even when the walk is empty. -/
theorem prob_safe_inside (G : SimpleGraph V) (B S : Set V) (a b : V) (p : ℝ) :
    prob p (fun ω => safe G B ω = S ∧ inside G S a b ω) =
      prob p (fun ω => safe G B ω = S) * prob p (inside G S a b) :=
  prob_safe_induce G B S p (fun H => ∃ ha : a ∈ S, ∃ hb : b ∈ S,
    H.Reachable ⟨a, ha⟩ ⟨b, hb⟩)

end PercolationIR.SharpResample
