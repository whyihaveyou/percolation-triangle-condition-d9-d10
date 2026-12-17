import PercolationIR.PivotalBridge

/-! # Resampling the exterior of a finite open cluster

For a pair of configurations, exchange all bits with both endpoints outside
the root cluster of the first configuration. This preserves that cluster, so
the exchange is an involution on each cluster fibre. It preserves joint mass
even when the fibre has probability zero. -/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.ClusterResampling
open FirstEdgeFinite PivotalBridge

variable {V : Type*} {G : SimpleGraph V} {r t a b : V} {ω η : Config (Sym2 V)}

/-- All unordered pairs incident to the set, including unused bits. -/
def touching (K : Finset V) : Set (Sym2 V) := {e | ∃ x ∈ e, x ∈ K}

@[simp] theorem touching_pair {K : Finset V} {u v : V} :
    s(u,v) ∈ touching K ↔ u ∈ K ∨ v ∈ K := by
  change (∃ x ∈ s(u,v), x ∈ K) ↔ _
  simp only [Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]

/-- Connectivity off `K`. Deleting incident edges alone would still allow
an empty walk at a vertex of `K`. -/
def offConn (G : SimpleGraph V) (K : Finset V) (b t : V) (ω : Config (Sym2 V)) : Prop :=
  b ∉ K ∧ t ∉ K ∧ conn (G.deleteEdges (touching K)) b t ω

@[simp] theorem offConn_self (G : SimpleGraph V) (K : Finset V) (b : V)
    (ω : Config (Sym2 V)) : offConn G K b b ω ↔ b ∉ K :=
  ⟨fun h => h.1, fun h => ⟨h, h, Reachable.rfl⟩⟩

theorem offConn_conn {K : Finset V} (h : offConn G K b t ω) : conn G b t ω := by
  have ht := h.2.2
  unfold conn at ht
  rw [openGraph_delete] at ht
  exact ht.mono (deleteEdges_le _)

/-- Keep bits incident to `K` from `ω`, and take all other bits from `η`. -/
def mix (K : Finset V) (ω η : Config (Sym2 V)) : Config (Sym2 V) :=
  fun e => if e ∈ touching K then ω e else η e

theorem mix_twice (K : Finset V) (ω η : Config (Sym2 V)) :
    mix K (mix K ω η) (mix K η ω) = ω := by
  funext e
  by_cases h : e ∈ touching K <;> simp [mix, h]

theorem offConn_mix (G : SimpleGraph V) (K : Finset V) (b t : V)
    (ω η : Config (Sym2 V)) : offConn G K b t (mix K ω η) ↔ offConn G K b t η := by
  have he : openGraph (G.deleteEdges (touching K)) (mix K ω η) =
      openGraph (G.deleteEdges (touching K)) η := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    by_cases h : s(u,v) ∈ touching K <;>
      simp only [openGraph, deleteEdges_adj, mix, h, not_true_eq_false, and_false, false_and,
        ite_false]
  unfold offConn conn
  rw [he]

variable [Fintype V]

/-- Every step of a walk from an exterior vertex stays outside the root
cluster in this same configuration. -/
theorem offConn_cluster_iff : offConn G (cluster G r ω) b t ω ↔
    ¬ conn G r b ω ∧ conn G b t ω := by
  constructor
  · exact fun h => ⟨fun hb => h.1 (mem_cluster.mpr hb), offConn_conn h⟩
  rintro ⟨hb, ht⟩
  have hb' : b ∉ cluster G r ω := fun h => hb (mem_cluster.mp h)
  refine ⟨hb', ?_⟩
  unfold conn at ht
  rw [reachable_iff_reflTransGen] at ht
  induction ht with
  | refl => exact ⟨hb', Reachable.rfl⟩
  | @tail u v _ huv ih =>
    have hv : v ∉ cluster G r ω := fun h =>
      ih.1 (mem_cluster.mpr (Reachable.trans (mem_cluster.mp h) huv.symm.reachable))
    have he : (openGraph (G.deleteEdges (touching (cluster G r ω))) ω).Adj u v :=
      ⟨deleteEdges_adj.mpr ⟨huv.1, fun h => (touching_pair.mp h).elim ih.1 hv⟩, huv.2⟩
    exact ⟨hv, Reachable.trans ih.2 he.reachable⟩

theorem oriented_iff_offConn : oriented G r t a b ω ↔
    a ∈ cluster G r ω ∧ offConn G (cluster G r ω) b t ω := by
  rw [oriented_iff_exit, offConn_cluster_iff, mem_cluster, and_assoc]

/-- Agreement on the edges incident to the original root cluster suffices
for equality of clusters, even if the exterior is changed arbitrarily. -/
theorem cluster_eq_of_agree (h : ∀ e ∈ touching (cluster G r ω), η e = ω e) :
    cluster G r η = cluster G r ω := by
  have step {u v : V} (hu : conn G r u ω) : η s(u,v) = ω s(u,v) :=
    h _ (touching_pair.mpr (.inl (mem_cluster.mpr hu)))
  ext t
  rw [mem_cluster, mem_cluster]
  constructor
  · intro ht
    unfold conn at ht
    rw [reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => exact Reachable.rfl
    | tail _ huv ih =>
      exact Reachable.trans ih (Adj.reachable ⟨huv.1, (step ih).symm.trans huv.2⟩)
  · intro ht
    unfold conn at ht
    rw [reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => exact Reachable.rfl
    | tail hu huv ih =>
      have hr := (reachable_iff_reflTransGen _ _).mpr hu
      exact Reachable.trans ih (Adj.reachable ⟨huv.1, (step hr).trans huv.2⟩)

theorem cluster_mix (G : SimpleGraph V) (r : V) (ω η : Config (Sym2 V)) :
    cluster G r (mix (cluster G r ω) ω η) = cluster G r ω := by
  apply cluster_eq_of_agree
  intro e he
  exact ite_eq_left he

/-- Swap exterior bits of the two samples using the first sample's cluster. -/
def swapOutside (G : SimpleGraph V) (r : V) (z : Config (Sym2 V) × Config (Sym2 V)) :
    Config (Sym2 V) × Config (Sym2 V) :=
  (mix (cluster G r z.1) z.1 z.2, mix (cluster G r z.1) z.2 z.1)

theorem swapOutside_involutive (G : SimpleGraph V) (r : V) :
    Function.Involutive (swapOutside G r) := by
  rintro ⟨ω, η⟩
  simp only [swapOutside, cluster_mix, mix_twice]

theorem oriented_swapOutside (G : SimpleGraph V) (r t a b : V) (ω η : Config (Sym2 V)) :
    oriented G r t a b (swapOutside G r (ω, η)).1 ↔
      a ∈ cluster G r ω ∧ offConn G (cluster G r ω) b t η := by
  rw [oriented_iff_offConn]
  simp only [swapOutside, cluster_mix, offConn_mix]

/-- On each coordinate the product of the two Bernoulli factors is unchanged. -/
theorem mass_swapOutside (G : SimpleGraph V) (r : V) (p : ℝ)
    (z : Config (Sym2 V) × Config (Sym2 V)) :
    mass p (swapOutside G r z).1 * mass p (swapOutside G r z).2 =
      mass p z.1 * mass p z.2 := by
  unfold mass
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : e ∈ touching (cluster G r z.1) <;> simp [swapOutside, mix, h, mul_comm]

variable [DecidableEq V]

/-- An arbitrary event may be evaluated after resampling the exterior.
The inner probability uses an independent copy of the full product law. -/
theorem prob_resample (G : SimpleGraph V) (r : V) (p : ℝ) (A : Config (Sym2 V) → Prop) :
    prob p A = ∑ ω, mass p ω * prob p (fun η => A (mix (cluster G r ω) ω η)) := by
  let F (z : Config (Sym2 V) × Config (Sym2 V)) :=
    if A z.1 then mass p z.1 * mass p z.2 else 0
  have total : (∑ η : Config (Sym2 V), mass p η) = 1 := by
    simpa only [prob, ite_true] using prob_univ (E := Sym2 V) p
  let σ := (swapOutside_involutive G r).toPerm (swapOutside G r)
  calc
    prob p A = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      unfold prob
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : A ω <;> simp [F, h, ← Finset.mul_sum, total]
    _ = ∑ z, F (swapOutside G r z) := (Equiv.sum_comp σ F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [prob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      dsimp only [F]
      rw [mass_swapOutside, mul_ite, mul_zero]
      rfl

/-- The finite two-point probability with every vertex of `K` excluded. -/
def tauOff (G : SimpleGraph V) (p : ℝ) (K : Finset V) (b t : V) : ℝ :=
  prob p (offConn G K b t)

/-- Directed exit formula with an arbitrary additional test on the root cluster. -/
theorem prob_oriented_cluster_test (G : SimpleGraph V) (p : ℝ) (r t a b : V)
    (B : Finset V → Prop) :
    prob p (fun ω => B (cluster G r ω) ∧ oriented G r t a b ω) =
      ∑ ω, if B (cluster G r ω) ∧ a ∈ cluster G r ω then
        mass p ω * tauOff G p (cluster G r ω) b t else 0 := by
  rw [prob_resample G r]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hη (η : Config (Sym2 V)) :
      oriented G r t a b (mix (cluster G r ω) ω η) ↔
        a ∈ cluster G r ω ∧ offConn G (cluster G r ω) b t η :=
    oriented_swapOutside G r t a b ω η
  by_cases h : B (cluster G r ω) ∧ a ∈ cluster G r ω <;>
    simp [cluster_mix, hη, ← and_assoc, h, tauOff, prob, -mem_cluster]

/-- On the fibre of a specified cluster the fresh two-point probability is
constant. This identity does not divide by the probability of the fibre. -/
theorem prob_oriented_cluster_eq (G : SimpleGraph V) (p : ℝ) (r t a b : V) (K : Finset V) :
    prob p (fun ω => cluster G r ω = K ∧ oriented G r t a b ω) =
      prob p (fun ω => cluster G r ω = K) *
        (if a ∈ K then tauOff G p K b t else 0) := by
  rw [prob_oriented_cluster_test G p r t a b (fun L => L = K), prob, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : cluster G r ω = K <;> simp [h, mul_ite]

/-- The first configuration supplies the root cluster and the second tests
connectivity off it. All endpoints may coincide. No parameter is divided out. -/
theorem prob_oriented_resampled (G : SimpleGraph V) (p : ℝ) (r t a b : V) :
    prob p (oriented G r t a b) =
      ∑ ω, if a ∈ cluster G r ω then mass p ω * tauOff G p (cluster G r ω) b t else 0 := by
  simpa only [true_and] using prob_oriented_cluster_test G p r t a b (fun _ => True)

end PercolationIR.ClusterResampling
