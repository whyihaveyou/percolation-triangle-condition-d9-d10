import PercolationIR.FirstEdgeLimit
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! # Free-boundary exhaustion of Bernoulli bond percolation

Use one Bernoulli bit for every unordered pair of ambient vertices, as in
`FirstEdgeFinite`. Every box reads the same bit at each common pair. The full
two-point function is the probability of an actual open walk in the ambient
graph. Finite-volume convergence is derived from the finite support of a walk.

`boxApproximation` constructs both limits and the root-star bijection for
countable abelian groups with a finite step set. `lattice_firstEdgeKernel`
specializes to the `2d` nearest neighbours of the integer lattice.
-/

noncomputable section
open scoped Classical
open Filter Topology SimpleGraph MeasureTheory ProbabilityTheory
namespace PercolationIR.BoxExhaustion
open FirstEdgeFinite

section Law
variable {E F : Type*}

/-- The common Bernoulli law, including the degenerate parameters 0 and 1. -/
abbrev law (E : Type*) (p : unitInterval) : Measure (Config E) :=
  Measure.infinitePi (fun _ : E => bernoulliMeasure true false p)

/-- Selecting any family of distinct bits preserves the product law. -/
theorem law_pull (p : unitInterval) {f : E → F} (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Config F => fun i => ω (f i)) (law F p) (law E p) where
  measurable := Measurable.of_eval fun i => measurable_pi_apply (f i)
  map_eq := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : F => bernoulliMeasure true false p) hf

private theorem bit_real (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = factor p b := by
  cases b <;> simp [bernoulliMeasure_real_apply p (measurableSet_singleton _), factor]

/-- The probability of one finite configuration is precisely its product mass. -/
theorem law_singleton [Fintype E] (p : unitInterval) (ω : Config E) :
    (law E p).real {ω} = mass p ω := by
  rw [measureReal_def, law, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => bit_real p (ω i)

/-- Match the project's explicit finite sum on every event. -/
theorem law_finite [Fintype E] [DecidableEq E] (p : unitInterval) (A : Config E → Prop) :
    (law E p).real {ω | A ω} = prob p A := by
  let s := Finset.univ.filter A
  have hs : (s : Set (Config E)) = {ω | A ω} := by ext; simp [s]
  rw [← hs, ← sum_measureReal_singleton]
  simp only [s, law_singleton, Finset.sum_filter, prob]

end Law

section Graph
variable {V W : Type*}

/-- Full-space connection via a finite open walk (the empty walk is allowed). -/
def event (H : SimpleGraph V) (x y : V) : Set (Config (Sym2 V)) :=
  {ω | conn H x y ω}

/-- The full two-point probability is defined independently of the boxes. -/
def fullTau (H : SimpleGraph V) (p : unitInterval) (x y : V) : ℝ :=
  (law (Sym2 V) p).real (event H x y)

/-- Both endpoints must lie in `S`. The box event lives on ambient bits. -/
def boxEvent (H : SimpleGraph V) (S : Set V) (x y : V) : Set (Config (Sym2 V)) :=
  {ω | ∃ hx : x ∈ S, ∃ hy : y ∈ S,
    ((openGraph H ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- Selecting the unordered pairs of `S` commutes with opening the bonds. -/
theorem boxEvent_eq_preimage (H : SimpleGraph V) (S : Set V) (x y : S) :
    boxEvent H S x y = (fun ω : Config (Sym2 V) => fun e => ω (Sym2.map Subtype.val e)) ⁻¹'
      event (H.induce S) x y := by
  ext ω
  have h : ((openGraph H ω).induce S) =
      openGraph (H.induce S) (fun e => ω (Sym2.map Subtype.val e)) := by
    apply SimpleGraph.ext
    rfl
  constructor
  · rintro ⟨_, _, hr⟩
    rw [h] at hr
    exact hr
  · intro hr
    refine ⟨x.property, y.property, ?_⟩
    rw [h]
    exact hr

theorem measurable_boxEvent (H : SimpleGraph V) (S : Set V) [Finite S] (x y : V) :
    MeasurableSet (boxEvent H S x y) := by
  by_cases h : x ∈ S ∧ y ∈ S
  · rw [boxEvent_eq_preimage H S ⟨x, h.1⟩ ⟨y, h.2⟩]
    exact (Set.toFinite _).measurableSet.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  · have hempty : boxEvent H S x y = ∅ := Set.eq_empty_of_forall_notMem
      fun _ ⟨hx, hy, _⟩ => h ⟨hx, hy⟩
    rw [hempty]
    exact MeasurableSet.empty

/-- The induced graph reads distinct ambient bits with their exact joint law. -/
theorem tau_induce_eq (H : SimpleGraph V) (p : unitInterval) (S : Set V)
    [Fintype S] [DecidableEq S] (x y : S) :
    tau (H.induce S) p x y = (law (Sym2 V) p).real (boxEvent H S x y) := by
  rw [boxEvent_eq_preimage]
  have hf := law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S))))
  rw [hf.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  exact (law_finite p (conn (H.induce S) x y)).symm

/-- The same open walk survives enlarging the box. -/
theorem boxEvent_mono (H : SimpleGraph V) {S T : Set V} (h : S ⊆ T) (x y : V) :
    boxEvent H S x y ⊆ boxEvent H T x y := by
  rintro ω ⟨hx, hy, hr⟩
  exact ⟨h hx, h hy, hr.map ((openGraph H ω).induceHomOfLE h).toHom⟩

theorem boxEvent_subset (H : SimpleGraph V) (S : Set V) (x y : V) :
    boxEvent H S x y ⊆ event H x y := by
  rintro ω ⟨_, _, hr⟩
  exact hr.map (SimpleGraph.Embedding.induce S).toHom

/-- Any finite set of vertices eventually lies inside an exhaustion. -/
theorem eventually_inside (K : Set.FiniteExhaustion (Set.univ : Set V))
    {s : Set V} (hs : s.Finite) : ∀ᶠ n in atTop, s ⊆ K n := by
  change ∀ᶠ n in atTop, ∀ v ∈ s, v ∈ K n
  refine hs.eventually_all.mpr fun v _ => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show v ∈ ⋃ i, K i by simp)
  exact (eventually_ge_atTop n).mono fun _ h => K.mono h hn

/-- Pathwise exhaustion. The finite support of the witnessing walk furnishes
one box containing all its vertices, regardless of the size of the cluster. -/
theorem iUnion_boxEvent (H : SimpleGraph V) (K : Set.FiniteExhaustion (Set.univ : Set V))
    (x y : V) : (⋃ n, boxEvent H (K n) x y) = event H x y := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n => boxEvent_subset H (K n) x y) ?_
  rintro ω ⟨w⟩
  obtain ⟨n, hn⟩ := (eventually_inside K w.support.finite_toSet).exists
  have hw (v : V) (hv : v ∈ w.support) : v ∈ K n := hn hv
  exact Set.mem_iUnion.mpr ⟨n, hw x w.start_mem_support, hw y w.end_mem_support,
    ⟨w.induce (K n) hw⟩⟩

theorem measurable_event [Countable V] (H : SimpleGraph V) (x y : V) :
    MeasurableSet (event H x y) := by
  rw [← iUnion_boxEvent H Set.countable_univ.finiteExhaustion]
  exact MeasurableSet.iUnion fun _ => measurable_boxEvent _ _ _ _

theorem fullTau_self (H : SimpleGraph V) (p : unitInterval) (x : V) :
    fullTau H p x x = 1 := by
  have h : event H x x = Set.univ := Set.eq_univ_of_forall fun _ => Reachable.refl x
  simp [fullTau, h, measureReal_def]

theorem fullTau_comm (H : SimpleGraph V) (p : unitInterval) (x y : V) :
    fullTau H p x y = fullTau H p y x := by
  have h : event H x y = event H y x := by
    ext ω
    exact ⟨fun h => Reachable.symm h, fun h => Reachable.symm h⟩
  rw [fullTau, fullTau, h]

theorem fullTau_finite [Fintype V] [DecidableEq V] (H : SimpleGraph V) (p : unitInterval)
    (x y : V) : fullTau H p x y = tau H p x y := law_finite p (conn H x y)

/-- An injective graph homomorphism sends each open walk in the pulled-back
configuration to an open walk on the target graph. No inducedness is needed. -/
theorem fullTau_le_of_injective [Countable V] {H : SimpleGraph V} {J : SimpleGraph W}
    (p : unitInterval) (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ ⦃a b⦄, H.Adj a b → J.Adj (f a) (f b)) (x y : V) :
    fullTau H p x y ≤ fullTau J p (f x) (f y) := by
  unfold fullTau
  rw [← (law_pull p (Sym2.map.injective hf)).measureReal_preimage
    (measurable_event H x y).nullMeasurableSet]
  refine measureReal_mono ?_
  intro ω hω
  let ω' : Config (Sym2 V) := fun e => ω (Sym2.map f e)
  let φ : openGraph H ω' →g openGraph J ω :=
    ⟨f, fun h => ⟨hadj h.1, h.2⟩⟩
  exact Reachable.map φ (show (openGraph H ω').Reachable x y from hω)

/-- Coupling for the explicit finite product sums on *different* vertex sets. -/
theorem tau_le_of_injective [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {J : SimpleGraph W} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ ⦃a b⦄, H.Adj a b → J.Adj (f a) (f b)) (x y : V) :
    tau H p x y ≤ tau J p (f x) (f y) := by
  simpa only [fullTau_finite] using
    fullTau_le_of_injective (H := H) (J := J) ⟨p, hp, hp'⟩ f hf hadj x y

/-- Monotone convergence from below, including boxes omitting an endpoint
(where the box probability is zero). -/
theorem box_convergence (H : SimpleGraph V) (p : unitInterval)
    (K : Set.FiniteExhaustion (Set.univ : Set V)) (x y : V) :
    Monotone (fun n => (law (Sym2 V) p).real (boxEvent H (K n) x y)) ∧
    Tendsto (fun n => (law (Sym2 V) p).real (boxEvent H (K n) x y)) atTop
      (𝓝 (fullTau H p x y)) := by
  have hm : Monotone (fun n => boxEvent H (K n) x y) :=
    fun _ _ h => boxEvent_mono H (K.mono h) x y
  refine ⟨fun _ _ h => measureReal_mono (hm h), ?_⟩
  have ht := tendsto_measure_iUnion_atTop (μ := law (Sym2 V) p) hm
  rw [iUnion_boxEvent] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- The original finite-graph `tau` tends to the full product-law probability
along any nested finite exhaustion containing both endpoints. -/
theorem tendsto_tau_induce (H : SimpleGraph V) (p : unitInterval)
    (K : Set.FiniteExhaustion (Set.univ : Set V))
    [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    {x y : V} (hx : ∀ n, x ∈ K n) (hy : ∀ n, y ∈ K n) :
    Tendsto (fun n => tau (H.induce (K n)) p ⟨x, hx n⟩ ⟨y, hy n⟩) atTop
      (𝓝 (fullTau H p x y)) := by
  simp only [tau_induce_eq]
  exact (box_convergence H p K x y).2

end Graph

section Translation
variable {G : Type} [AddCommGroup G] {H : SimpleGraph G} {D : Finset G}

/-- Rooted two-point function for the unrestricted Bernoulli model. -/
def kernel (H : SimpleGraph G) (p : unitInterval) (z : G) : ℝ := fullTau H p 0 z

variable [Countable G]

/-- Translate the target to zero on the full graph. No translation of a
finite box is used. Only the deterministic adjacency description is needed. -/
theorem fullTau_eq_kernel (hD : ∀ a b, H.Adj a b ↔ b - a ∈ D)
    (p : unitInterval) (x y : G) : fullTau H p x y = kernel H p (x - y) := by
  have subAdj : ∀ ⦃a b⦄, H.Adj a b → H.Adj (a - y) (b - y) := by
    intro a b h
    rw [hD, show b - y - (a - y) = b - a by abel]
    exact (hD _ _).mp h
  have addAdj : ∀ ⦃a b⦄, H.Adj a b → H.Adj (a + y) (b + y) := by
    intro a b h
    rw [hD, show b + y - (a + y) = b - a by abel]
    exact (hD _ _).mp h
  rw [fullTau_comm, kernel]
  apply le_antisymm
  · simpa only [sub_self] using fullTau_le_of_injective (H := H) (J := H) p
      (fun a => a - y) (Equiv.subRight y).injective subAdj y x
  · simpa only [zero_add, sub_add_cancel] using fullTau_le_of_injective (H := H) (J := H) p
      (fun a => a + y) (Equiv.addRight y).injective addAdj 0 (x - y)

/-- Drop an initial segment without changing the shape of any box. -/
private def later (L : Set.FiniteExhaustion (Set.univ : Set G)) (n₀ : ℕ) :
    Set.FiniteExhaustion (Set.univ : Set G) where
  toFun n := L (n₀ + n)
  finite' n := L.finite' _
  subset_succ' n := L.subset_succ _
  iUnion_eq' := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show z ∈ ⋃ i, L i by simp)
    exact Set.mem_iUnion.mpr ⟨n, L.mono (Nat.le_add_left n n₀) hn⟩

/-- Start a given exhaustion once it contains the whole root star and target.
The two limits refer to the infinite product probability, with no assumption
on cluster finiteness. -/
def boxApproximationAlong (L : Set.FiniteExhaustion (Set.univ : Set G))
    (hD : ∀ a b, H.Adj a b ↔ b - a ∈ D)
    (p : unitInterval) {x : G} (hx : x ≠ 0) : BoxApproximation D (kernel H p) p x := by
  have h := (eventually_inside L ((D.finite_toSet.insert x).insert 0)).exists
  let K := later L h.choose
  have hB (n : ℕ) : insert 0 (insert x (D : Set G)) ⊆ K n :=
    h.choose_spec.trans (L.mono (Nat.le_add_right _ n))
  have h0 (n : ℕ) : (0 : G) ∈ K n := hB n (Or.inl rfl)
  have ht (n : ℕ) : x ∈ K n := hB n (Or.inr (Or.inl rfl))
  have hd (n : ℕ) (e : G) (he : e ∈ D) : e ∈ K n := hB n (Or.inr (Or.inr he))
  let step (n : ℕ) (e : G) : K n := if he : e ∈ D then ⟨e, hd n e he⟩ else ⟨0, h0 n⟩
  have hstep (n : ℕ) (e : G) (he : e ∈ D) : step n e = ⟨e, hd n e he⟩ := dite_eq_left he
  letI fin : ∀ n, Fintype (K n) := fun n => Fintype.ofFinite (K n)
  letI dec : ∀ n, DecidableEq (K n) := fun _ => Classical.typeDecidableEq _
  refine {
    V := fun n => K n
    finite := fin
    eq := dec
    graph := fun n => H.induce (K n)
    a := fun n => ⟨0, h0 n⟩
    b := fun n => ⟨x, ht n⟩
    step := step
    distinct := fun _ h => hx (congrArg Subtype.val h).symm
    bij := ?_
    rootLimit := ?_
    stepLimit := ?_ }
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      change H.Adj 0 (step n e).val
      rw [hstep n e he]
      simpa only [hD, sub_zero, Finset.mem_coe] using he
    · intro e he f hf hef
      rw [hstep n e he, hstep n f hf] at hef
      exact congrArg Subtype.val hef
    · intro y hy
      change H.Adj 0 y.val at hy
      have he : y.val ∈ D := by simpa only [hD, sub_zero] using hy
      exact ⟨y.val, he, hstep n _ he⟩
  · simpa only [fullTau_eq_kernel hD, zero_sub] using tendsto_tau_induce H p K h0 ht
  · intro e he
    simp only [hstep _ e he]
    simpa only [fullTau_eq_kernel hD] using tendsto_tau_induce H p K (fun n => hd n e he) ht

/-- Countability alone supplies a finite exhaustion. -/
def boxApproximation (hD : ∀ a b, H.Adj a b ↔ b - a ∈ D)
    (p : unitInterval) {x : G} (hx : x ≠ 0) : BoxApproximation D (kernel H p) p x :=
  boxApproximationAlong Set.countable_univ.finiteExhaustion hD p hx

/-- First-edge inequality on the infinite graph at every Bernoulli parameter. -/
theorem kernel_first_edge (hD : ∀ a b, H.Adj a b ↔ b - a ∈ D)
    (p : unitInterval) {x : G} (hx : x ≠ 0) :
    kernel H p (-x) ≤ (p : ℝ) * ∑ e ∈ D, kernel H p (e - x) :=
  first_edge_of_box_approximation p.property.1 p.property.2 (boxApproximation hD p hx)

/-- Supply the probability, normalization and box fields of `FirstEdgeKernel`.
The remaining inputs concern the deterministic directions, the common
neighbour value and the two separate diagram bounds. -/
theorem firstEdgeKernel (hD : ∀ a b, H.Adj a b ↔ b - a ∈ D) (p : unitInterval)
    {v m u : ℝ} (hd : D.Nonempty) (hv : ∀ e ∈ D, kernel H p e = v)
    (pair : ∀ e ∈ D, ∀ S : Finset G, 0 ∉ S → e ∉ S →
      ∑ x ∈ S, kernel H p x * kernel H p (e - x) ≤ m)
    (shift : ∀ e ∈ D, ∀ F : Finset (G × G), ∑ xy ∈ F, shiftedTriangleTerm (kernel H p) e xy ≤ u) :
    FirstEdgeKernel (kernel H p) D p v m u := by
  refine first_edge_kernel_of_boxes p.property.1 p.property.2
    (fun _ hx => ⟨boxApproximation hD p hx⟩) (fun _ => measureReal_nonneg)
    (fullTau_self H p 0) hd ?_ pair shift
  intro e he
  have ha : H.Adj 0 e := (hD 0 e).mpr (by rwa [sub_zero])
  exact ⟨ha.ne.symm, hv e he⟩

end Translation

section Lattice
variable {d : ℕ}

abbrev Site (d : ℕ) := Fin d → ℤ

/-- Positive coordinate unit vector. -/
def axis (i : Fin d) : Site d := fun j => if j = i then 1 else 0

def directions (d : ℕ) : Finset (Site d) :=
  Finset.univ.image axis ∪ Finset.univ.image (fun i => -axis i)

theorem mem_directions (z : Site d) : z ∈ directions d ↔
    (∃ i, axis i = z) ∨ (∃ i, -axis i = z) := by simp [directions]

private theorem axis_injective : Function.Injective (axis (d := d)) := by
  intro i j h
  by_contra hne
  simpa [axis, hne] using congrFun h i

theorem card_directions (d : ℕ) : (directions d).card = 2 * d := by
  have hdis : Disjoint (Finset.univ.image (axis (d := d)))
      (Finset.univ.image (fun i : Fin d => -axis i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hz'
    have h' := congrFun h i
    by_cases hij : i = j <;> norm_num [axis, hij] at h'
  have hn : Function.Injective (fun i : Fin d => -axis i) :=
    fun _ _ h => axis_injective (neg_injective h)
  rw [directions, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ axis_injective,
    Finset.card_image_of_injective _ hn, Finset.card_univ, Fintype.card_fin, two_mul]

/-- Ordinary nearest-neighbour graph on `ℤᵈ`. -/
def lattice (d : ℕ) : SimpleGraph (Site d) where
  Adj x y := y - x ∈ directions d
  symm := by
    constructor
    intro x y h
    rw [← neg_sub y x]
    rcases (mem_directions _).mp h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (mem_directions _).mpr (.inr ⟨i, congrArg Neg.neg hi⟩)
    · exact (mem_directions _).mpr (.inl ⟨i, by rw [← hi, neg_neg]⟩)
  loopless := by
    constructor
    intro x h
    rw [sub_self] at h
    rcases (mem_directions _).mp h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      simpa [axis] using congrFun hi i

theorem lattice_adj (a b : Site d) : (lattice d).Adj a b ↔ b - a ∈ directions d := Iff.rfl

/-- Standard free boxes `[-n,n]^d` in the integer lattice. -/
def cubes (d : ℕ) : Set.FiniteExhaustion (Set.univ : Set (Site d)) where
  toFun n := {z | ∀ i, z i ∈ Set.Icc (-(n : ℤ)) (n : ℤ)}
  finite' n := (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-(n : ℤ)) (n : ℤ)).to_subtype
  subset_succ' n := by
    intro z hz i
    have h := Set.mem_Icc.mp (hz i)
    exact Set.mem_Icc.mpr (by omega)
  iUnion_eq' := by
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
    refine ⟨Finset.univ.sup (fun i => (z i).natAbs), fun i => Set.mem_Icc.mpr ?_⟩
    have h := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
    omega

/-- The standard free-box sequence, with endpoints outside a box given
probability zero, increases to the lattice two-point function. -/
theorem cube_convergence (p : unitInterval) (x y : Site d) :
    Monotone (fun n => (law (Sym2 (Site d)) p).real (boxEvent (lattice d) (cubes d n) x y)) ∧
    Tendsto (fun n => (law (Sym2 (Site d)) p).real (boxEvent (lattice d) (cubes d n) x y))
      atTop (𝓝 (kernel (lattice d) p (x - y))) := by
  rw [← fullTau_eq_kernel lattice_adj]
  exact box_convergence (lattice d) p (cubes d) x y

/-- The concrete `BoxApproximation` uses a tail of the standard cubes. -/
def latticeBoxApproximation (p : unitInterval) {x : Site d} (hx : x ≠ 0) :
    BoxApproximation (directions d) (kernel (lattice d) p) p x :=
  boxApproximationAlong (cubes d) lattice_adj p hx

private def permute (σ : Equiv.Perm (Fin d)) (x : Site d) : Site d := fun i => x (σ.symm i)

private theorem permute_axis (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permute σ (axis i) = axis (σ i) := by
  funext j
  simp only [permute, axis, Equiv.symm_apply_eq]

private theorem axis_le (p : unitInterval) (i j : Fin d) :
    kernel (lattice d) p (axis i) ≤ kernel (lattice d) p (axis j) := by
  let σ := Equiv.swap i j
  have hinj : Function.Injective (permute σ) := by
    intro a b h
    funext k
    simpa only [permute, Equiv.symm_apply_apply] using congrFun h (σ k)
  have hadj : ∀ ⦃a b⦄, (lattice d).Adj a b → (lattice d).Adj (permute σ a) (permute σ b) := by
    intro a b h
    change permute σ (b - a) ∈ directions d
    rcases (mem_directions _).mp h with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk, permute_axis]
      exact (mem_directions _).mpr (.inl ⟨_, rfl⟩)
    · rw [← hk]
      change -permute σ (axis k) ∈ directions d
      rw [permute_axis]
      exact (mem_directions _).mpr (.inr ⟨_, rfl⟩)
  have h := fullTau_le_of_injective (H := lattice d) (J := lattice d) p
    (permute σ) hinj hadj 0 (axis i)
  rw [permute_axis, show σ i = j from Equiv.swap_apply_left _ _] at h
  exact h

/-- Permuting coordinates and reversing an undirected connection prove
equality of all `2d` one-step probabilities on the ambient lattice. -/
theorem lattice_neighbour (p : unitInterval) (i : Fin d) (e : Site d) (he : e ∈ directions d) :
    kernel (lattice d) p e = kernel (lattice d) p (axis i) := by
  have heq (j : Fin d) := le_antisymm (axis_le p j i) (axis_le p i j)
  rcases (mem_directions _).mp he with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact heq j
  · have h := fullTau_eq_kernel lattice_adj p 0 (axis j)
    rw [zero_sub] at h
    exact h.symm.trans (heq j)

/-- Only the two diagram estimates remain as inputs to the lattice kernel.
Choosing `i : Fin d` specifies a reference neighbour and ensures `d > 0`. -/
theorem lattice_firstEdgeKernel (p : unitInterval) (i : Fin d) {m u : ℝ}
    (pair : ∀ e ∈ directions d, ∀ S : Finset (Site d), 0 ∉ S → e ∉ S →
      ∑ x ∈ S, kernel (lattice d) p x * kernel (lattice d) p (e - x) ≤ m)
    (shift : ∀ e ∈ directions d, ∀ F : Finset (Site d × Site d),
      ∑ xy ∈ F, shiftedTriangleTerm (kernel (lattice d) p) e xy ≤ u) :
    FirstEdgeKernel (kernel (lattice d) p) (directions d) p (kernel (lattice d) p (axis i)) m u :=
  firstEdgeKernel lattice_adj p ⟨axis i, (mem_directions _).mpr (.inl ⟨i, rfl⟩)⟩
    (lattice_neighbour p i) pair shift

end Lattice
end PercolationIR.BoxExhaustion
