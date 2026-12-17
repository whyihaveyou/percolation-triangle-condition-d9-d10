import PercolationIR.ExitSharp

/-! Restore a finite subset of an induced graph to its ambient lattice.
The extra layer of neighbours is essential: every exit of a trial set
must remain an actual edge of the graph on which Russo's formula is used. -/
noncomputable section
open SimpleGraph MeasureTheory Set
open scoped Classical
namespace PercolationIR.SharpEmbed
open FirstEdgeFinite BoxExhaustion BernoulliCluster ExitBox RussoBridge
variable {d : ℕ} {T : Finset (Site d)}

def project (A : Set ↥T) : Finset (Site d) := A.toFinset.image Subtype.val

theorem mem_project {A : Set ↥T} {x : ↥T} : x.val ∈ project A ↔ x ∈ A := by
  simp [project, Subtype.val_injective.eq_iff]

theorem cast_project {A : Set ↥T} {x : Site d} (hx : x ∈ project A) : x ∈ T := by
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

/-- Restricting twice is the same event as restricting once. -/
theorem nested (A : Set ↥T) (a b : ↥T) :
    boxEvent (lattice d) (project A) a.val b.val =
      (fun ω : Ω d => fun e : Sym2 ↥T => ω (Sym2.map Subtype.val e)) ⁻¹'
        boxEvent ((lattice d).induce (T : Set (Site d))) A a b := by
  ext ω
  let H := openGraph (lattice d) ω
  let U := (project A : Set (Site d))
  let up : (H.induce U) →g ((H.induce (T : Set (Site d))).induce A) :=
    ⟨(fun x => ⟨⟨x.val, cast_project x.property⟩, mem_project.mp x.property⟩), fun h => h⟩
  let dn : ((H.induce (T : Set (Site d))).induce A) →g (H.induce U) :=
    ⟨(fun x => ⟨x.val.val, mem_project.mpr x.property⟩), fun h => h⟩
  constructor
  · rintro ⟨ha,hb,hw⟩
    exact ⟨mem_project.mp ha, mem_project.mp hb, hw.map up⟩
  · rintro ⟨ha,hb,hw⟩
    exact ⟨mem_project.mpr ha, mem_project.mpr hb, hw.map dn⟩

theorem inside_eq (A : Set ↥T) (a b : ↥T) (p : unitInterval) :
    prob p (fun ω => ω ∈ boxEvent ((lattice d).induce (T : Set (Site d))) A a b) =
      (μ d p).real (boxEvent (lattice d) (project A) a.val b.val) := by
  rw [nested]
  have h := law_pull p (Sym2.map.injective (Subtype.val_injective (p := (· ∈ T))))
  rw [h.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  exact (law_finite p _).symm

/-- The trial-set weight in a finite graph, with both endpoints kept. -/
def phi {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : V) (A : Set V)
    (p : ℝ) : ℝ := p * ∑ e ∈ (arcs G).filter (fun e => e.1 ∈ A ∧ e.2 ∉ A),
      prob p (fun ω => ω ∈ boxEvent G A a e.1)

/-- Every ordered exit of the trial set is a distinct lattice exit, and
conversely when the ambient box covers its full first neighbourhood. -/
theorem phi_eq (A : Set ↥T) (a : ↥T) (ha : a.val = 0)
    (cover : ∀ x ∈ A, ∀ y : Site d, (lattice d).Adj x.val y → y ∈ T) (p : unitInterval) :
    phi ((lattice d).induce (T : Set (Site d))) a A p = exitSum (project A) p := by
  rw [phi, exitSum_eq]
  apply congrArg ((p:ℝ) * ·)
  refine Finset.sum_bij (fun e _ => (e.1.val, e.2.val - e.1.val)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨he',hi,ho⟩ := Finset.mem_filter.mp he
    exact mem_exits_sub.mpr ⟨mem_project.mpr hi, (mem_arcs _ e).mp he', mt mem_project.mp ho⟩
  · rintro ⟨a,b⟩ _ ⟨c,y⟩ _ he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    rw [h1] at h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (sub_left_inj.mp h2))
  · rintro ⟨x,e⟩ he
    obtain ⟨hi,hdir,ho⟩ := mem_exits.mp he
    let a' : ↥T := ⟨x,cast_project hi⟩
    have ha' : a' ∈ A := mem_project.mp hi
    have hxy : (lattice d).Adj x (x+e) := by
      rwa [lattice_adj,add_sub_cancel_left]
    let b' : ↥T := ⟨x+e,cover a' ha' (x+e) hxy⟩
    refine ⟨(a',b'), Finset.mem_filter.mpr ⟨(mem_arcs _ _).mpr hxy,ha',?_⟩,?_⟩
    · exact fun hb => ho (mem_project.mpr hb)
    · simp [a',b']
  · intro e _
    rw [inside_eq, ha]

end PercolationIR.SharpEmbed
