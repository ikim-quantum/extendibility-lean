import ExtendibilityPaper.SectionNine.MergingPhysicalTameCollar
import ExtendibilityPaper.SectionNine.BridgeRegularBoundaryOpen
import ExtendibilityPaper.SectionNine.BridgeSpineFaceSide
import ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlasSmoothLift

/-! The labeled outer faces of the native merging quotient. A tube occurrence
over a filling remains distinct from the marked annular occurrence there. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedHalfSpaceAtlas
variable {d : ℕ} [NeZero d] {O I : Bool → SmoothDiskEmbedding d}
    {T K Wn R : Set (Ambient d)} {b r : ℝ}
local notation "S" => ⋃ j,(O j).image \ interior (I j).image

/-- Each label is an open embedding in the intrinsic boundary. Both the
physical parametrization and the side occupied by the material are prescribed. -/
def PhysicalOuterLabels {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
    (A : AtlasData phys) (O : Bool → SmoothDiskEmbedding d) (occurrences : Set X) : Prop :=
  letI := A.boundaryChartedSpace
  ∃ label : Bool → RoundBall.Boundary d → A.Boundary,
    (∀ j, IsOpenEmbedding (label j) ∧ ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (label j)) ∧
    (∀ j x, phys (label j x).val=(O j).boundaryMap x) ∧
    (∀ j x, (label j x).val∈occurrences) ∧
    (∀ j x, ∀ᶠ p in 𝓝 (label j x).val, phys p∈(O j).image) ∧
    Disjoint (range (label false)) (range (label true))

/-- A common atlas for the quantitative collar and the two marked ends. -/
def HasTameMarkedAtlas (Q : Overlap T S K Wn R r) (τ : ℝ) : Prop :=
  ∃ A : AtlasData Q.phys, A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model} ∧
    PhysicalOuterLabels A O (range Q.annulusPoint ∩ Q.phys ⁻¹' Wnᶜ) ∧
    τ/2≤2*r ∧ (∀ j,(O j).IsTameBoundary τ) ∧
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    A.immersedRegion.IsTame τ

theorem HasTameMarkedAtlas.mono {Q : Overlap T S K Wn R r} {τ t : ℝ}
    (H : HasTameMarkedAtlas Q τ) (ht : 0<t) (le : t≤τ) : HasTameMarkedAtlas Q t := by
  obtain ⟨A,edge,labels,fit,outer,tame⟩ := H
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  exact ⟨A,edge,labels,(div_le_div_of_nonneg_right le (by norm_num : (0:ℝ)≤2)).trans fit,
    fun j => (outer j).mono ht le,((TameParameterSpace.Point.ofTame _ rfl tame).restrictScale ht le).isTame⟩

theorem physical_outer_labels (Q : Overlap T S K Wn R r) (A : AtlasData Q.phys)
    (edge : A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model})
    (hb : 0<b) (buf : ∀ j,thickening b (I j).image ⊆ (O j).image)
    (sep : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y)
    (win : Wn ⊆ ⋃ j,interior (O j).image) : PhysicalOuterLabels A O (range Q.annulusPoint ∩ Q.phys ⁻¹' Wnᶜ) := by
  let := A.boundaryChartedSpace
  have dis : Disjoint (O false).image (O true).image := disjoint_left.mpr (by
    intro x hx hy
    have h := sep x hx x hy
    rw [dist_self] at h
    exact lt_asymm hb h)
  have pair (j k : Bool) (ne : j≠k) : Disjoint (O j).image (O k).image := by
    cases j <;> cases k <;> first | exact (ne rfl).elim | exact dis | exact dis.symm
  have unionEq : S=shells O I := by
    ext x
    simp only [mem_iUnion,shells,shell,mem_union]
    constructor
    · rintro ⟨j,hj⟩
      cases j <;> first | exact Or.inl hj | exact Or.inr hj
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  have fr (j) (x : RoundBall.Boundary d) : (O j).boundaryMap x∈frontier (O j).image :=
    (O j).boundaryMap_range_eq_frontier ▸ mem_range_self x
  have inS (j) (x : RoundBall.Boundary d) : (O j).boundaryMap x∈S :=
    mem_iUnion.mpr ⟨j,(O j).boundary_subset_image (mem_range_self x),
      fun hi => (fr j x).2 (inner_subset_interior hb (buf j) (interior_subset hi))⟩
  let ann (j) (x : RoundBall.Boundary d) := Q.annulusPoint ⟨(O j).boundaryMap x,Or.inl (inS j x)⟩
  have outside (j) (x : RoundBall.Boundary d) : (O j).boundaryMap x∉Wn := by
    intro hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp (win hw)
    by_cases eq : j=k
    · exact (fr j x).2 (eq ▸ hk)
    · exact disjoint_left.mp (pair j k eq) ((O j).boundary_subset_image (mem_range_self x)) (interior_subset hk)
  have germ (j) (x : RoundBall.Boundary d) :
      ∀ᶠ y in 𝓝 ((O j).boundaryMap x), y∈(O j).image ↔ y∈(Q.sheet (ann j x)).model := by
    have far : ¬∃ z∈K, dist (Q.phys (ann j x)) z<r := fun near => outside j x (Q.ball_subset_window near (mem_ball_self Q.pos))
    have nt : ann j x∉range Q.tubePoint := by
      rintro ⟨y,hy⟩
      obtain ⟨eq,hit⟩ := Q.tubePoint_eq_annulusPoint_iff.mp hy
      change y.val=(O j).boundaryMap x at eq
      exact outside j x (eq ▸ Q.core_subset_window hit)
    have mod : (Q.sheet (ann j x)).model=S := by
      rw [Overlap.sheet,dite_eq_right far,dite_eq_right nt]
      rfl
    rw [mod,unionEq]
    filter_upwards [shell_eventually_outer hb (buf j) (fr j x),
      shells_eventually_eq (Is:=I) hb sep j ((O j).boundary_subset_image (mem_range_self x))] with y h h'
    exact h.trans h'.symm
  let label (j) (x : RoundBall.Boundary d) : A.Boundary :=
    ⟨ann j x,by rw [edge]; exact mem_frontier_congr (germ j x) (fr j x)⟩
  have marked (j) (x) : Q.phys (label j x).val=(O j).boundaryMap x := rfl
  have cont (j) : Continuous (label j) :=
    (Q.continuous_annulusPoint.comp ((O j).boundaryMap.contMDiff.continuous.subtype_mk _)).subtype_mk _
  have sm (j) : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (label j) :=
    A.boundaryAtlasData.contMDiff_of_physical (cont j) (O j).boundaryMap.contMDiff
  have inj (j) : Injective (label j) := fun _ _ h =>
    (O j).boundaryMap_injective (congrArg (fun p : A.Boundary => Q.phys p.val) h)
  have reg (j) (x) : Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (label j) x) := by
    let f (p : A.Boundary) := Q.phys p.val
    have deriv := mfderiv_comp x (A.contMDiff_boundary_physical.mdifferentiableAt (x:=label j x) (by simp))
      ((sm j).mdifferentiableAt (x:=x) (by simp))
    intro u v eq
    apply (O j).toImmersedRegion.boundaryDerivative_injective x
    change mfderiv (𝓡 (d-1)) (𝓡 d) (f ∘ label j) x u=mfderiv (𝓡 (d-1)) (𝓡 d) (f ∘ label j) x v
    rw [deriv]
    exact congrArg (mfderiv (𝓡 (d-1)) (𝓡 d) f (label j x)) eq
  refine ⟨label,fun j => ⟨⟨((cont j).isClosedEmbedding (inj j)).isEmbedding,
    (BridgeFrame.regular_boundary_map_isOpen (sm j) (reg j)).isOpen_range⟩,sm j⟩,marked,fun j x => ⟨mem_range_self _,outside j x⟩,?_,?_⟩
  · intro j x
    let sh := Q.sheet (ann j x)
    filter_upwards [sh.isOpen_dom.mem_nhds sh.mem_dom,
      Q.continuous_phys.continuousAt.preimage_mem_nhds (germ j x)] with p hp hg
    exact hg.mpr ((sh.image_eq ▸ mem_image_of_mem Q.phys hp).2)
  · apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have eq := congrArg (fun p : A.Boundary => Q.phys p.val) hy
    change (O true).boundaryMap y=(O false).boundaryMap x at eq
    exact disjoint_left.mp dis ((O false).boundary_subset_image (mem_range_self x))
      (eq ▸ (O true).boundary_subset_image (mem_range_self y))

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.physical_outer_labels
