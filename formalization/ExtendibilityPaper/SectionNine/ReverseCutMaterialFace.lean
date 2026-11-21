import ExtendibilityPaper.SectionNine.ReverseArmSourceCutSource
import ExtendibilityPaper.SectionNine.BridgeFrameSmoothSource

/-! The contact faces of the cut on the original doubled source. A point
of the tube has only one material occurrence. This also holds on its
closure, including the contact rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry ReverseActualArmSource

variable {d : ℕ} [NeZero d] {P : SheetPair d} {G I : Bool → SmoothDiskEmbedding d}
  {Θ : Ambient d ≃ₘ[ℝ] Ambient d} {M : Bool → Set (Ambient d)}
  (S : SourceCut P G I Θ M)

private theorem same_occurrence {p q : P.Source} (core : P.physical p ∈ P.core)
    (eq : P.physical p = P.physical q) : p = q := by
  obtain ⟨j,x,rfl⟩ := P.exists_embed p
  obtain ⟨k,y,rfl⟩ := P.exists_embed q
  exact (P.embed_eq_iff x y).mpr ⟨eq,Or.inr core⟩

include S in
/-- The physical map carries the closed tube onto the closure of its
physical image and is injective there. -/
theorem physical_closed_tube :
    P.physical '' closure (tube P I) = closure (P.physical '' tube P I) ∧
    InjOn P.physical (closure (tube P I)) := by
  have core : closure (tube P I) ⊆ P.physical ⁻¹' P.core :=
    (P.closed_core.preimage P.continuous_physical).closure_subset_iff.mpr S.tube_subset_core
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact mem_closure_image P.continuous_physical.continuousAt hp
    · exact (isClosed_closure.isCompact.image P.continuous_physical).isClosed.closure_subset_iff.mpr
        (image_mono subset_closure)
  · exact fun p hp _ _ eq => same_occurrence (core hp) eq

variable {k : Bool} {col : OpenPartialHomeomorph (ℝ × Ambient (d-1)) (Ambient d)}
  (C : FaceCollar (I k) Θ (M k) col)

set_option maxHeartbeats 650000 in
include S C in
private theorem face_in_closed_image (x : Ambient (d-1)) (hx : x ∈ closedBall 0 1) :
    col (0,x) ∈ closure (P.physical '' tube P I) := by
  have faceInterior (v : Ambient (d-1)) (hv : v ∈ ball 0 1) :
      col (0,v) ∈ closure (P.physical '' tube P I) := by
    have hcl := ball_subset_closedBall hv
    obtain ⟨z,hz,eq⟩ := C.material v hcl
    have zopen : z ∈ ball 0 1 := by
      have hb := mem_closedBall_zero_iff.mp (S.material k hz)
      apply mem_ball_zero_iff.mpr
      refine lt_of_le_of_ne hb ?_
      intro norm
      have onSphere : col (0,v) ∈ Θ '' sphere 0 1 := ⟨z,mem_sphere_zero_iff_norm.mpr norm,eq⟩
      exact (mem_ball_zero_iff.mp hv).ne ((C.rim v hcl).mp onSphere)
    have inCore : col (0,v) ∈ interior P.core := by
      rw [←S.core]
      change col (0,v) ∈ interior (Θ.toHomeomorph '' closedBall 0 1)
      rw [←Θ.toHomeomorph.image_interior,interior_closedBall _ one_ne_zero]
      exact ⟨z,zopen,eq⟩
    have other : col (0,v) ∈ interior (I (!k)).image := by
      have apart : Disjoint (M k) (M (!k)) := by cases k <;> first | exact S.apart | exact S.apart.symm
      exact (S.hole (!k)).removed ⟨z,⟨S.material k hz,fun h => disjoint_left.mp apart hz h⟩,eq⟩
    have onBoundary : col (0,v) ∈ closure (interior (I k).image) := by
      rw [(I k).closure_interior_image]
      exact (I k).isCompact_image.isClosed.frontier_subset (C.face v hcl)
    have h := (isOpen_interior.inter isOpen_interior).inter_closure ⟨⟨inCore,other⟩,onBoundary⟩
    apply closure_mono _ h
    rw [S.physical_image_tube_eq_interiors]
    rintro y ⟨⟨hc,ho⟩,hk⟩
    cases k
    · exact ⟨⟨hk,ho⟩,interior_subset hc⟩
    · exact ⟨⟨ho,hk⟩,interior_subset hc⟩
  have hsource : ((0:ℝ),x) ∈ col.source := C.cover ⟨rfl,hx⟩
  have atx : ContinuousAt (fun v => col (0,v)) x :=
    (col.continuousAt hsource).comp (continuous_const.prodMk continuous_id).continuousAt
  have limit : x ∈ closure (ball (0 : Ambient (d-1)) 1) := by rwa [closure_ball _ one_ne_zero]
  have sub : (fun v => col (0,v)) '' ball 0 1 ⊆ closure (P.physical '' tube P I) :=
    image_subset_iff.mpr faceInterior
  exact isClosed_closure.closure_subset_iff.mpr sub (mem_closure_image atx limit)

include S C in
/-- The points of the shell approached by the open tube map onto exactly
the entire attaching disk, including its rim. -/
theorem physical_image_material_seam :
    P.physical '' (annulus P I k ∩ closure (tube P I)) =
      col '' (({0} : Set ℝ) ×ˢ closedBall (0 : Ambient (d-1)) 1) := by
  apply Subset.antisymm
  · rintro _ ⟨p,⟨ann,ht⟩,rfl⟩
    have inCore := (P.closed_core.preimage P.continuous_physical).closure_subset_iff.mpr
      S.tube_subset_core ht
    change P.physical p ∈ P.core at inCore
    rw [←S.core] at inCore
    obtain ⟨b,hb,eq⟩ := inCore
    have kept := (S.physical_image_annulus k).subset (mem_image_of_mem _ ann)
    have material : b ∈ M k := by
      by_contra out
      exact kept.2 ((S.hole k).removed ⟨b,⟨hb,out⟩,eq⟩)
    apply C.full
    refine ⟨⟨b,material,eq⟩,?_⟩
    have lim := mem_closure_image P.continuous_physical.continuousAt ht
    rw [S.physical_image_tube] at lim
    apply closure_mono (image_mono ?_) lim
    intro x hx
    exact ⟨hx.1,fun hm => hx.2 (by cases k <;> simp_all)⟩
  · rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    obtain rfl : t=0 := ht
    have lim := face_in_closed_image S C x hx
    rw [← (physical_closed_tube S).1] at lim
    obtain ⟨p,hp,eq⟩ := lim
    obtain ⟨b,hb,h⟩ := C.material x hx
    exact ⟨p,⟨S.mem_annulus_of_material hb (eq.trans h.symm),hp⟩,eq⟩

include S C in
/-- A smooth embedding of the closed disk parametrizes the full material
contact face. Its physical parametrization is the given zero slice, also
on the boundary of the disk. -/
theorem exists_smooth_material_face [NeZero (d-1)] :
    letI := P.atlas.chartedSpace
    ∃ j : RoundBall.Source (d-1) → P.Source, ContMDiff (𝓡∂ (d-1)) (𝓡∂ d) ∞ j ∧
      Injective j ∧ (∀ x, Injective (mfderiv (𝓡∂ (d-1)) (𝓡∂ d) j x)) ∧
      range j = annulus P I k ∩ closure (tube P I) ∧ ∀ x, P.physical (j x) = col (0,x.val) := by
  let _ := P.atlas.chartedSpace
  let _ := P.atlas.boundaryChartedSpace
  let _ : IsManifold (𝓡∂ d) ∞ P.Source := P.isManifold
  let f (x : RoundBall.Source (d-1)) := col ((0:ℝ),x.val)
  have source (x : RoundBall.Source (d-1)) : ((0:ℝ),x.val) ∈ col.source := C.cover ⟨rfl,x.property⟩
  have physicalSmooth : ContMDiff (𝓡∂ (d-1)) (𝓡 d) ∞ f := by
    intro x
    exact (C.smooth.contDiffAt (col.open_source.mem_nhds (source x))).contMDiffAt.comp x
      (contMDiffAt_const.prodMk_space ((RoundBall.contMDiff_coe (d-1)).contMDiffAt))
  have core (x : RoundBall.Source (d-1)) : f x ∈ P.core := by
    rw [←S.core]
    exact image_mono (S.material k) (C.material x x.property)
  let sheet (x : RoundBall.Source (d-1)) : P.sheet k := ⟨f x,P.core_sheet k (core x)⟩
  let j := P.embed k ∘ sheet
  have cj : Continuous j := (P.continuous_embed k).comp (physicalSmooth.continuous.subtype_mk _)
  have sj : ContMDiff (𝓡∂ (d-1)) (𝓡∂ d) ∞ j :=
    BridgeFrame.smooth_parameter_lift (𝓡∂ (d-1)) P.region cj physicalSmooth
  refine ⟨j,sj,?_,?_,?_,fun _ => rfl⟩
  · intro x y eq
    have same := col.injOn (source x) (source y) (congrArg P.physical eq)
    exact Subtype.ext (congrArg Prod.snd same)
  · intro x
    let back (p : P.Source) : Ambient (d-1) := (col.symm (P.physical p)).2
    have md : ContMDiffAt (𝓡∂ d) (𝓡 (d-1)) ∞ back (j x) := by
      have near : ContDiffAt ℝ ∞ col.symm (P.physical (j x)) :=
        C.smooth_symm.contDiffAt (col.open_target.mem_nhds (col.map_source (source x)))
      have phys : ContMDiffAt (𝓡∂ d) (𝓡 d) ∞ P.physical (j x) := P.region.map.contMDiff (j x)
      exact contDiff_snd.contDiffAt.contMDiffAt.comp (j x) (near.contMDiffAt.comp (j x) phys)
    have inverse : back ∘ j = fun v : RoundBall.Source (d-1) => v.val := by
      funext v
      exact congrArg Prod.snd (col.left_inv (source v))
    have inj := RoundBall.mfderiv_coe_injective (d-1) x
    rw [←inverse,mfderiv_comp x (md.mdifferentiableAt (by simp))
      (sj.mdifferentiable (by simp) x)] at inj
    exact fun v w eq => inj (congrArg (mfderiv (𝓡∂ d) (𝓡 (d-1)) back (j x)) eq)
  · ext p
    constructor
    · rintro ⟨x,rfl⟩
      have hx : f x ∈ col '' (({0} : Set ℝ) ×ˢ closedBall (0:Ambient (d-1)) 1) :=
        ⟨(0,x.val),⟨rfl,x.property⟩,rfl⟩
      rw [←physical_image_material_seam S C] at hx
      obtain ⟨p,hp,eq⟩ := hx
      have same : j x = p := same_occurrence (core x) eq.symm
      exact same.symm ▸ hp
    · intro hp
      have hx := mem_image_of_mem P.physical hp
      rw [physical_image_material_seam S C] at hx
      obtain ⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩ := hx
      obtain rfl : t=0 := ht
      exact ⟨⟨x,hx⟩,same_occurrence (core ⟨x,hx⟩) eq⟩

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physical_closed_tube,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physical_image_material_seam,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_smooth_material_face] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_smooth_material_face
