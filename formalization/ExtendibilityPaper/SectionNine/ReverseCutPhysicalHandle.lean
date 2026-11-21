import ExtendibilityPaper.SectionNine.ReverseCutMaterialFace
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognition

/-! The handle presentation of a cut doubled source from a coordinate of
its physical middle.

The doubled source `P.Source` is cut by `SourceCut` into its two annular
pieces and its tube, and each marked face has the collar chart of
`FaceCollar`. The tube is mapped injectively onto the physical middle

  `physicalMiddle Θ M = Θ '' (closedBall 0 1 \ (M false ∪ M true))`,

a subset of the ambient space. The only further input is a map `h` of the
ambient space into the cylinder space `ℝ × Ambient m` with the properties
of `MiddleCoordinate`. They concern `h` on the physical middle and its
expression in the two collar charts near the closed faces. No statement
about a point of the source is among them.

From this the standard handle presentation of the immersion `P.region` is
constructed. The pieces are the annular pieces and the tube of the cut, the
outer disk is the round outer ball, the inner disks are the enlarged holes
and the collars are the given collar charts. The cylinder coordinate of the
tube is `h` after the physical map. Its limit at an attaching face and the
collar relation there follow from `physical_image_material_seam`: a shell
point approached by the tube lies over the closed face, so the physical
map carries a neighborhood of it in the tube into the region where `h` has
its collar expression.

The capped body of the presentation is the two round caps together with
the physical handle over `h '' physicalMiddle Θ M`. A coordinate `g` given
on the round model `closedBall 0 1 \ (M false ∪ M true)` of the middle is
carried to the physical middle by `Θ`, and the capped body is then the
round caps together with the physical handle over the image of the round
model under `g`.

Neither a coordinate `h` nor a disk realization of the capped body is
constructed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry ReverseActualArmSource
open ExtendibilityPaper.SectionNine.BridgeSpine ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

variable {m : ℕ}

/-- The physical middle region: the part of the round core off both
material sets, in the ambient space. -/
def physicalMiddle (Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (M : Bool → Set (Ambient (m+1))) :
    Set (Ambient (m+1)) :=
  Θ '' (closedBall 0 1 \ (M false ∪ M true))

/-- A coordinate of the physical middle. It is smooth and regular at the
points of the middle, injective on the middle, and maps it into the open
cylinder over the closed unit disk. Near every point of a closed face it is,
at the points of the middle, the collar chart of that face with its first
coordinate moved to the end of the cylinder. -/
structure MiddleCoordinate (Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    (M : Bool → Set (Ambient (m+1)))
    (col : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (h : Ambient (m+1) → ℝ × Ambient m) : Prop where
  smooth : ∀ z ∈ physicalMiddle Θ M, ContDiffAt ℝ ∞ h z
  regular : ∀ z ∈ physicalMiddle Θ M, Injective (fderiv ℝ h z)
  injective : InjOn h (physicalMiddle Θ M)
  cylinder : MapsTo h (physicalMiddle Θ M) (Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  collar : ∀ i, ∀ x ∈ closedBall (0:Ambient m) 1, ∀ᶠ z in 𝓝 (col i (0,x)),
    z ∈ physicalMiddle Θ M →
      h z = (portSign i * (1 + ((col i).symm z).1), ((col i).symm z).2)

/-- A coordinate of the round model of the middle, the part of the closed
unit ball off both material sets. The collar expression is read through
the round coordinates `Θ` of the core. -/
structure ModelCoordinate (Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    (M : Bool → Set (Ambient (m+1)))
    (col : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (g : Ambient (m+1) → ℝ × Ambient m) : Prop where
  smooth : ∀ b ∈ closedBall (0:Ambient (m+1)) 1 \ (M false ∪ M true), ContDiffAt ℝ ∞ g b
  regular : ∀ b ∈ closedBall (0:Ambient (m+1)) 1 \ (M false ∪ M true), Injective (fderiv ℝ g b)
  injective : InjOn g (closedBall (0:Ambient (m+1)) 1 \ (M false ∪ M true))
  cylinder : MapsTo g (closedBall (0:Ambient (m+1)) 1 \ (M false ∪ M true))
    (Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  collar : ∀ i, ∀ x ∈ closedBall (0:Ambient m) 1, ∀ᶠ b in 𝓝 (Θ.symm (col i (0,x))),
    b ∈ closedBall (0:Ambient (m+1)) 1 \ (M false ∪ M true) →
      g b = (portSign i * (1 + ((col i).symm (Θ b)).1), ((col i).symm (Θ b)).2)

section Model
variable {Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {M : Bool → Set (Ambient (m+1))}
  {col : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {g : Ambient (m+1) → ℝ × Ambient m}

/-- The image of the physical middle under a model coordinate read through
`Θ` is the image of the round model. -/
theorem image_model_coordinate (Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    (M : Bool → Set (Ambient (m+1))) (g : Ambient (m+1) → ℝ × Ambient m) :
    (fun z => g (Θ.symm z)) '' physicalMiddle Θ M =
      g '' (closedBall 0 1 \ (M false ∪ M true)) := by
  unfold physicalMiddle
  rw [image_image]
  exact image_congr fun b _ => congrArg g (Θ.symm_apply_apply b)

/-- A coordinate of the round model gives a coordinate of the physical
middle. -/
theorem ModelCoordinate.middleCoordinate (H : ModelCoordinate Θ M col g) :
    MiddleCoordinate Θ M col (fun z => g (Θ.symm z)) := by
  have sΘ : ContDiff ℝ ∞ Θ.symm := Θ.symm.contDiff
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    have at_b : ContDiffAt ℝ ∞ g (Θ.symm (Θ b)) := by
      rw [Θ.symm_apply_apply]
      exact H.smooth b hb
    exact at_b.comp (Θ b) sΘ.contDiffAt
  · rintro _ ⟨b,hb,rfl⟩
    have back : Θ.symm (Θ b) = b := Θ.symm_apply_apply b
    have dg : DifferentiableAt ℝ g (Θ.symm (Θ b)) := by
      rw [back]
      exact (H.smooth b hb).differentiableAt (by simp)
    have eq : fderiv ℝ (fun z => g (Θ.symm z)) (Θ b) =
        (fderiv ℝ g (Θ.symm (Θ b))).comp (fderiv ℝ Θ.symm (Θ b)) :=
      fderiv_comp (Θ b) dg (sΘ.differentiable (by simp) (Θ b))
    rw [eq,back]
    exact (H.regular b hb).comp
      (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective Θ.symm (Θ b)).1
  · rintro _ ⟨b,hb,rfl⟩ _ ⟨b',hb',rfl⟩ eq
    change g (Θ.symm (Θ b)) = g (Θ.symm (Θ b')) at eq
    rw [Θ.symm_apply_apply,Θ.symm_apply_apply] at eq
    exact congrArg Θ (H.injective hb hb' eq)
  · rintro _ ⟨b,hb,rfl⟩
    change g (Θ.symm (Θ b)) ∈ _
    rw [Θ.symm_apply_apply]
    exact H.cylinder hb
  · intro i x hx
    have ev := Θ.symm.continuous.continuousAt.eventually (H.collar i x hx)
    filter_upwards [ev] with z hz inMiddle
    obtain ⟨b,hb,rfl⟩ := inMiddle
    have h := hz (by rw [Θ.symm_apply_apply]; exact hb)
    rw [Θ.apply_symm_apply] at h
    exact h

end Model

variable {P : SheetPair (m+1)} {G I : Bool → SmoothDiskEmbedding (m+1)}
  {Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {M : Bool → Set (Ambient (m+1))}
  {col : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {h : Ambient (m+1) → ℝ × Ambient m}

/-- The physical map carries the tube into the physical middle. -/
theorem physical_mem_middle (S : SourceCut P G I Θ M) {p : P.Source} (hp : p ∈ tube P I) :
    P.physical p ∈ physicalMiddle Θ M := by
  have mem := mem_image_of_mem P.physical hp
  rwa [S.physical_image_tube] at mem

/-- At a shell point approached by the tube the coordinate has its collar
expression on a neighborhood in the tube, the physical positions there lie
in the target of the collar chart, and their collar coordinates tend to the
point of the closed face under the given point. -/
theorem collar_germ_at_seam (S : SourceCut P G I Θ M)
    (C : ∀ k, FaceCollar (I k) Θ (M k) (col k)) (H : MiddleCoordinate Θ M col h) (i : Bool)
    {p : P.Source} (hp : p ∈ annulus P I i ∩ closure (tube P I)) :
    ∃ x ∈ closedBall (0:Ambient m) 1, P.physical p = col i (0,x) ∧
      Tendsto (fun y => (col i).symm (P.physical y)) (𝓝[tube P I] p) (𝓝 ((0:ℝ),x)) ∧
      ∀ᶠ y in 𝓝[tube P I] p, P.physical y ∈ (col i).target ∧
        h (P.physical y) = (portSign i * (1 + ((col i).symm (P.physical y)).1),
          ((col i).symm (P.physical y)).2) := by
  have seam := mem_image_of_mem P.physical hp
  rw [physical_image_material_seam S (C i)] at seam
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩ := seam
  obtain rfl : t = 0 := ht
  have src : ((0:ℝ),x) ∈ (col i).source := (C i).cover ⟨rfl,hx⟩
  have tgt : col i (0,x) ∈ (col i).target := (col i).map_source src
  have tend : Tendsto P.physical (𝓝[tube P I] p) (𝓝 (col i (0,x))) := by
    rw [eq]
    exact P.continuous_physical.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have back : Tendsto (fun y => (col i).symm (P.physical y)) (𝓝[tube P I] p) (𝓝 ((0:ℝ),x)) := by
    have at_face := ((col i).continuousAt_symm tgt).tendsto
    rw [(col i).left_inv src] at at_face
    exact at_face.comp tend
  refine ⟨x,hx,eq.symm,back,?_⟩
  filter_upwards [tend.eventually (H.collar i x hx),
    tend.eventually ((col i).open_target.mem_nhds tgt),self_mem_nhdsWithin] with y hy ty inTube
  exact ⟨ty,hy (physical_mem_middle S inTube)⟩

/-- The collar attachment of the cut doubled source with the cylinder
coordinate `h` after the physical map. The pieces are the annular pieces
and the tube of the cut, the outer disk is the round outer ball and the
inner disks are the enlarged holes. -/
def physicalCollarAttachment (S : SourceCut P G I Θ M) (C : ∀ k, FaceCollar (I k) Θ (M k) (col k))
    (H : MiddleCoordinate Θ M col h) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    CollarAttachment (fun _ => SmoothDiskEmbedding.round P.center P.radius P.radius_pos) I col
      P.region :=
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  { ann := annulus P I
    compact_ann := isCompact_annulus P I
    ann_disjoint := S.annulus_disjoint
    ann_injective := fun i => injOn_annulus P I i
    ann_shell := fun i p hp => by
      have mem := (S.physical_image_annulus i).subset (mem_image_of_mem P.physical hp)
      change P.physical p ∈ (SmoothDiskEmbedding.round P.center P.radius P.radius_pos).image \
        interior (I i).image
      rw [SmoothDiskEmbedding.round_image]
      exact mem
    tube := tube P I
    open_tube := isOpen_tube P I
    cover := annulus_or_tube P I
    coord := fun p => h (P.physical p)
    smooth_coord := fun p hp =>
      ((H.smooth _ (physical_mem_middle S hp)).contMDiffAt.comp p
        (P.region.map.contMDiff p)).contMDiffWithinAt
    regular_coord := fun p hp =>
      regular_after_map (e := h) (g := P.physical)
        ((H.smooth _ (physical_mem_middle S hp)).differentiableAt (by simp))
        (H.regular _ (physical_mem_middle S hp))
        ((P.region.map.contMDiff p).mdifferentiableAt (by simp))
        (P.region.differential_injective p)
    coord_injective := fun p hp q hq eq =>
      S.injOn_tube hp hq (H.injective (physical_mem_middle S hp) (physical_mem_middle S hq) eq)
    cylinder := fun p hp => H.cylinder (physical_mem_middle S hp)
    ends := fun i p hp => by
      obtain ⟨x,_,_,back,germ⟩ := collar_germ_at_seam S C H i hp
      have level : Tendsto (fun y => portSign i * (1 + ((col i).symm (P.physical y)).1))
          (𝓝[tube P I] p) (𝓝 (portSign i * (1 + 0))) :=
        (tendsto_const_nhds.add (continuous_fst.continuousAt.tendsto.comp back)).const_mul _
      rw [add_zero,mul_one] at level
      refine level.congr' ?_
      filter_upwards [germ] with y hy
      exact (congrArg Prod.fst hy.2).symm
    attach := fun i p hp => by
      obtain ⟨x,_,_,_,germ⟩ := collar_germ_at_seam S C H i hp
      filter_upwards [germ] with y hy
      have sq : portSign i * portSign i = 1 := by cases i <;> norm_num [portSign]
      change P.physical y = col i (portSign i * (h (P.physical y)).1 - 1,(h (P.physical y)).2)
      rw [hy.2]
      have first : portSign i * (portSign i * (1 + ((col i).symm (P.physical y)).1)) - 1 =
          ((col i).symm (P.physical y)).1 := by
        rw [←mul_assoc,sq,one_mul]
        ring
      change P.physical y = col i (portSign i * (portSign i *
        (1 + ((col i).symm (P.physical y)).1)) - 1,((col i).symm (P.physical y)).2)
      rw [first]
      exact ((col i).right_inv hy.1).symm }

/-- The standard handle presentation of the cut doubled source with the
cylinder coordinate `h` after the physical map. Beyond the cut and the
collar charts of its faces, the hypotheses concern only `h` on the physical
middle. -/
def physicalHandlePresentation (S : SourceCut P G I Θ M) (C : ∀ k, FaceCollar (I k) Θ (M k) (col k))
    (H : MiddleCoordinate Θ M col h) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    StandardHandlePresentation P.region :=
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  { outer := fun _ => SmoothDiskEmbedding.round P.center P.radius P.radius_pos
    inner := I
    nested := fun i => by
      rw [SmoothDiskEmbedding.round_image]
      exact S.nested i
    collar := col
    cover := fun i => (C i).cover
    smooth := fun i => (C i).smooth
    smooth_symm := fun i => (C i).smooth_symm
    face := fun i x hx => (C i).face x hx
    side := fun i x hx => (C i).side x hx
    attachment := physicalCollarAttachment S C H
    full := fun i => by
      rw [SmoothDiskEmbedding.round_image]
      exact (S.physical_image_annulus i).symm.subset }

section Presentation
variable (S : SourceCut P G I Θ M) (C : ∀ k, FaceCollar (I k) Θ (M k) (col k))
  (H : MiddleCoordinate Θ M col h)

/-- The cylinder coordinate of the presentation maps the tube onto the
image of the physical middle under `h`. -/
theorem physicalHandlePresentation_coord_image :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    (physicalHandlePresentation S C H).attachment.coord '' (physicalHandlePresentation S C H).attachment.tube =
      h '' physicalMiddle Θ M := by
  change (fun p => h (P.physical p)) '' tube P I = h '' physicalMiddle Θ M
  rw [←image_image h P.physical,S.physical_image_tube]
  rfl

/-- The capped body of the presentation: the two round caps and the
physical handle over the image of the physical middle under `h`. -/
theorem physicalHandlePresentation_cappedBody :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    (physicalHandlePresentation S C H).cappedBody =
      roundCaps m ∪ physicalHandle '' (h '' physicalMiddle Θ M) := by
  change roundCaps m ∪ physicalHandle '' ((fun p => h (P.physical p)) '' tube P I) = _
  rw [←image_image h P.physical,S.physical_image_tube]
  rfl

/-- The data of the presentation are those of the cut. -/
theorem physicalHandlePresentation_data :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    (physicalHandlePresentation S C H).inner = I ∧ (physicalHandlePresentation S C H).collar = col ∧
      (physicalHandlePresentation S C H).attachment.ann = annulus P I ∧
      (physicalHandlePresentation S C H).attachment.tube = tube P I ∧
      (physicalHandlePresentation S C H).attachment.coord = fun p => h (P.physical p) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

include S C H in
/-- A disk realization of the explicit set made of the two round caps and
the physical handle over `h '' physicalMiddle Θ M` gives the unmarked
presentation of the doubled source as a disk with two holes. -/
theorem puncturedPresentation_of_middle_disk [NeZero m]
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m),
      Z '' closedBall 0 1 = roundCaps m ∪ physicalHandle '' (h '' physicalMiddle Θ M)) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    Nonempty (PuncturedPresentation (m+1) P.Source P.atlas.Boundary) := by
  let _ := P.atlas.chartedSpace
  let _ := P.atlas.boundaryChartedSpace
  obtain ⟨Z,eq⟩ := disk
  exact (physicalHandlePresentation S C H).puncturedPresentation_of_disk
    ⟨Z,eq.trans (physicalHandlePresentation_cappedBody S C H).symm⟩

end Presentation

section ModelPresentation
variable {g : Ambient (m+1) → ℝ × Ambient m} (S : SourceCut P G I Θ M)
  (C : ∀ k, FaceCollar (I k) Θ (M k) (col k)) (H : ModelCoordinate Θ M col g)

/-- The cylinder coordinate of the presentation of a coordinate `g` of the
round model maps the tube onto the image of the round model under `g`. -/
theorem model_physicalHandlePresentation_coord_image :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    (physicalHandlePresentation S C H.middleCoordinate).attachment.coord ''
        (physicalHandlePresentation S C H.middleCoordinate).attachment.tube =
      g '' (closedBall 0 1 \ (M false ∪ M true)) := by
  rw [physicalHandlePresentation_coord_image S C H.middleCoordinate,image_model_coordinate Θ M g]

/-- The capped body of the presentation of a coordinate `g` of the round
model: the two round caps and the physical handle over the image of the
round model under `g`. The set does not depend on the doubled source. -/
theorem model_physicalHandlePresentation_cappedBody :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    (physicalHandlePresentation S C H.middleCoordinate).cappedBody =
      roundCaps m ∪ physicalHandle '' (g '' (closedBall 0 1 \ (M false ∪ M true))) := by
  rw [physicalHandlePresentation_cappedBody S C H.middleCoordinate,image_model_coordinate Θ M g]

include S C H in
/-- The criterion on the round model. A coordinate `g` of the round model
of the middle and a disk realization of the two round caps with the
physical handle over the image of the round model give the unmarked
presentation of the doubled source as a disk with two holes. -/
theorem puncturedPresentation_of_model_disk [NeZero m]
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1 =
      roundCaps m ∪ physicalHandle '' (g '' (closedBall 0 1 \ (M false ∪ M true)))) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    Nonempty (PuncturedPresentation (m+1) P.Source P.atlas.Boundary) := by
  obtain ⟨Z,eq⟩ := disk
  exact puncturedPresentation_of_middle_disk S C H.middleCoordinate
    ⟨Z,eq.trans (image_model_coordinate Θ M g ▸ rfl)⟩

end ModelPresentation

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.image_model_coordinate,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.ModelCoordinate.middleCoordinate,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.collar_germ_at_seam,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalCollarAttachment,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalHandlePresentation,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalHandlePresentation_coord_image,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalHandlePresentation_cappedBody,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalHandlePresentation_data,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.puncturedPresentation_of_middle_disk,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.model_physicalHandlePresentation_coord_image,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.model_physicalHandlePresentation_cappedBody,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.puncturedPresentation_of_model_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.puncturedPresentation_of_model_disk
