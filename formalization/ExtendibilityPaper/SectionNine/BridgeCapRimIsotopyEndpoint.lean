import ExtendibilityPaper.SectionNine.BridgeCapMaterialEndpoint
import ExtendibilityPaper.SectionNine.BridgeCapRimIsotopyRounding

/-! Endpoints of a material bridge without the radial test.

`MaterialEndpoint.round_chart` uses the rounding only through two facts:
the capped body is the image of the closed unit ball under a diffeomorphism
of the ambient spaces, and both labeled holes lie in its interior. These two facts are
isolated as `DiskMaterialEndpoint`. The radial test is one way to obtain
the first, and the test in corrected coordinates is another, which allows
the boundary to fold with respect to the fixed transverse rays.

The first fact has a description with no coordinate direction at all: the
capped body is the image of a smooth embedding of the closed unit disk.
Any two capped bodies of this kind for the same standard attachment are
carried to one another by a diffeomorphism of the ambient product which
maps each labeled hole onto itself. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (m+1) M N} {R : ℝ} {p : Point b R}
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}

omit [NeZero m] in
/-- A smoothly embedded closed disk is the image of the closed unit ball
under a diffeomorphism of the ambient spaces. The embedding is a map of the
disk as a manifold with boundary, and no direction is distinguished. -/
theorem ambient_disk_of_embedded_disk {Ω : Set (ℝ × Ambient m)}
    (coordinates : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1)) (B : SmoothDiskEmbedding (m+1))
    (image : B.image=coordinates '' Ω) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=Ω := by
  obtain ⟨_,_,_,J,_,_,_,_,eq,_⟩ := ((FilledDiskExterior.roundifiable B).change_center
    0).exists_prescribed_radius zero_lt_one
  refine ⟨(coordinates.trans (J 1)).symm,?_⟩
  rw [←eq,image]
  ext y
  constructor
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    have back : (coordinates.trans (J 1)).symm ((J 1) (coordinates x))=x :=
      (coordinates.trans (J 1)).symm_apply_apply x
    rw [back]
    exact hx
  · intro hy
    exact ⟨(coordinates.trans (J 1)) y,⟨coordinates y,⟨y,hy,rfl⟩,rfl⟩,
      (coordinates.trans (J 1)).symm_apply_apply y⟩

omit [NeZero m] in
/-- Conversely the image of the closed unit ball under a diffeomorphism of
the ambient spaces is a smoothly embedded closed disk in every global
chart. -/
theorem embedded_disk_of_ambient_disk {Ω : Set (ℝ × Ambient m)}
    (Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m)) (body : Z '' closedBall 0 1=Ω)
    (coordinates : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1)) :
    ∃ B : SmoothDiskEmbedding (m+1), B.image=coordinates '' Ω := by
  refine ⟨(SmoothDiskEmbedding.round (0:Ambient (m+1)) 1 zero_lt_one).postcompose
    (Z.trans coordinates),?_⟩
  rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image,←body]
  exact image_comp (⇑coordinates) (⇑Z) (closedBall 0 1)

omit [NeZero m] in
/-- The two labeled holes seen in a disk chart of a capped body. -/
private theorem hole_disks (S : StandardAttachment F G c) {Ω : Set (ℝ × Ambient m)}
    (Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m)) (body : Z '' closedBall 0 1=Ω)
    (inside : ∀ i, S.hole i ⊆ interior Ω) :
    Z.symm '' Ω=closedBall 0 1 ∧ ∃ H : Bool → SmoothDiskEmbedding (m+1),
      (∀ i, (H i).image=Z.symm '' S.hole i) ∧
      (∀ i, (H i).image ⊆
        interior (SmoothDiskEmbedding.round (0:Ambient (m+1)) 1 zero_lt_one).image) ∧
      Disjoint (H false).image (H true).image := by
  have apart := distalCapPatch_disjoint.mono (S.holes_away false) (S.holes_away true)
  have undo : Z.symm '' Ω=closedBall 0 1 := by
    rw [←body,←image_comp,show Z.symm ∘ Z=id from funext Z.symm_apply_apply,image_id]
  let H (i : Bool) := (SmoothDiskEmbedding.round (0:Ambient (m+1)) (1/2)
    (by norm_num)).postcompose ((S.placement i).trans Z.symm)
  have hi (i : Bool) : (H i).image=Z.symm '' S.hole i := by
    rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image]
    exact image_comp (⇑Z.symm) (⇑(S.placement i)) _
  refine ⟨undo,H,hi,fun i => ?_,?_⟩
  · rw [hi,SmoothDiskEmbedding.round_image,←undo]
    exact (image_mono (inside i)).trans_eq (Z.symm.toHomeomorph.image_interior Ω)
  · rw [hi,hi]
    exact (disjoint_image_iff (f:=⇑Z.symm) Z.symm.injective).mpr apart

/-- Smooth equivalence of two capped bodies of the same standard attachment.
Each body is the image of the closed unit ball under a diffeomorphism of the
ambient spaces and contains both labeled holes in its interior. Then a
diffeomorphism of the ambient product carries the first body onto the second
and each labeled hole onto itself. No derivative test is used, and either
boundary may fold with respect to the fixed transverse rays. -/
theorem rounding_equivalence_of_disks (S : StandardAttachment F G c)
    {Ω₁ Ω₂ : Set (ℝ × Ambient m)} (Z₁ Z₂ : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m))
    (body₁ : Z₁ '' closedBall 0 1=Ω₁) (body₂ : Z₂ '' closedBall 0 1=Ω₂)
    (inside₁ : ∀ i, S.hole i ⊆ interior Ω₁) (inside₂ : ∀ i, S.hole i ⊆ interior Ω₂) :
    ∃ Θ : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m), Θ '' Ω₁=Ω₂ ∧ ∀ i, Θ '' S.hole i=S.hole i := by
  obtain ⟨undo₁,H₁,h₁,sub₁,dis₁⟩ := hole_disks S Z₁ body₁ inside₁
  obtain ⟨-,H₂,h₂,sub₂,dis₂⟩ := hole_disks S Z₂ body₂ inside₂
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨A,ball,holes⟩ := capped_pair_placement hd
    (SmoothDiskEmbedding.round (0:Ambient (m+1)) 1 zero_lt_one)
    (SmoothDiskEmbedding.round (0:Ambient (m+1)) 1 zero_lt_one) H₁ H₂ sub₁ sub₂ dis₁ dis₂
  rw [SmoothDiskEmbedding.round_image] at ball
  let Θ := Z₁.symm.trans (A.trans Z₂)
  have split (X : Set (ℝ × Ambient m)) : Θ '' X=Z₂ '' (A '' (Z₁.symm '' X)) := by
    rw [←image_comp,←image_comp]
    rfl
  refine ⟨Θ,?_,fun i => ?_⟩
  · rw [split,undo₁,ball,body₂]
  · rw [split,←h₁,holes,h₂,←image_comp,show Z₂ ∘ Z₂.symm=id from funext Z₂.apply_symm_apply,
      image_id]

/-- The same equivalence when each capped body is given as the image of a
smooth embedding of the closed unit disk in a global chart. -/
theorem rounding_equivalence_of_embedded_disks (S : StandardAttachment F G c)
    {Ω₁ Ω₂ : Set (ℝ × Ambient m)} (coordinates : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1))
    (B₁ B₂ : SmoothDiskEmbedding (m+1)) (image₁ : B₁.image=coordinates '' Ω₁)
    (image₂ : B₂.image=coordinates '' Ω₂)
    (inside₁ : ∀ i, S.hole i ⊆ interior Ω₁) (inside₂ : ∀ i, S.hole i ⊆ interior Ω₂) :
    ∃ Θ : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m), Θ '' Ω₁=Ω₂ ∧ ∀ i, Θ '' S.hole i=S.hole i := by
  obtain ⟨Z₁,body₁⟩ := ambient_disk_of_embedded_disk coordinates B₁ image₁
  obtain ⟨Z₂,body₂⟩ := ambient_disk_of_embedded_disk coordinates B₂ image₂
  exact rounding_equivalence_of_disks S Z₁ Z₂ body₁ body₂ inside₁ inside₂

/-- Endpoint data with the derivative test in corrected coordinates. The
correction is a diffeomorphism which is the identity off the two bands and
near the axis. At a frontier point of a band the test direction is the
image under the correction of the transverse radial vector. -/
structure CorrectedMaterialEndpoint (L : MaterialSheets S p.f) where
  label : Bool → RoundBall.Boundary (m+1) → N
  continuous : ∀ i, Continuous (label i)
  open_range : ∀ i, IsOpen (range (label i))
  on_cap : ∀ i n, b.inclusion (label i n) ∈ L.cap i
  face : ∀ i, range (p.f.boundaryMap ∘ label i)=frontier (F i).image
  embedded : ∀ i, Injective (p.f.boundaryMap ∘ label i)
  inward : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (label i n)-s • p.normal.map (label i n)∈(F i).image
  pieces : ∀ x, (∃ i, x∈L.cap i ∧ p.f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube
  width : ℝ
  positive : 0<width
  narrow : width≤1/4
  outside : ∀ t x, width≤abs (|t|-3) → ((t,x)∈L.capped ↔ (t,x)∈handleBody m)
  center : ∀ t, abs (|t|-3)<2*width → (t,(0:Ambient m))∈interior L.capped
  correction : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m)
  band : ∀ t x, width≤abs (|t|-3) → correction (t,x)=(t,x)
  axis : ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → correction (t,x)=(t,x)
  boundary : ∀ q : ℝ × Ambient m, abs (|q.1|-3)<2*width → q∈frontier L.capped →
    ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈L.capped ↔ φ z≤0)) ∧
      0<fderiv ℝ φ q (fderiv ℝ correction (correction.symm q) (0,(correction.symm q).2))

/-- The corrected endpoint data give the disk data. -/
def CorrectedMaterialEndpoint.toDisk {L : MaterialSheets S p.f}
    (E : CorrectedMaterialEndpoint L) : DiskMaterialEndpoint L where
  toMaterialBoundaryLabels := ⟨E.label,E.continuous,E.open_range,E.on_cap,E.face,E.embedded,E.inward⟩
  puncture := L.puncture_capped (fun i => b.inclusion ∘ E.label i) E.on_cap
    (MaterialBoundaryLabels.face_map (L:=L)
      ⟨E.label,E.continuous,E.open_range,E.on_cap,E.face,E.embedded,E.inward⟩) E.pieces
  inside := MaterialSheets.holes_inside_of_outside (fun t x h => E.outside t x (E.narrow.trans h))
  disk := by
    obtain ⟨D,H,body,-⟩ := disk_of_corrected_boundary_local_rounding L.capped L.compact_capped
      E.positive E.narrow E.correction E.band E.axis E.outside E.center E.boundary
    exact ⟨D.trans H,body⟩

/-- The radial endpoint data are corrected endpoint data with the identity
correction. -/
def MaterialEndpoint.toCorrected {L : MaterialSheets S p.f} (E : MaterialEndpoint L) :
    CorrectedMaterialEndpoint L where
  label := E.label
  continuous := E.continuous
  open_range := E.open_range
  on_cap := E.on_cap
  face := E.face
  embedded := E.embedded
  inward := E.inward
  pieces := E.pieces
  width := E.width
  positive := E.positive
  narrow := E.narrow
  outside := E.outside
  center := E.center
  correction := Diffeomorph.refl _ _ _
  band := fun _ _ _ => rfl
  axis := ⟨1,one_pos,fun _ _ _ => rfl⟩
  boundary := by
    rintro ⟨t,x⟩ near fr
    obtain ⟨φ,smooth,loc,outward⟩ := E.boundary t x near fr
    refine ⟨φ,smooth,loc,?_⟩
    have dφ : DifferentiableAt ℝ φ (t,x) := smooth.differentiableAt (by simp)
    have chain := (dφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
    change 0<fderiv ℝ (φ ∘ fun y => (t,y)) x x at outward
    rw [chain] at outward
    have one : fderiv ℝ (⇑(Diffeomorph.refl 𝓘(ℝ,ℝ × Ambient m) (ℝ × Ambient m) ∞)) (t,x)=
        ContinuousLinearMap.id ℝ (ℝ × Ambient m) := fderiv_id
    change 0<fderiv ℝ φ (t,x) (fderiv ℝ
      (⇑(Diffeomorph.refl 𝓘(ℝ,ℝ × Ambient m) (ℝ × Ambient m) ∞)) (t,x) (0,x))
    rw [one]
    exact outward

omit [NeZero m] [T2Space M] [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N]
  [CompactSpace M] in
/-- The disk of the endpoint data in any global chart, as a smooth embedding
of the closed unit disk. -/
theorem DiskMaterialEndpoint.embedded_disk {L : MaterialSheets S p.f} (E : DiskMaterialEndpoint L)
    (coordinates : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1)) :
    ∃ B : SmoothDiskEmbedding (m+1), B.image=coordinates '' L.capped := by
  obtain ⟨Z,body⟩ := E.disk
  exact embedded_disk_of_ambient_disk Z body coordinates

omit [T2Space M] [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] in
/-- Two roundings of the same standard attachment, on possibly different
material manifolds, have capped bodies related by a diffeomorphism of the
ambient product which maps each labeled hole onto itself. -/
theorem DiskMaterialEndpoint.equivalence {M₂ N₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace (EuclideanHalfSpace (m+1)) M₂] [TopologicalSpace N₂]
    [ChartedSpace (Ambient ((m+1)-1)) N₂] {b₂ : SmoothBoundary (m+1) M₂ N₂} {R₂ : ℝ}
    {p₂ : Point b₂ R₂} {L : MaterialSheets S p.f} {J : MaterialSheets S p₂.f}
    (A : DiskMaterialEndpoint L) (B : DiskMaterialEndpoint J) :
    ∃ Θ : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m), Θ '' L.capped=J.capped ∧
      ∀ i, Θ '' S.hole i=S.hole i := by
  obtain ⟨Z₁,body₁⟩ := A.disk
  obtain ⟨Z₂,body₂⟩ := B.disk
  exact rounding_equivalence_of_disks S Z₁ Z₂ body₁ body₂
    A.inside B.inside

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N']
  [IsManifold (𝓡∂ (m+1)) ∞ M'] [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b' : SmoothBoundary (m+1) M' N'} {q : Point b' R}
  {F' G' : Bool → SmoothDiskEmbedding (m+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S' : StandardAttachment F' G' c'}

/-- The whole-bridge deformation for two material attachments whose
roundings pass the derivative test in corrected coordinates. Either
boundary may fold with respect to the fixed transverse rays. -/
theorem corrected_material_bridge_deformation {L : MaterialSheets S p.f}
    {J : MaterialSheets S' q.f} (A : CorrectedMaterialEndpoint L)
    (B : CorrectedMaterialEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (A.label i)=range (B.label i)) ∧
      StandardConnection A.label δ p (e.point q) :=
  disk_material_bridge_deformation A.toDisk B.toDisk ft gt hδ gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
