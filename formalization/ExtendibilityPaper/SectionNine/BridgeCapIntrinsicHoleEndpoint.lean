import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleInterior
import ExtendibilityPaper.SectionNine.BridgeCapMaterialEndpoint

/-! The round chart and the whole-bridge deformation of a material bridge
from its labeled outer faces and a disk realization of the capped body
alone. The containment of the two holes in the interior of the capped
body is derived from the labeled boundary sheets. No radial coordinates
and no description of the capped body away from the rims are assumed. -/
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

namespace MaterialBoundaryLabels
variable {L : MaterialSheets S p.f}

omit [IsManifold (𝓡 ((m+1)-1)) ∞ N] [T2Space M] in
/-- Both labeled holes lie in the interior of the capped body. Only the
labeled outer boundary sheets and their inwardness are used. -/
theorem hole_subset_interior_capped (E : MaterialBoundaryLabels L) (i : Bool) :
    S.hole i ⊆ interior L.capped :=
  L.hole_subset_interior_capped_of_inward (E.label i) i (E.open_range i) (E.on_cap i) (E.face i)
    (E.inward i)

omit [IsManifold (𝓡 ((m+1)-1)) ∞ N] [T2Space M] in
/-- The form of the containment used to place the round holes. -/
theorem inside (E : MaterialBoundaryLabels L) (i : Bool) :
    S.placement i '' closedBall 0 (1/2) ⊆ interior L.capped :=
  E.hole_subset_interior_capped i

omit [IsManifold (𝓡 ((m+1)-1)) ∞ N] [T2Space M] in
/-- The capped body is a neighborhood of each labeled face. -/
theorem capped_mem_nhds (E : MaterialBoundaryLabels L) (i : Bool) (n : RoundBall.Boundary (m+1)) :
    L.capped∈𝓝 (S.annulus i (p.f.boundaryMap (E.label i n))) := by
  apply mem_interior_iff_mem_nhds.mp
  apply E.hole_subset_interior_capped i
  apply (S.compact_hole i).isClosed.frontier_subset
  change _∈frontier (S.placement i '' closedBall 0 (1/2))
  rw [←S.outer_label i,←E.face i]
  exact mem_image_of_mem _ (mem_range_self n)

end MaterialBoundaryLabels

/-- The capped disk and its two labeled punctures, with no condition on
the position of the capped body in the coordinates of the handle. -/
structure IntrinsicDiskEndpoint (L : MaterialSheets S p.f) extends MaterialBoundaryLabels L where
  puncture : L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied
  disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=L.capped

/-- Forget the position of the capped body. -/
def DiskMaterialEndpoint.toIntrinsic {L : MaterialSheets S p.f} (E : DiskMaterialEndpoint L) :
    IntrinsicDiskEndpoint L where
  toMaterialBoundaryLabels := E.toMaterialBoundaryLabels
  puncture := E.puncture
  disk := E.disk

/-- On a connected material source the labeled faces and a disk
realization of the capped body are the whole endpoint data. -/
def IntrinsicDiskEndpoint.ofConnected [PreconnectedSpace M] {L : MaterialSheets S p.f}
    (labels : MaterialBoundaryLabels L)
    (disk : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=L.capped) :
    IntrinsicDiskEndpoint L where
  toMaterialBoundaryLabels := labels
  puncture := L.puncture_capped_of_connected (fun i => b.inclusion ∘ labels.label i)
    labels.on_cap (fun _ _ => b.range_eq ▸ mem_range_self _) labels.face_map
  disk := disk

omit [T2Space M] in
/-- The input chart for the whole-bridge deformation from the labeled
faces, the puncture identity and a disk realization of the capped body. -/
theorem IntrinsicDiskEndpoint.round_chart {L : MaterialSheets S p.f} (E : IntrinsicDiskEndpoint L)
    (u v : Ambient (m+1)) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ k : ImmersedRegion (m+1) M N, Injective k.map ∧ range k.map=roundSource u v r ∧
      ∃ a : OuterFaceLabels k p u v r F, a.label=E.label := by
  obtain ⟨Z₀,body⟩ := E.disk
  obtain ⟨Z,cut,outer⟩ := S.identify_rounded_source Z₀ body E.inside u v hu hv sep hr small
  obtain ⟨h,sh,regular,ih,im,onSheet,_⟩ := L.realize
  let a (i : Bool) := b.inclusion ∘ E.label i
  let g := Z ∘ h
  have sg : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ g := Z.contMDiff.comp sh
  let k : ImmersedRegion (m+1) M N := ⟨b,⟨g,sg⟩,fun x => by
    have undo : Z.symm ∘ g=h := funext fun y => Z.symm_apply_apply (h y)
    have eq := mfderiv_comp x (Z.symm.contMDiff.mdifferentiableAt (by simp))
      (sg.mdifferentiableAt (by simp))
    rw [undo] at eq
    intro v w same
    apply regular x
    rw [eq]
    exact congrArg (mfderiv (𝓡 (m+1)) 𝓘(ℝ,ℝ × Ambient m) Z.symm (g x)) same⟩
  have inj : Injective k.map := Z.injective.comp ih
  have model : range k.map=roundSource u v r := by
    change range (Z ∘ h)=_
    rw [range_comp,im,←E.puncture]
    exact cut
  have sphereImage (i : Bool) : range (k.map ∘ a i)=sphere (if i then v else u) r := by
    change range (Z ∘ (h ∘ a i))=_
    rw [range_comp,L.labeled_frontier (a i) i (E.on_cap i) (E.face_map i) (onSheet i)]
    have labeled := outer i
    rw [image_comp,S.outer_label] at labeled
    exact labeled
  refine ⟨k,inj,model,⟨E.label,E.continuous,E.open_range,?_,E.face,E.embedded,E.inward⟩,rfl⟩
  intro i
  ext x
  constructor
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    apply sphere_subset_closedBall
    rw [←sphereImage]
    exact mem_range_self n
  · intro hit
    let : Nonempty M := ⟨x⟩
    have sph : k.map x∈sphere (if i then v else u) r := by
      cases i with
      | false => exact sphere_of_closed_face k model hit
      | true => exact sphere_of_closed_face k (model.trans (by simp only [roundSource,union_comm] : roundSource u v r=roundSource v u r)) hit
    rw [←sphereImage] at sph
    obtain ⟨n,eq⟩ := sph
    exact ⟨_,mem_range_self n,inj eq⟩

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N']
  [IsManifold (𝓡∂ (m+1)) ∞ M'] [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b' : SmoothBoundary (m+1) M' N'} {q : Point b' R}
  {F' G' : Bool → SmoothDiskEmbedding (m+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S' : StandardAttachment F' G' c'}

/-- The whole-bridge deformation for two material attachments given by
their labeled faces, puncture identities and disk realizations of their
capped bodies. The tame radius and the clearance are kept. -/
theorem intrinsic_disk_material_bridge_deformation {L : MaterialSheets S p.f}
    {J : MaterialSheets S' q.f} (A : IntrinsicDiskEndpoint L) (B : IntrinsicDiskEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (A.label i)=range (B.label i)) ∧
      StandardConnection A.label δ p (e.point q) := by
  let u : Ambient (m+1) := EuclideanSpace.single 0 (1:ℝ)
  have unit : ‖u‖=1 := by simp [u]
  have hu : ‖u‖≤1 := unit.le
  have hv : ‖-u‖≤1 := by rwa [norm_neg]
  have sep : 2≤dist u (-u) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ u,norm_smul,unit]
    norm_num
  obtain ⟨j,ij,mj,a,la⟩ := A.round_chart u (-u) hu hv sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨k,ik,mk,b₂,lb⟩ := B.round_chart u (-u) hu hv sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨e,marks,path⟩ := charted_bridge_deformation hd j k p q ij ik u (-u) hu hv sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num) mj mk F F' ft gt a b₂ hδ gap gap'
  rw [la,lb] at marks
  exact ⟨e,marks,la ▸ path⟩

/-- The whole-bridge deformation for two connected material attachments.
Each endpoint is given by its two labeled outer faces and a disk
realization of its capped body. The puncture identities and the
containment of the holes in the capped bodies are derived. -/
theorem connected_material_bridge_deformation [PreconnectedSpace M] [PreconnectedSpace M']
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialBoundaryLabels L) (B : MaterialBoundaryLabels J)
    (diskA : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=L.capped)
    (diskB : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=J.capped)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (A.label i)=range (B.label i)) ∧
      StandardConnection A.label δ p (e.point q) :=
  intrinsic_disk_material_bridge_deformation (IntrinsicDiskEndpoint.ofConnected A diskA)
    (IntrinsicDiskEndpoint.ofConnected B diskB) ft gt hδ gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
