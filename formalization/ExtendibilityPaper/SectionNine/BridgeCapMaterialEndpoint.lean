import ExtendibilityPaper.SectionNine.BridgeCapConnectedPunctures
import ExtendibilityPaper.SectionNine.BridgeCapBoundaryLocalRounding
import ExtendibilityPaper.SectionNine.BridgeCapLocalizedRoundSource
import ExtendibilityPaper.SectionNine.BridgeSpineOverlappingEndpoints

/-! Round coordinates for a prescribed smooth material bridge with two
labeled outer faces. All sheet and rounding data refer to the given source. -/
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

/-- The two labeled outer spheres on the original material manifold. -/
structure MaterialBoundaryLabels (L : MaterialSheets S p.f) where
  label : Bool → RoundBall.Boundary (m+1) → N
  continuous : ∀ i, Continuous (label i)
  open_range : ∀ i, IsOpen (range (label i))
  on_cap : ∀ i n, b.inclusion (label i n) ∈ L.cap i
  face : ∀ i, range (p.f.boundaryMap ∘ label i)=frontier (F i).image
  embedded : ∀ i, Injective (p.f.boundaryMap ∘ label i)
  inward : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (label i n)-s • p.normal.map (label i n)∈(F i).image

omit [NeZero m] [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M]
  [T2Space M] in
theorem MaterialBoundaryLabels.face_map {L : MaterialSheets S p.f} (E : MaterialBoundaryLabels L)
    (i : Bool) : range (p.f.map ∘ (b.inclusion ∘ E.label i))=frontier (F i).image := by
  have eq : p.f.map ∘ (b.inclusion ∘ E.label i)=p.f.boundaryMap ∘ E.label i := by
    funext n
    change p.f.map (b.inclusion _) = p.f.map (p.f.boundary.inclusion _)
    rw [p.boundary_eq]
  rw [eq,E.face]

omit [NeZero m] [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M]
  [T2Space M] in
theorem MaterialSheets.holes_inside_of_outside {L : MaterialSheets S p.f}
    (outside : ∀ t x, 1/4≤abs (|t|-3) → ((t,x)∈L.capped ↔ (t,x)∈handleBody m)) :
    ∀ i, S.hole i ⊆ interior L.capped :=
  fun i => (S.holes_away i).trans (distalCapPatch_inside L.capped outside i)

/-- The capped disk and its two labeled punctures determine the material
source. The puncture identity can be obtained from connectedness, or from
the cover by the two shells and tube. -/
structure DiskMaterialEndpoint (L : MaterialSheets S p.f) extends MaterialBoundaryLabels L where
  puncture : L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied
  inside : ∀ i, S.hole i ⊆ interior L.capped
  disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=L.capped

/-- On a connected material source the labeled faces alone identify which
two holes to remove from the capped disk. -/
def DiskMaterialEndpoint.ofConnected [PreconnectedSpace M] {L : MaterialSheets S p.f}
    (labels : MaterialBoundaryLabels L)
    (inside : ∀ i, S.hole i ⊆ interior L.capped)
    (disk : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=L.capped) :
    DiskMaterialEndpoint L where
  toMaterialBoundaryLabels := labels
  puncture := L.puncture_capped_of_connected (fun i => b.inclusion ∘ labels.label i)
    labels.on_cap (fun _ _ => b.range_eq ▸ mem_range_self _) labels.face_map
  inside := inside
  disk := disk

/-- Geometric data at one endpoint. The outer labels and the shell and tube
cover are given on the physical immersion. The local tests near the two
rims are applied to the union of these sheets with the two disks filled. -/
structure MaterialEndpoint (L : MaterialSheets S p.f) where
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
  boundary : ∀ t x, abs (|t|-3)<2*width → (t,x)∈frontier L.capped →
    ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
      (∀ᶠ q in 𝓝 (t,x), (q∈L.capped ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x

/-- The radial endpoint data give the disk data. -/
def MaterialEndpoint.toDisk {L : MaterialSheets S p.f} (E : MaterialEndpoint L) :
    DiskMaterialEndpoint L where
  toMaterialBoundaryLabels := ⟨E.label,E.continuous,E.open_range,E.on_cap,E.face,E.embedded,E.inward⟩
  puncture := L.puncture_capped (fun i => b.inclusion ∘ E.label i) E.on_cap
    (MaterialBoundaryLabels.face_map (L:=L)
      ⟨E.label,E.continuous,E.open_range,E.on_cap,E.face,E.embedded,E.inward⟩) E.pieces
  inside := MaterialSheets.holes_inside_of_outside (fun t x h => E.outside t x (E.narrow.trans h))
  disk := by
    obtain ⟨D,H,body,-⟩ := disk_of_boundary_local_rounding L.capped L.compact_capped E.positive
      E.narrow E.outside E.center E.boundary
    exact ⟨D.trans H,body⟩

omit [T2Space M] in
/-- The input chart for the whole-bridge deformation from the disk data.
This is `MaterialEndpoint.round_chart` with the rounding used only through
its two consequences. -/
theorem DiskMaterialEndpoint.round_chart {L : MaterialSheets S p.f} (E : DiskMaterialEndpoint L)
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

omit [T2Space M] in
/-- Produce the input chart for the whole-bridge deformation, on the
original material manifold and with its original labeled outer faces. -/
theorem MaterialEndpoint.round_chart {L : MaterialSheets S p.f} (E : MaterialEndpoint L)
    (u v : Ambient (m+1)) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ k : ImmersedRegion (m+1) M N, Injective k.map ∧ range k.map=roundSource u v r ∧
      ∃ a : OuterFaceLabels k p u v r F, a.label=E.label :=
  E.toDisk.round_chart u v hu hv sep hr small

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N']
  [IsManifold (𝓡∂ (m+1)) ∞ M'] [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b' : SmoothBoundary (m+1) M' N'} {q : Point b' R}
  {F' G' : Bool → SmoothDiskEmbedding (m+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S' : StandardAttachment F' G' c'}

/-- The whole-bridge deformation for two material attachments whose
roundings enter only as disks. The tame radius and the clearance are kept
as in `material_bridge_deformation`. -/
theorem disk_material_bridge_deformation {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : DiskMaterialEndpoint L) (B : DiskMaterialEndpoint J)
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

/-- The whole-bridge deformation for two independently rounded material
attachments. The source charts, placements of both holes and matching of
their labels are constructed. The original tame radius and clearance are
preserved, including zero clearance for overlapping physical fillings. -/
theorem material_bridge_deformation {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialEndpoint L) (B : MaterialEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (A.label i)=range (B.label i)) ∧
      StandardConnection A.label δ p (e.point q) :=
  disk_material_bridge_deformation A.toDisk B.toDisk ft gt hδ gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
