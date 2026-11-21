import ExtendibilityPaper.Geometry.SmoothDiskPatchCappedHomeomorph
import ExtendibilityPaper.Geometry.CappedDiskFlat
import ExtendibilityPaper.Geometry.SmoothDiskPatchAttachment

/-!
# The actual capped neighborhood with its distinguished normal face

The curved-to-flat homeomorphism retains the full disk at normal coordinate
`a`, including its rim. No unspecified ball homeomorphism is asserted to
preserve this face. This is a relative model of the patch neighborhood,
not a statement about its complement in an outer disk.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry
namespace CappedDisk
variable {H : Type*} [NormedAddCommGroup H] (a : ℝ)

/-- The full face at the positive endpoint of the hypersurface normal. -/
def topFace : Set (Source H a) := {p | p.val.2.1=a}

/-- The literal disk parametrization of the endpoint face. -/
def topFacePoint (v : closedBall (0:H) 1) : Source H a :=
  ⟨(v.val,a,0),mem_closedBall_zero_iff.mp v.property,le_rfl,by simp,by simp⟩

@[simp] theorem topFacePoint_mem (v : closedBall (0:H) 1) :
    topFacePoint a v ∈ topFace (H:=H) a := rfl

/-- At the full normal endpoint the rounded-rim coefficient must vanish. -/
theorem conormal_zero_of_mem_topFace {p : Source H a} (hp : p∈topFace (H:=H) a) :
    p.val.2.2=0 := by
  have hn := p.property.2.2.2
  change p.val.2.1=a at hp
  rw [hp] at hn
  nlinarith [sq_nonneg p.val.2.2]

/-- The distinguished face is exactly the literal disk section, including
all points over the rim. -/
theorem range_topFacePoint : range (topFacePoint (H:=H) a)=topFace a := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    exact topFacePoint_mem a v
  · intro hp
    refine ⟨⟨p.val.1,mem_closedBall_zero_iff.mpr p.property.1⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext hp.symm (conormal_zero_of_mem_topFace a hp).symm)

/-- The endpoint face has its actual disk topology, with explicit inverse
obtained by reading the original horizontal coordinate. -/
def topFaceHomeomorph : closedBall (0:H) 1 ≃ₜ topFace (H:=H) a where
  toFun v := ⟨topFacePoint a v,topFacePoint_mem a v⟩
  invFun p := ⟨p.val.val.1,mem_closedBall_zero_iff.mpr p.val.property.1⟩
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext p.property.symm
      (conormal_zero_of_mem_topFace a p.property).symm)
  continuous_toFun := ((continuous_subtype_val.prodMk
    (continuous_const.prodMk continuous_const)).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).comp
    continuous_subtype_val).subtype_mk _

@[simp] theorem topFaceHomeomorph_apply (v : closedBall (0:H) 1) :
    (topFaceHomeomorph (H:=H) a v).val=topFacePoint a v := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (n : E) (hn : ‖n‖=1)

@[simp] theorem flatMap_topFacePoint (v : closedBall (0:normalHyperplane n) 1) :
    flatMap n (topFacePoint a v)=(v.val:E)+a • n := by
  simp [flatMap,topFacePoint]

/-- The exact physical image of the capped face is the parallel flat disk. -/
theorem flatMap_image_topFace :
    flatMap n '' topFace (H:=normalHyperplane n) a=
      (fun v : normalHyperplane n => (v:E)+a • n) '' closedBall 0 1 := by
  rw [←range_topFacePoint,←Set.range_comp]
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,flatMap_topFacePoint a n v |>.symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,flatMap_topFacePoint a n ⟨v,hv⟩⟩

end CappedDisk

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hreach : HasReach (F.stereographicBoundaryParam n hn '' closedBall 0 1) R)
variable {a : ℝ} (ha : 0≤a) (haR : a<R)

/-- The actual positive parallel face of the curved patch. Its normal is
the specified normal, so outward applications must choose the outward normal. -/
def patchTopFace (a : ℝ) : Set (Ambient d) :=
  (fun v => F.stereographicBoundaryParam n hn v+
    a • F.stereographicNormal normal n hn v) '' closedBall 0 1

/-- The distinguished physical face is precisely the parallel image of the
original closed source hemisphere. -/
theorem patchTopFace_eq_normalTube_image :
    F.patchTopFace normal n hn a=
      (fun x : RoundBall.Boundary d =>
        WorkingCollar.normalTube F.toImmersedRegion normal (x,a)) ''
          {x | 0≤⟪n,x.val⟫_ℝ} := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨RoundBall.inverseStereoSphere n hn v,
      RoundBall.inverseStereo_inner_nonneg n hn (mem_closedBall_zero_iff.mp hv),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    let v := RoundBall.hemisphereStereo n hn x.val
    have hv : v∈closedBall (0:normalHyperplane n) 1 :=
      mem_closedBall_zero_iff.mpr (RoundBall.norm_hemisphereStereo_le_one n hn
        (mem_sphere_zero_iff_norm.mp x.property) hx)
    have he : RoundBall.inverseStereoSphere n hn v=x :=
      Subtype.ext (RoundBall.inverseStereo_hemisphereStereo n hn
        (mem_sphere_zero_iff_norm.mp x.property) hx)
    refine ⟨v,hv,?_⟩
    change F.stereographicNormalMap normal n hn (v,a)=_
    rw [stereographicNormalMap_eq_normalTube,he]

include ha haR in
/-- Choosing the actual outward normal identifies the capped face with the
literal attachment in the frontier of the whole outer neighborhood. -/
theorem patchTopFace_outward_eq_attachment :
    F.patchTopFace (F.outwardNormal normal hR hTube) n hn a=
      cthickening a (F.boundaryMap '' {x : RoundBall.Boundary d | 0≤⟪n,x.val⟫_ℝ}) ∩
        frontier (cthickening a F.image) := by
  have hA : IsCompact (F.boundaryMap ''
      {x : RoundBall.Boundary d | 0≤⟪n,x.val⟫_ℝ}) := by
    rw [←F.image_stereographicBoundaryParam_closedBall n hn]
    exact F.isCompact_stereographicPatch n hn
  rw [F.cthickening_patch_inter_outerFrontier normal hR hTube _ hA ha haR,
    F.patchTopFace_eq_normalTube_image]
  rfl

@[simp] theorem patchCappedMap_topFacePoint (v : closedBall (0:normalHyperplane n) 1) :
    F.patchCappedMap normal n hn (CappedDisk.topFacePoint a v)=
      F.stereographicBoundaryParam n hn v.val+
        a • F.stereographicNormal normal n hn v.val := by
  simp [patchCappedMap_apply,CappedDisk.topFacePoint]

/-- Exact image of the whole source face, with no removed rim endpoints. -/
theorem patchCappedMap_image_topFace :
    F.patchCappedMap normal n hn '' CappedDisk.topFace (H:=normalHyperplane n) a=
      F.patchTopFace normal n hn a := by
  rw [←CappedDisk.range_topFacePoint,←Set.range_comp]
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,(F.patchCappedMap_topFacePoint normal n hn v).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,F.patchCappedMap_topFacePoint normal n hn ⟨v,hv⟩⟩

include hc hR hTube hreach ha haR in
/-- The face is a subset of the actual closed metric neighborhood. -/
theorem patchTopFace_subset_neighborhood : F.patchTopFace normal n hn a ⊆
    cthickening a (F.stereographicBoundaryParam n hn '' closedBall 0 1) := by
  rw [←F.patchCappedMap_image_topFace normal n hn]
  rintro z ⟨p,_,rfl⟩
  exact F.patchCappedMap_mem_cthickening normal n hn hc hR hTube hreach ha haR p

/-- The explicit curved-to-flat homeomorphism before any ball normalization. -/
def patchCappedFlatHomeomorph :
    cthickening a (F.stereographicBoundaryParam n hn '' closedBall 0 1) ≃ₜ
      cthickening a (FlatDisk.disk n) :=
  (F.patchCappedHomeomorph normal n hn hc hR hTube hreach ha haR).symm.trans
    (CappedDisk.flatNeighborhoodHomeomorph n hn ha)

@[simp] theorem patchCappedFlatHomeomorph_apply_capped
    (p : CappedDisk.Source (normalHyperplane n) a) :
    (F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR
      (F.patchCappedHomeomorph normal n hn hc hR hTube hreach ha haR p)).val=
        CappedDisk.flatMap n p := by
  simp [patchCappedFlatHomeomorph]

@[simp] theorem patchCappedFlatHomeomorph_symm_apply_capped
    (p : CappedDisk.Source (normalHyperplane n) a) :
    ((F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR).symm
      (CappedDisk.flatNeighborhoodHomeomorph n hn ha p)).val=
        F.patchCappedMap normal n hn p := by
  simp [patchCappedFlatHomeomorph,patchCappedHomeomorph_apply,patchCappedMap_apply]

/-- On every point of the attaching disk the same horizontal coordinate is
preserved exactly, not merely up to an unspecified disk homeomorphism. -/
theorem patchCappedFlatHomeomorph_apply_topFace
    (v : closedBall (0:normalHyperplane n) 1) :
    (F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR
      (F.patchCappedHomeomorph normal n hn hc hR hTube hreach ha haR
        (CappedDisk.topFacePoint a v))).val=(v.val:Ambient d)+a • n := by
  rw [patchCappedFlatHomeomorph_apply_capped,CappedDisk.flatMap_topFacePoint]

/-- The inverse has the literal original curved endpoint formula on the
whole flat face. -/
theorem patchCappedFlatHomeomorph_symm_apply_topFace
    (v : closedBall (0:normalHyperplane n) 1) :
    ((F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR).symm
      (CappedDisk.flatNeighborhoodHomeomorph n hn ha (CappedDisk.topFacePoint a v))).val=
        F.stereographicBoundaryParam n hn v.val+
          a • F.stereographicNormal normal n hn v.val := by
  rw [patchCappedFlatHomeomorph_symm_apply_capped,patchCappedMap_topFacePoint]

/-- The endpoint-face predicate is transported exactly in both directions. -/
theorem patchCappedFlatHomeomorph_mem_topFace_iff
    (z : cthickening a (F.stereographicBoundaryParam n hn '' closedBall 0 1)) :
    (F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR z).val∈
      (fun v : normalHyperplane n => (v:Ambient d)+a • n) '' closedBall 0 1 ↔
        z.val∈F.patchTopFace normal n hn a := by
  let e := F.patchCappedHomeomorph normal n hn hc hR hTube hreach ha haR
  obtain ⟨p,rfl⟩ := e.surjective z
  rw [←CappedDisk.flatMap_image_topFace a n,
    ←F.patchCappedMap_image_topFace normal n hn]
  dsimp [e]
  rw [patchCappedFlatHomeomorph_apply_capped]
  change CappedDisk.flatMap n p∈CappedDisk.flatMap n '' CappedDisk.topFace a ↔
    F.patchCappedMap normal n hn p∈F.patchCappedMap normal n hn '' CappedDisk.topFace a
  rw [(CappedDisk.flatMap_injective n hn).mem_set_image,
    (F.patchCappedMap_injective normal n hn hc hR hTube hreach ha haR).mem_set_image]

/-- Exact image equality for the distinguished faces as subspaces of the
actual closed neighborhoods. -/
theorem patchCappedFlatHomeomorph_image_topFace :
    F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR ''
      {z | z.val∈F.patchTopFace normal n hn a}=
        {z | z.val∈(fun v : normalHyperplane n => (v:Ambient d)+a • n) ''
          closedBall 0 1} := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (F.patchCappedFlatHomeomorph_mem_topFace_iff normal n hn hc hR hTube
      hreach ha haR y).mpr hy
  · intro hz
    obtain ⟨y,rfl⟩ := (F.patchCappedFlatHomeomorph normal n hn hc hR hTube hreach ha haR).surjective z
    exact ⟨y,(F.patchCappedFlatHomeomorph_mem_topFace_iff normal n hn hc hR hTube
      hreach ha haR y).mp hz,rfl⟩

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CappedDisk.topFacePoint_mem,
      ``ExtendibilityPaper.Geometry.CappedDisk.conormal_zero_of_mem_topFace,
      ``ExtendibilityPaper.Geometry.CappedDisk.range_topFacePoint,
      ``ExtendibilityPaper.Geometry.CappedDisk.topFaceHomeomorph,
      ``ExtendibilityPaper.Geometry.CappedDisk.topFaceHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_topFacePoint,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_image_topFace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchTopFace_eq_normalTube_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchTopFace_outward_eq_attachment,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap_topFacePoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap_image_topFace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchTopFace_subset_neighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph_apply_capped,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph_symm_apply_capped,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph_apply_topFace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph_symm_apply_topFace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph_mem_topFace_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedFlatHomeomorph_image_topFace] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
