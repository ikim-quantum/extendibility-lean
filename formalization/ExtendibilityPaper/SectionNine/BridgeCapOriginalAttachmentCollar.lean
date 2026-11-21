import ExtendibilityPaper.SectionNine.BridgeCapOriginalAttachment

/-! Material sheets from the attaching collars of the original bridge.

The seam relation between a closed annular piece and the tube is derived
from the physical collar chart `c i` at the attaching face. No
coordinate of the standard attachment enters the hypotheses on the
bridge. The tube is given by its cylinder coordinate on an open piece,
with values in the closed unit disk and strictly between the two ends.
Near an attaching face the immersion is the collar chart in these
coordinates, at tube points only.

Two properties of the constructed standard attachment are not fields of
`StandardAttachment` and are needed here. The handle cylinder lies in the
open handle chart, and each filled cap is the round unit ball at its port.
They are recorded in `StandardAttachment.Round` and proved for the
attachment constructed from the same data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

/-- The original bridge described on the source by its closed annular
pieces, its open tube with a cylinder coordinate, and the physical collar
charts at the two attaching faces. The annular pieces are embedded in the
physical shells but need not fill them. The physical images of the tube
and of the annular pieces may overlap arbitrarily. -/
structure CollarAttachment (F G : Bool → SmoothDiskEmbedding (m+1))
    (c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (f : ImmersedRegion (m+1) M N) where
  ann : Bool → Set M
  compact_ann : ∀ i, IsCompact (ann i)
  ann_disjoint : Disjoint (ann false) (ann true)
  ann_injective : ∀ i, InjOn f.map (ann i)
  ann_shell : ∀ i, MapsTo f.map (ann i) ((F i).image \ interior (G i).image)
  tube : Set M
  open_tube : IsOpen tube
  cover : ∀ x, (∃ i, x∈ann i) ∨ x∈tube
  coord : M → ℝ × Ambient m
  smooth_coord : ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ coord tube
  regular_coord : ∀ x∈tube, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) coord x)
  coord_injective : InjOn coord tube
  cylinder : MapsTo coord tube (Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  ends : ∀ i, ∀ x∈ann i ∩ closure tube,
    Tendsto (fun y => (coord y).1) (𝓝[tube] x) (𝓝 (portSign i))
  attach : ∀ i, ∀ x∈ann i ∩ closure tube,
    ∀ᶠ y in 𝓝[tube] x, f.map y=c i (portSign i*(coord y).1-1,(coord y).2)

namespace CollarAttachment
variable {f : ImmersedRegion (m+1) M N}

private theorem sign_sq (i : Bool) : portSign i*portSign i=1 := by cases i <;> norm_num [portSign]

/-- The collar description gives the material description relative to any
standard attachment in round normal form. The material tube map is the
physical handle in the cylinder coordinate. -/
def original (B : CollarAttachment F G c f) (S : StandardAttachment F G c) (round : S.Round) :
    OriginalAttachment S f where
  ann := B.ann
  compact_ann := B.compact_ann
  ann_disjoint := B.ann_disjoint
  ann_injective := B.ann_injective
  ann_source := fun i _ hx => S.shell_source i (B.ann_shell i hx)
  ann_domain := fun i x hx => by
    have h := mem_image_of_mem (S.annulus i) (B.ann_shell i hx)
    rw [S.shell_image] at h
    exact S.filled_cap_inside i h.1
  tube := B.tube
  open_tube := B.open_tube
  cover := B.cover
  tubeMap := physicalHandle ∘ B.coord
  smooth_tube := smooth_physicalHandle.contMDiff.comp_contMDiffOn B.smooth_coord
  regular_tube := fun x hx => by
    have cyl := B.cylinder hx
    exact regular_after_map (smooth_physicalHandle.contDiffAt.differentiableAt (by simp))
      (physicalHandle_regular (u:=(B.coord x).1) (x:=(B.coord x).2)
        (abs_le.mpr ⟨cyl.1.1.le,cyl.1.2.le⟩) (mem_closedBall_zero_iff.mp cyl.2))
      ((B.smooth_coord.contMDiffAt (B.open_tube.mem_nhds hx)).mdifferentiableAt (by simp))
      (B.regular_coord x hx)
  tube_injective := fun a ha b hb eq =>
    B.coord_injective ha hb (physicalHandle_injective
      ⟨Ioo_subset_Icc_self (B.cylinder ha).1,(B.cylinder ha).2⟩
      ⟨Ioo_subset_Icc_self (B.cylinder hb).1,(B.cylinder hb).2⟩ eq)
  tube_domain := fun y hy => round.handle_inside
    ⟨B.coord y,⟨Ioo_subset_Icc_self (B.cylinder hy).1,(B.cylinder hy).2⟩,rfl⟩
  face := fun i x hx => by
    obtain ⟨u,v,ou,_,hu,hv,inSeam⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
      (isCompact_closedBall (0:Ambient m) 1) (S.open_seam i) (S.closed_face i)
    have t0 : Tendsto (fun y => portSign i*(B.coord y).1-1) (𝓝[B.tube] x) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x:=portSign i)).mul (B.ends i x hx)).sub
        (tendsto_const_nhds (x:=(1:ℝ)))
      rwa [sign_sq,sub_self] at h
    have ev := t0 (ou.mem_nhds (hu rfl))
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [ev,self_mem_nhdsWithin,B.attach i x hx] with y h1 h2 h3
    have cyl := B.cylinder h2
    have hp : (portSign i*(B.coord y).1-1,(B.coord y).2)∈S.seam i := inSeam ⟨h1,hv cyl.2⟩
    have glued := (S.material_end i _ hp cyl.2).2
    rw [←h3] at glued
    rw [glued]
    have eq : portSign i*(1+(portSign i*(B.coord y).1-1))=(B.coord y).1 := by
      rw [show portSign i*(1+(portSign i*(B.coord y).1-1))=portSign i*portSign i*(B.coord y).1
        by ring,sign_sq,one_mul]
    change physicalHandle (portSign i*(1+(portSign i*(B.coord y).1-1)),(B.coord y).2)=
      physicalHandle (B.coord y)
    rw [eq]
  separate := fun i x hx y hy eq => by
    exfalso
    have cyl := B.cylinder hy
    have h := mem_image_of_mem (S.annulus i) (B.ann_shell i hx)
    rw [S.shell_image] at h
    obtain ⟨z,hz,pz⟩ := h.1
    have ball := (round.round_cap i z).mpr hz
    rw [pz,eq] at ball
    have meet := physicalHandle_meets_caps (u:=(B.coord y).1) (x:=(B.coord y).2)
      (abs_le.mpr ⟨cyl.1.1.le,cyl.1.2.le⟩) (mem_closedBall_zero_iff.mp cyl.2)
    change ((physicalHandle (B.coord y)).1-3*portSign i)^2+‖(physicalHandle (B.coord y)).2‖^2≤1
      at ball
    cases i
    · have hit := meet.2.mp (by
        change ((physicalHandle (B.coord y)).1+3)^2+‖(physicalHandle (B.coord y)).2‖^2≤1
        have same : (physicalHandle (B.coord y)).1-3*portSign false=
            (physicalHandle (B.coord y)).1+3 := by norm_num [portSign]
        rwa [same] at ball)
      exact cyl.1.1.ne' hit
    · have hit := meet.1.mp (by
        change ((physicalHandle (B.coord y)).1-3)^2+‖(physicalHandle (B.coord y)).2‖^2≤1
        have same : (physicalHandle (B.coord y)).1-3*portSign true=
            (physicalHandle (B.coord y)).1-3 := by norm_num [portSign]
        rwa [same] at ball)
      exact cyl.1.2.ne hit

/-- Material sheets of the original bridge from its closed annular pieces
and attaching collars, for a standard attachment in round normal form.
The last statement is the cover by shell points of the caps and by the
tube sheet used at a material endpoint. -/
theorem exists_sheets [T2Space M] [CompactSpace M] (B : CollarAttachment F G c f)
    (S : StandardAttachment F G c) (round : S.Round) :
    ∃ L : MaterialSheets S f, (∀ i, B.ann i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧
      (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
      (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
      (∀ y∈L.tube, y∈B.tube ∨ ∃ i, y∈L.cap i) ∧
      ∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube := by
  obtain ⟨L,caps,tube,onTube,onCap,_,parts⟩ := (B.original S round).exists_sheets
  exact ⟨L,caps,tube,onTube,onCap,parts,fun x => (B.cover x).imp
    (fun ⟨i,hi⟩ => ⟨i,caps i hi,B.ann_shell i hi⟩) (fun h => tube h)⟩

/-- The material image of the closed pieces in the collar description:
the annular coordinates of the closed annular pieces and the physical
handle over the cylinder coordinates of the tube. -/
def materialImage (B : CollarAttachment F G c f) (S : StandardAttachment F G c) :
    Set (ℝ × Ambient m) :=
  ((S.annulus false ∘ f.map) '' B.ann false ∪ (S.annulus true ∘ f.map) '' B.ann true) ∪
    physicalHandle '' (B.coord '' B.tube)

/-- The constructed sheets occupy exactly the material image of the
closed pieces. -/
theorem exists_sheets_image [T2Space M] [CompactSpace M] (B : CollarAttachment F G c f)
    (S : StandardAttachment F G c) (round : S.Round) :
    ∃ L : MaterialSheets S f, (∀ i, B.ann i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧
      (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
      (∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube) ∧
      L.occupied=B.materialImage S := by
  obtain ⟨L,caps,tube,onTube,_,image⟩ := (B.original S round).exists_sheets_image
  refine ⟨L,caps,tube,onTube,fun x => (B.cover x).imp
    (fun ⟨i,hi⟩ => ⟨i,caps i hi,B.ann_shell i hi⟩) (fun h => tube h),image.trans ?_⟩
  change (_ ∪ _) ∪ (physicalHandle ∘ B.coord) '' B.tube=
    (_ ∪ _) ∪ physicalHandle '' (B.coord '' B.tube)
  rw [image_comp physicalHandle B.coord B.tube]
  rfl

end CollarAttachment

/-- From two nested physical disks at each end, the collar charts of the
tube at its attaching faces, and the closed pieces of the original bridge,
there are a standard attachment and material sheets on the original
source. -/
theorem collar_attachment_material_sheets [NeZero m] [T2Space M] [CompactSpace M]
    (nested : ∀ i, (G i).image⊆interior (F i).image)
    (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
    (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)
    (face : ∀ i x, x∈closedBall (0:Ambient m) 1 → c i (0,x)∈frontier (G i).image)
    (side : ∀ i x, x∈closedBall (0:Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image)
    {f : ImmersedRegion (m+1) M N} (B : CollarAttachment F G c f) :
    ∃ (S : StandardAttachment F G c) (L : MaterialSheets S f), S.Round ∧
      (∀ i, B.ann i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧
      (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
      (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
      (∀ y∈L.tube, y∈B.tube ∨ ∃ i, y∈L.cap i) ∧
      ∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube := by
  obtain ⟨S,round⟩ := standard_attachment_exists_round F G nested c cover sc sic face side
  obtain ⟨L,h⟩ := B.exists_sheets S round
  exact ⟨S,L,round,h⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.standard_attachment_exists_round,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarAttachment.original,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarAttachment.exists_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarAttachment.exists_sheets_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.collar_attachment_material_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
