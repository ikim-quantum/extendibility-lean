import ExtendibilityPaper.SectionNine.BridgeCapOriginalFilletZone

/-! Material sheets of the original bridge with an added fillet at each
rim.

The source consists of the two closed annular pieces, the open tube with
its cylinder coordinate, and a compact added piece `fil i` at each rim.
The added piece need not lie over the physical shell. It may lie on the
hole side of the inner sphere of the annulus. Its only physical condition
is that it lies in the rim zone of the standard attachment. No tube
coordinate is given on the added piece and the collar relation of the
standard attachment is used only on the closed unit cylinder. The closed
annular sheet is enlarged by the added piece and its coordinate there is
the annular chart of the physical position.

Collisions are excluded as follows. A point of an annular piece has
material coordinate in the round filled cap, which meets the open handle
cylinder nowhere. A point of the added piece has material coordinate
outside the deep part of the handle, so a tube point with the same
material coordinate lies in the shallow collar. There the tube map is the
annular chart of the physical position, so the two points have the same
physical position, and the immersion is injective on the added piece
together with the shallow collar. -/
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
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

/-- The occupied set of sheets constructed over an original attachment. -/
theorem OriginalAttachment.occupied_of_sheets (A : OriginalAttachment S f) (L : MaterialSheets S f)
    (caps : ∀ i, A.ann i ⊆ L.cap i) (tube : A.tube ⊆ L.tube)
    (onTube : ∀ y∈A.tube, S.tubeChart (L.coord y)=A.tubeMap y)
    (onCap : ∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y))
    (parts : ∀ y∈L.tube, y∈A.tube ∨ ∃ i, y∈L.cap i) : L.occupied=A.materialImage := by
  have capImage (i : Bool) {x : M} (hx : x∈L.cap i) :
      S.annulus i (f.map x)∈A.materialImage := by
    rcases A.cover x with ⟨j,hj⟩|ht
    · have hj' := caps j hj
      cases i <;> cases j
      · exact Or.inl (Or.inl ⟨x,hj,rfl⟩)
      · exact (disjoint_left.mp L.disjoint hx hj').elim
      · exact (disjoint_left.mp L.disjoint hj' hx).elim
      · exact Or.inl (Or.inr ⟨x,hj,rfl⟩)
    · exact Or.inr ⟨x,ht,(onTube x ht).symm.trans (onCap i x hx (tube ht))⟩
  ext z
  constructor
  · rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
    · exact capImage false hx
    · exact capImage true hx
    · rcases parts x hx with ht|⟨i,hi⟩
      · exact Or.inr ⟨x,ht,(onTube x ht).symm⟩
      · change S.tubeChart (L.coord x)∈_
        rw [onCap i x hi hx]
        exact capImage i hi
  · rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
    · exact Or.inl (Or.inl ⟨x,caps false hx,rfl⟩)
    · exact Or.inl (Or.inr ⟨x,caps true hx,rfl⟩)
    · exact Or.inr ⟨x,tube hx,onTube x hx⟩

/-- The original bridge with an added compact piece at each rim.
`seamDepth` bounds the depth at which tube points approach the enlarged
annular pieces. `depth` is the depth of the shallow collar of the tube on
which the immersion is the collar chart and is injective together with
the added piece. -/
structure FilletAttachment (S : StandardAttachment F G c) (f : ImmersedRegion (m+1) M N) where
  ann : Bool → Set M
  compact_ann : ∀ i, IsCompact (ann i)
  ann_shell : ∀ i, MapsTo f.map (ann i) ((F i).image \ interior (G i).image)
  fil : Bool → Set M
  compact_fil : ∀ i, IsCompact (fil i)
  ext_disjoint : Disjoint (ann false ∪ fil false) (ann true ∪ fil true)
  ext_injective : ∀ i, InjOn f.map (ann i ∪ fil i)
  tube : Set M
  open_tube : IsOpen tube
  cover : ∀ x, (∃ i, x∈ann i ∪ fil i) ∨ x∈tube
  coord : M → ℝ × Ambient m
  smooth_coord : ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ coord tube
  regular_coord : ∀ x∈tube, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) coord x)
  coord_injective : InjOn coord tube
  cylinder : MapsTo coord tube (Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  seamDepth : ℝ
  seam_depth : ∀ i, Ioo (-seamDepth) seamDepth ×ˢ closedBall (0:Ambient m) 1 ⊆ S.seam i
  near_attach : ∀ i, ∀ x∈(ann i ∪ fil i) ∩ closure tube, ∀ᶠ y in 𝓝 x, y∈tube →
    1-seamDepth<portSign i*(coord y).1 ∧
      f.map y=c i (portSign i*(coord y).1-1,(coord y).2)
  depth : ℝ
  depth_le : depth ≤ seamDepth
  fil_zone : ∀ i, MapsTo f.map (fil i) (S.rimZone depth i)
  collar_attach : ∀ i, ∀ y∈tube, 1-depth<portSign i*(coord y).1 →
    f.map y=c i (portSign i*(coord y).1-1,(coord y).2)
  fil_collar : ∀ i, ∀ x∈fil i, ∀ y∈tube, 1-depth<portSign i*(coord y).1 →
    f.map x=f.map y → x=y

namespace FilletAttachment

private theorem closed_cylinder {q : ℝ × Ambient m}
    (hq : q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) :
    q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 := ⟨Ioo_subset_Icc_self hq.1,hq.2⟩

/-- The enlarged closed annular pieces and the tube form an original
attachment. The seam relation and the absence of extra identifications
are derived. -/
def original (B : FilletAttachment S f) (round : S.Round) : OriginalAttachment S f where
  ann := fun i => B.ann i ∪ B.fil i
  compact_ann := fun i => (B.compact_ann i).union (B.compact_fil i)
  ann_disjoint := B.ext_disjoint
  ann_injective := B.ext_injective
  ann_source := fun i x hx => hx.elim (fun h => S.shell_source i (B.ann_shell i h))
    (fun h => (B.fil_zone i h).1)
  ann_domain := fun i x hx => by
    rcases hx with h|h
    · have im := mem_image_of_mem (S.annulus i) (B.ann_shell i h)
      rw [S.shell_image] at im
      exact S.filled_cap_inside i im.1
    · exact (B.fil_zone i h).2.1.1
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
    B.coord_injective ha hb (physicalHandle_injective (closed_cylinder (B.cylinder ha))
      (closed_cylinder (B.cylinder hb)) eq)
  tube_domain := fun y hy => round.handle_inside ⟨B.coord y,closed_cylinder (B.cylinder hy),rfl⟩
  face := fun i x hx => by
    filter_upwards [B.near_attach i x hx] with y h inT
    obtain ⟨shallow,attach⟩ := h inT
    rw [attach]
    exact (S.collar_point (B.seam_depth i) (B.cylinder inT) shallow).2
  separate := fun i x hx y hy eq => by
    have cyl := B.cylinder hy
    rcases hx with ha|hf
    · exfalso
      have im := mem_image_of_mem (S.annulus i) (B.ann_shell i ha)
      rw [S.shell_image] at im
      have inBall : physicalHandle (B.coord y)∈S.placement i '' closedBall 0 1 := by
        have h := im.1
        rw [eq] at h
        exact h
      have port := (round.handle_ball i (closed_cylinder cyl)).mp inBall
      have below := portSign_mul_lt i cyl.1
      rw [port,portSign_mul_self] at below
      exact lt_irrefl _ below
    · have zone := B.fil_zone i hf
      have shallow : 1-B.depth<portSign i*(B.coord y).1 := by
        by_contra deep
        apply zone.2.2
        rw [eq]
        exact ⟨B.coord y,⟨closed_cylinder cyl,not_lt.mp deep⟩,rfl⟩
      have attach := B.collar_attach i y hy shallow
      obtain ⟨src,val⟩ := S.collar_point (B.seam_depth i) cyl
        (show 1-B.seamDepth<portSign i*(B.coord y).1 by linarith [B.depth_le])
      rw [←attach] at src val
      exact B.fil_collar i x hf y hy shallow ((S.annulus i).injOn zone.1 src (eq.trans val.symm))

/-- The material image of the closed pieces: the annular coordinates of
the enlarged annular pieces and the physical handle over the tube. -/
def materialImage (B : FilletAttachment S f) : Set (ℝ × Ambient m) :=
  ((S.annulus false ∘ f.map) '' (B.ann false ∪ B.fil false) ∪
    (S.annulus true ∘ f.map) '' (B.ann true ∪ B.fil true)) ∪
    physicalHandle '' (B.coord '' B.tube)

/-- Material sheets of the original bridge with added fillets. The cap
sheets contain the annular pieces and the added pieces. The tube sheet
contains the tube and the added pieces. Every point is a shell point of a
cap sheet or a point of the tube sheet. The sheets occupy the material
image of the closed pieces. -/
theorem exists_sheets [T2Space M] [CompactSpace M] (B : FilletAttachment S f) (round : S.Round) :
    ∃ L : MaterialSheets S f, (∀ i, B.ann i ∪ B.fil i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧
      (∀ i, B.fil i ⊆ L.tube) ∧
      (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
      (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
      (∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube) ∧
      L.occupied=B.materialImage := by
  obtain ⟨L,caps,tube,onTube,onCap,near,parts⟩ := (B.original round).exists_sheets
  have filTube (i : Bool) : B.fil i ⊆ L.tube :=
    fun x hx => near i x (caps i (Or.inr hx)) (B.fil_zone i hx).2.1.2
  refine ⟨L,caps,tube,filTube,onTube,onCap,fun x => ?_,
    ((B.original round).occupied_of_sheets L caps tube onTube onCap parts).trans ?_⟩
  · rcases B.cover x with ⟨i,ha|hf⟩|ht
    · exact Or.inl ⟨i,caps i (Or.inl ha),B.ann_shell i ha⟩
    · exact Or.inr (filTube i hf)
    · exact Or.inr (tube ht)
  · change (_ ∪ _) ∪ (physicalHandle ∘ B.coord) '' B.tube=
      (_ ∪ _) ∪ physicalHandle '' (B.coord '' B.tube)
    rw [image_comp physicalHandle B.coord B.tube]
    rfl

end FilletAttachment
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.OriginalAttachment.occupied_of_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.original,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
