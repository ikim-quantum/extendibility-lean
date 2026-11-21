import ExtendibilityPaper.SectionNine.BridgeCanonicalAttachmentSource
import ExtendibilityPaper.SectionNine.BridgeUnmarkedFilledDeformation

/-! Lemma 9.4 for the smooth source of a three-disk attachment.

The global chart `materialChart` of a punctured attachment onto the model
source depends on a matching onto the reference. For two matchings which
are normalized on the collars of the same open face charts and send the
same holes onto the round model holes, the change of chart is a
diffeomorphism of the model source. So the smooth structure transported to
the punctured attachment does not depend on the normalized matching: its
identity map is a diffeomorphism between the two transported structures.

Every tame immersion of the model source therefore is, through either
chart, an immersion of the punctured attachment, and conversely. The model
source has the canonical punctured presentation, so the deformation
theorem for unmarked presentations applies to any two tame immersions of
the smooth sources of two independently glued attachments, with marked
annular ends, the original tame radius of the outer fillings and the
prescribed lower bound on their distance.

Nothing here relates the transported structure to a smooth structure given
independently on a material source. That comparison is the recognition of
the physical material. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.Geometry.TameParameterSpace ExtendibilityPaper.SectionNine.BridgeFrame
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- The model source is read in the closed unit ball by the canonical
presentation. -/
theorem modelPlacement_symm_mem (z : ModelSource m) :
    (modelPlacement m).symm z.val ∈ closedBall (0:V) 1 := by
  have mem : (canonicalPresentation m).j.map z ∈ range (canonicalPresentation m).j.map :=
    mem_range_self z
  rw [(canonicalPresentation m).occupied] at mem
  have body : (canonicalPresentation m).body.image = closedBall (0:V) 1 :=
    SmoothDiskEmbedding.round_image (0:V) 1 one_pos
  rw [body] at mem
  exact mem.1

section Independence
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
  {M₁ M₂ : BallMatch f (refMiddle m) h (refEnd m)} {X : Bool → SmoothDiskEmbedding (m+1)}

/-- The change of chart in ambient coordinates. -/
theorem materialChart_transition_val
    (Ψ : RoundBall.Source (m+1) → RoundBall.Source (m+1))
    (hΨ : ∀ q, M₂.ballHomeomorph q = Ψ (M₁.ballHomeomorph q))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes₁ : ∀ i, M₁.C i '' (X i).image = (refModelHole m).image)
    (holes₂ : ∀ i, M₂.C i '' (X i).image = (refModelHole m).image) (z : ModelSource m) :
    (materialChart M₂ insideX holes₂ ((materialChart M₁ insideX holes₁).symm z)).val =
      modelPlacement m
        (Ψ (RoundBall.sourceRetraction (m+1) ((modelPlacement m).symm z.val))).val := by
  have back : (materialChart M₁ insideX holes₁ ((materialChart M₁ insideX holes₁).symm z)).val =
      z.val := by rw [Homeomorph.apply_symm_apply]
  rw [materialChart_val] at back
  have first : M₁.ballHomeomorph ((materialChart M₁ insideX holes₁).symm z).val =
      RoundBall.sourceRetraction (m+1) ((modelPlacement m).symm z.val) := by
    rw [←back,Diffeomorph.symm_apply_apply]
    exact (RoundBall.sourceRetraction_coe (m+1) _).symm
  rw [materialChart_val,←first,←hΨ]
  rfl

/-- A change of chart induced by a smooth transition of the round ball is
smooth on the model source. -/
theorem contMDiff_materialChart_transition
    (Ψ : RoundBall.Source (m+1) → RoundBall.Source (m+1))
    (sΨ : ContMDiff (𝓡∂ (m+1)) (𝓡∂ (m+1)) ∞ Ψ)
    (hΨ : ∀ q, M₂.ballHomeomorph q = Ψ (M₁.ballHomeomorph q))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes₁ : ∀ i, M₁.C i '' (X i).image = (refModelHole m).image)
    (holes₂ : ∀ i, M₂.C i '' (X i).image = (refModelHole m).image) :
    ContMDiff (𝓡∂ (m+1)) (𝓡∂ (m+1)) ∞
      (fun z : ModelSource m =>
        materialChart M₂ insideX holes₂ ((materialChart M₁ insideX holes₁).symm z)) := by
  have c1 : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞
      (fun z : ModelSource m => (modelPlacement m).symm z.val) :=
    (modelPlacement m).symm.contMDiff.comp (modelRegion m).map.contMDiff
  have c2 : ContMDiff (𝓡∂ (m+1)) (𝓡∂ (m+1)) ∞
      (fun z : ModelSource m =>
        RoundBall.sourceRetraction (m+1) ((modelPlacement m).symm z.val)) :=
    (RoundBall.contMDiffOn_sourceRetraction (m+1)).comp_contMDiff c1 modelPlacement_symm_mem
  have c4 : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ (fun z : ModelSource m =>
      (Ψ (RoundBall.sourceRetraction (m+1) ((modelPlacement m).symm z.val))).val) :=
    (RoundBall.contMDiff_coe (m+1)).comp (sΨ.comp c2)
  have c5 : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ (fun z : ModelSource m => modelPlacement m
      (Ψ (RoundBall.sourceRetraction (m+1) ((modelPlacement m).symm z.val))).val) :=
    (modelPlacement m).contMDiff.comp c4
  have eq : (fun z : ModelSource m =>
      (materialChart M₂ insideX holes₂ ((materialChart M₁ insideX holes₁).symm z)).val) =
      fun z : ModelSource m => modelPlacement m
        (Ψ (RoundBall.sourceRetraction (m+1) ((modelPlacement m).symm z.val))).val :=
    funext (materialChart_transition_val Ψ hΨ insideX holes₁ holes₂)
  intro z
  have at_z : ContMDiffWithinAt (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ (fun z : ModelSource m =>
      (materialChart M₂ insideX holes₂ ((materialChart M₁ insideX holes₁).symm z)).val) univ z := by
    rw [eq]
    exact (c5 z).contMDiffWithinAt
  exact contMDiffWithinAt_univ.mp (SmoothSublevel.contMDiffWithinAt_sublevel_of_coe
    (SmoothHoledBall.contDiff_definingFunction contDiff_modelHoleFunction 0 (0:V) 3)
    (SmoothHoledBall.norm_fderiv_pos_zero contDiff_modelHoleFunction (by norm_num)
      modelHole_subset modelHole_regular) at_z)

end Independence

/-- The smooth structure transported to the punctured attachment does not
depend on the normalized matching. Two matchings normalized on the collars
of the same open face charts, which send the same holes of the ends onto the
round model holes, have global charts which differ by a diffeomorphism of
the model source. -/
theorem materialChart_independent_of_matching {F H : Bool → E → S}
    {M₁ M₂ : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
      (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε₁ δ₁ ε₂ δ₂ : ℝ}
    (N₁ : M₁.Normalized ε₁ δ₁) (N₂ : M₂.Normalized ε₂ δ₂)
    {X : Bool → SmoothDiskEmbedding (m+1)} (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes₁ : ∀ i, M₁.C i '' (X i).image = (refModelHole m).image)
    (holes₂ : ∀ i, M₂.C i '' (X i).image = (refModelHole m).image) :
    ∃ Θ : Diffeomorph (𝓡∂ (m+1)) (𝓡∂ (m+1)) (ModelSource m) (ModelSource m) ∞,
      ∀ q, materialChart M₂ insideX holes₂ q = Θ (materialChart M₁ insideX holes₁ q) := by
  obtain ⟨Ψ,-,h12,-⟩ := ball_structure_independent_of_matching N₁ N₂
  obtain ⟨Ψ',-,h21,-⟩ := ball_structure_independent_of_matching N₂ N₁
  let Θ : Diffeomorph (𝓡∂ (m+1)) (𝓡∂ (m+1)) (ModelSource m) (ModelSource m) ∞ :=
    { toEquiv := ((materialChart M₁ insideX holes₁).symm.trans
        (materialChart M₂ insideX holes₂)).toEquiv
      contMDiff_toFun := contMDiff_materialChart_transition Ψ Ψ.contMDiff h12 insideX holes₁ holes₂
      contMDiff_invFun :=
        contMDiff_materialChart_transition Ψ' Ψ'.contMDiff h21 insideX holes₂ holes₁ }
  refine ⟨Θ,fun q => ?_⟩
  change _ = materialChart M₂ insideX holes₂
    ((materialChart M₁ insideX holes₁).symm (materialChart M₁ insideX holes₁ q))
  rw [Homeomorph.symm_apply_apply]

/-- Lemma 9.4 on the smooth source of a three-disk attachment. Two tame
immersions of the model source with marked annular ends are joined by a
deformation: at every time the host and both inward-filled balls have the
original tame radius, and the lower bound on the distance of the outer
fillings is preserved. -/
theorem canonical_source_bridge_deformation {R δ : ℝ}
    (p q : Point (modelRegion m).boundary R)
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source)
    (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1) ∈ interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1) ∈ interior (c i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame R)
    (tame' : ∀ i, (c i).outer.toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (a false).outer.image, ∀ y ∈ (a true).outer.image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (c false).outer.image, ∀ y ∈ (c true).outer.image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization (modelRegion m).boundary (modelRegion m).boundary)
      (labels : Bool → RoundBall.Boundary (m+1) → ModelBoundary m),
      (∀ i, range (labels i) = (modelRegion m).boundary.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i) =
        (modelRegion m).boundary.inclusion ⁻¹' (c i).outerSource) ∧
      FilledOuterConnection labels δ p (e.point q) :=
  unmarked_filled_bridge_deformation
    (Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))) p q
    (canonicalPresentation m) (canonicalPresentation m) a c apart apart' near near' tame tame'
    pos gap gap'

/-- Lemma 9.4 for two independently glued smooth handle attachments.

Each attachment is given by open face charts with disjoint closed middle
faces and by a smooth hole strictly inside each end. Each has a normalized
matching onto the reference which sends its holes onto the round model
holes, hence a global chart of its punctured attachment onto the model
source. Through the chart, the canonical presentation is the placement of
the attachment in the round ball and each labeled hole boundary is the
frontier of the hole of the presentation with the same label. Any two tame
immersions of the two smooth sources with marked annular ends are joined by
the deformation of `canonical_source_bridge_deformation`. -/
theorem smooth_handle_attachment_deformation (F H F' H' : Bool → E → S)
    (chartF : ∀ i, ∃ U, OpenFaceChartOn (F i) U) (chartH : ∀ i, ∃ U, OpenFaceChartOn (H i) U)
    (chartF' : ∀ i, ∃ U, OpenFaceChartOn (F' i) U) (chartH' : ∀ i, ∃ U, OpenFaceChartOn (H' i) U)
    (apartF : Disjoint (range fun x : RoundBall.Source m => F false x.val)
      (range fun x : RoundBall.Source m => F true x.val))
    (apartF' : Disjoint (range fun x : RoundBall.Source m => F' false x.val)
      (range fun x : RoundBall.Source m => F' true x.val))
    (X X' : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideX' : ∀ i, (X' i).image ⊆ ball (0:V) 1) :
    ∃ (ε δ₀ ε' δ₀' : ℝ)
      (M : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
        (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m))
      (M' : BallMatch (fun i (x : RoundBall.Source m) => F' i x.val) (refMiddle m)
        (fun i (x : RoundBall.Source m) => H' i x.val) (refEnd m))
      (holes : ∀ i, M.C i '' (X i).image = (refModelHole m).image)
      (holes' : ∀ i, M'.C i '' (X' i).image = (refModelHole m).image),
      M.Normalized ε δ₀ ∧ M'.Normalized ε' δ₀' ∧
      (∀ q, (canonicalPresentation m).j.map (materialChart M insideX holes q) =
        M.ballPoint q.val) ∧
      (∀ q, (canonicalPresentation m).j.map (materialChart M' insideX' holes' q) =
        M'.ballPoint q.val) ∧
      (∀ i, (canonicalPresentation m).j.map '' (materialChart M insideX holes ''
        {q | q.val ∈ Attachment.holeBoundary _ _ i (X i)}) =
          frontier ((canonicalPresentation m).hole i).image) ∧
      (∀ i, (canonicalPresentation m).j.map '' (materialChart M' insideX' holes' ''
        {q | q.val ∈ Attachment.holeBoundary _ _ i (X' i)}) =
          frontier ((canonicalPresentation m).hole i).image) ∧
      ∀ (R δ : ℝ) (p q : Point (modelRegion m).boundary R)
        (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f),
        Disjoint (a false).source (a true).source → Disjoint (c false).source (c true).source →
        (∀ i n, (a i).mark (n,1) ∈ interior (a i).source) →
        (∀ i n, (c i).mark (n,1) ∈ interior (c i).source) →
        (∀ i, (a i).outer.toImmersedRegion.IsTame R) →
        (∀ i, (c i).outer.toImmersedRegion.IsTame R) → 0 ≤ δ →
        (∀ x ∈ (a false).outer.image, ∀ y ∈ (a true).outer.image, δ ≤ dist x y) →
        (∀ x ∈ (c false).outer.image, ∀ y ∈ (c true).outer.image, δ ≤ dist x y) →
        ∃ (e : SmoothBoundaryReparametrization (modelRegion m).boundary (modelRegion m).boundary)
          (labels : Bool → RoundBall.Boundary (m+1) → ModelBoundary m),
          (∀ i, range (labels i) = (modelRegion m).boundary.inclusion ⁻¹' (a i).outerSource) ∧
          (∀ i, e.boundary '' range (labels i) =
            (modelRegion m).boundary.inclusion ⁻¹' (c i).outerSource) ∧
          FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨ε,δ₀,M,N,-,holes⟩ := exists_normalized_matching F H chartF chartH apartF X
    (fun _ => refModelHole m) insideX (fun _ => refModelHole_inside)
  obtain ⟨ε',δ₀',M',N',-,holes'⟩ := exists_normalized_matching F' H' chartF' chartH' apartF' X'
    (fun _ => refModelHole m) insideX' (fun _ => refModelHole_inside)
  exact ⟨ε,δ₀,ε',δ₀',M,M',holes,holes',N,N',
    canonicalPresentation_materialChart M insideX holes,
    canonicalPresentation_materialChart M' insideX' holes',
    canonicalPresentation_holeBoundary M insideX holes,
    canonicalPresentation_holeBoundary M' insideX' holes',
    fun R δ p q a c apart apart' near near' tame tame' pos gap gap' =>
      canonical_source_bridge_deformation p q a c apart apart' near near' tame tame' pos gap gap'⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.canonicalPresentation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.materialChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.materialChart_independent_of_matching,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.canonical_source_bridge_deformation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.smooth_handle_attachment_deformation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
