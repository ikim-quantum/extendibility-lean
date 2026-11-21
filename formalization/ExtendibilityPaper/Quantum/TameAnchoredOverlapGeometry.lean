import ExtendibilityPaper.Quantum.TameAnchoredChannel
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredChoice

/-! Local compatibility of two independently constructed anchor charts.
Every overlap point has one open neighborhood on whose whole square the
actual source embeddings agree, including their source-sheet coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p p' : Point b R} {hr : 0 < r} {hw : 8*r < R}

theorem exists_open_embedding_overlap (a : Anchor p hr hw) (a' : Anchor p' hr hw)
    (x : Point b R) (hx : x ∈ a.domain ∩ a'.domain) :
    ∃ V : Set (Point b R), IsOpen V ∧ x ∈ V ∧
      ∃ (hVa : V ⊆ a.domain) (hVa' : V ⊆ a'.domain),
        ∀ q s : V,
          (a.embedding (H := H) ⟨q.val,hVa q.property⟩ ⟨s.val,hVa s.property⟩).map =
            (a'.embedding (H := H) ⟨q.val,hVa' q.property⟩ ⟨s.val,hVa' s.property⟩).map := by
  let W := a.domain ∩ a'.domain
  have hW : IsOpen W := a.isOpen_domain.inter a'.isOpen_domain
  let ja : W → a.domain := fun q => ⟨q.val,q.property.1⟩
  let jb : W → a'.domain := fun q => ⟨q.val,q.property.2⟩
  have hja : Continuous ja := continuous_subtype_val.subtype_mk _
  have hjb : Continuous jb := continuous_subtype_val.subtype_mk _
  let E : W → Completion b (4*r) → Completion b (8*r) := fun q => a.map (ja q)
  have hE : Continuous (fun qz : W × Completion b (4*r) => E qz.1 qz.2) :=
    a.continuous_map.comp ((hja.comp continuous_fst).prodMk continuous_snd)
  have hcover (q : W) : range (inclusion (b := b) (by linarith : 7*r/2 ≤ 8*r)) ⊆ range (E q) :=
    a.cover (ja q)
  have hheight (q : W) (z : Completion b (4*r)) : |(E q z).val.2-z.val.2| < r/4 :=
    a.height (ja q) z
  have hinj (q : W) : Function.Injective (E q) := (a.closed_map (ja q)).injective
  let D : W → W → Completion b (3*r) → Completion b (4*r) :=
    fun q s => anchoredTransition a'.map hr a'.cover a'.height (jb q) (jb s)
  have hD : Continuous (fun qsz : (W × W) × Completion b (3*r) => D qsz.1.1 qsz.1.2 qsz.2) :=
    (continuous_anchoredTransition a'.map hr a'.cover a'.height a'.continuous_map
      (fun q => (a'.closed_map q).injective)).comp
      (((hjb.comp (continuous_fst.comp continuous_fst)).prodMk
        (hjb.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
  have hDphysical (q s : W) (z : Completion b (3*r)) :
      q.val.completedMap (4*r) (D q s z) = s.val.completedMap (3*r) z :=
    anchoredTransition_physical a'.map hr a'.cover a'.height p' Subtype.val
      a'.physical (jb q) (jb s) z
  let xW : W := ⟨x,hx⟩
  have hDbase (z : Completion b (3*r)) : D xW xW z = inclusion (by linarith) z :=
    anchoredTransition_diagonal a'.map hr a'.cover a'.height
      (fun q => (a'.closed_map q).injective) (jb xW) z
  obtain ⟨B,hB,hxB,heq⟩ := exists_open_eq_anchoredTransition p Subtype.val E hr hw
    hcover hheight hE hinj (fun q z => a.physical (ja q) z) D hD hDphysical xW hDbase
  let V : Set (Point b R) := Subtype.val '' B
  have hVW : V ⊆ W := by rintro q ⟨qW,_,rfl⟩; exact qW.property
  refine ⟨V,hW.isOpenEmbedding_subtypeVal.isOpenMap _ hB,⟨xW,hxB,rfl⟩,
    fun q hq => (hVW hq).1,fun q hq => (hVW hq).2,?_⟩
  intro q s
  obtain ⟨qW,hqW,hqeq⟩ := q.property
  obtain ⟨sW,hsW,hseq⟩ := s.property
  have hq : qW = (⟨q.val,hVW q.property⟩ : W) := Subtype.ext hqeq
  have hs : sW = (⟨s.val,hVW s.property⟩ : W) := Subtype.ext hseq
  subst qW
  subst sW
  funext z
  have h := congrFun (heq ⟨q.val,hVW q.property⟩ hqW ⟨s.val,hVW s.property⟩ hsW) z
  exact congrArg (inclusion (b := b) (by linarith : 4*r ≤ 8*r)) h.symm

end ExtendibilityPaper.TameAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_embedding_overlap do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in actual anchor-chart overlap geometry"
