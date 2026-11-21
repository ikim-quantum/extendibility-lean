import ExtendibilityPaper.Quantum.TameSelectedAnchorExistence
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredChoice

/-! Local overlap compatibility for the actual selected anchors.
All maps remain the original anchored transitions. The parameter neighborhood
is open in the relative stationary class, with no exterior witness premise.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar

universe u v w uX
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ} {K : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p p' : Point b R} {hr : 0 < r} {hw : 8*r < R}

/-- Pull back two selected anchors along any continuous parameter map.
On a neighborhood of every overlap point their actual source embeddings
agree for every ordered pair of parameters. -/
theorem exists_open_embedding_overlap_preimage
    (a : Anchor p K hr hw) (a' : Anchor p' K hr hw)
    {X : Type uX} [TopologicalSpace X] (f : X → Point b R) (hf : Continuous f)
    (ha : IsOpen (f ⁻¹' a.domain)) (ha' : IsOpen (f ⁻¹' a'.domain))
    (x : X) (hx : f x ∈ a.domain ∩ a'.domain) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ (hVa : V ⊆ f ⁻¹' a.domain) (hVa' : V ⊆ f ⁻¹' a'.domain),
        ∀ q s : V,
          (a.embedding (H:=H) ⟨f q.val,hVa q.property⟩ ⟨f s.val,hVa s.property⟩).map =
            (a'.embedding (H:=H) ⟨f q.val,hVa' q.property⟩ ⟨f s.val,hVa' s.property⟩).map := by
  let W : Set X := (f ⁻¹' a.domain) ∩ (f ⁻¹' a'.domain)
  have hW : IsOpen W := ha.inter ha'
  let ja : W → a.domain := fun q => ⟨f q.val,q.property.1⟩
  let jb : W → a'.domain := fun q => ⟨f q.val,q.property.2⟩
  have hja : Continuous ja := (hf.comp continuous_subtype_val).subtype_mk _
  have hjb : Continuous jb := (hf.comp continuous_subtype_val).subtype_mk _
  let E : W → Completion b (4*r) → Completion b (8*r) := fun q => a.map (ja q)
  have hE : Continuous (fun qz : W × Completion b (4*r) => E qz.1 qz.2) :=
    a.continuous_map.comp ((hja.comp continuous_fst).prodMk continuous_snd)
  have hcover (q : W) :
      range (inclusion (b:=b) (by linarith : 7*r/2 ≤ 8*r)) ⊆ range (E q) := a.cover (ja q)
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
      (f q.val).completedMap (4*r) (D q s z) = (f s.val).completedMap (3*r) z :=
    anchoredTransition_physical a'.map hr a'.cover a'.height p' Subtype.val
      a'.physical (jb q) (jb s) z
  let xW : W := ⟨x,hx⟩
  have hDbase (z : Completion b (3*r)) : D xW xW z = inclusion (by linarith) z :=
    anchoredTransition_diagonal a'.map hr a'.cover a'.height
      (fun q => (a'.closed_map q).injective) (jb xW) z
  obtain ⟨B,hB,hxB,heq⟩ := exists_open_eq_anchoredTransition p (fun q : W => f q.val) E hr hw
    hcover hheight hE hinj (fun q z => a.physical (ja q) z) D hD hDphysical xW hDbase
  let V : Set X := Subtype.val '' B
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
  exact congrArg (inclusion (b:=b) (by linarith : 4*r ≤ 8*r)) h.symm

/-- Selected chart overlap is open in the fixed stationary parameter class.
The conclusion concerns literal source embeddings, including source sheets. -/
theorem exists_open_embedding_overlap
    (a : Anchor p K hr hw) (a' : Anchor p' K hr hw) (f : Point b R)
    (hp : p ∈ stationaryRegion f K) (hp' : p' ∈ stationaryRegion f K)
    (x : stationaryRegion f K) (hx : x.val ∈ a.domain ∩ a'.domain) :
    ∃ V : Set (stationaryRegion f K), IsOpen V ∧ x ∈ V ∧
      ∃ (hVa : V ⊆ Subtype.val ⁻¹' a.domain) (hVa' : V ⊆ Subtype.val ⁻¹' a'.domain),
        ∀ q s : V,
          (a.embedding (H:=H) ⟨q.val.val,hVa q.property⟩ ⟨s.val.val,hVa s.property⟩).map =
            (a'.embedding (H:=H) ⟨q.val.val,hVa' q.property⟩ ⟨s.val.val,hVa' s.property⟩).map :=
  a.exists_open_embedding_overlap_preimage a' Subtype.val continuous_subtype_val
    (a.isOpen_preimage_stationaryRegion f hp) (a'.isOpen_preimage_stationaryRegion f hp') x hx

end ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_embedding_overlap_preimage,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_embedding_overlap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
