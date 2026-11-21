import ExtendibilityPaper.SectionNine.BridgeAttachmentOrdinarySeam
import ExtendibilityPaper.SectionNine.BridgeAttachmentOrdinaryDisk

/-! The ordinary charts of the three-disk attachment cover it away from the
rims, and the glued homeomorphism of a punctured matching in them.

The seam chart of a face overlaps the middle patch in its levels `t < 0` and
the patch of its end in its levels `t > 0`. On these overlaps the change of
coordinates from the seam chart to a patch is the collar map `innerCollar F`
or `outerCollar H`, and the change back is `innerPoint F` or `outerPoint H`.

Every point of the attachment lies in the middle patch, in the patch of an
end, in a seam chart, or on a rim. The rims are the images of the unit
spheres of the face parameters.

For two arbitrary closed attaching diagrams with arbitrary holes, the
ball-preserving matching of `punctured_attachment_homeomorph_of_open_charts`
has seam data of its own depth `δ` at every face of the source and of the
target, built from the same open face charts. The sources of the seam charts
lie in the punctured attachments, and in the seam charts the glued
homeomorphism is the linear isometry `seamTurn (M.O i)`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open LocalRim

namespace Ordinary

variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

section Overlap
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {i : Bool}

/-- A point of the collar of the middle disk which is on no face is strictly
inside the ball. -/
theorem norm_lt_of_free (D : SeamData f h i) {v : RoundBall.Source (m+1)}
    (hc : v ∈ faceCollar D.F D.δ) (hv : v ∈ middleFree f) : ‖v.val‖ < 1 := by
  obtain ⟨hx,back⟩ := faceCollar_spec D.F D.δ_le D.subF hc
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.property) fun unit => ?_
  rw [unit,one_smul] at back
  exact hv i ⟨label D.F v.val,mem_closedBall_zero_iff.mpr hx.le⟩
    (Subtype.ext (back.symm.trans (congrArg Subtype.val
      (D.faceF ⟨label D.F v.val,mem_closedBall_zero_iff.mpr hx.le⟩))))

/-- A point of the collar of end `i` which is not on its face is strictly
inside the ball. -/
theorem norm_lt_of_tipFree (D : SeamData f h i) {v : RoundBall.Source (m+1)}
    (hc : v ∈ faceCollar D.H D.δ) (hv : v ∈ tipFree h i) : ‖v.val‖ < 1 := by
  obtain ⟨hx,back⟩ := faceCollar_spec D.H D.δ_le D.subH hc
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.property) fun unit => ?_
  rw [unit,one_smul] at back
  exact hv ⟨label D.H v.val,mem_closedBall_zero_iff.mpr hx.le⟩
    (Subtype.ext (back.symm.trans (congrArg Subtype.val
      (D.faceH ⟨label D.H v.val,mem_closedBall_zero_iff.mpr hx.le⟩))))

/-- On the overlap of a seam chart with the middle patch the level is
negative, and the seam coordinates are `innerPoint` of the patch
coordinates. -/
theorem seamChart_of_middlePatch (D : SeamData f h i) (cf : ∀ j, Continuous (f j))
    {q : Attachment f h} (hs : q ∈ D.seamChart.source)
    (hm : q ∈ (middlePatch f h cf).source) :
    D.seamChart q = innerPoint D.F (middlePatch f h cf q) ∧ (D.seamChart q).1 < 0 := by
  obtain ⟨v,hv,rfl,val⟩ := exists_of_mem_middlePatch cf hm
  have hc : v ∈ faceCollar D.F D.δ := hs
  have eq : D.seamChart (Quot.mk _ (Sum.inl v)) = innerPoint D.F v :=
    D.toFun_mk (a := Sum.inl v) hc
  rw [eq,val]
  exact ⟨rfl,sub_neg.mpr (norm_lt_of_free D hc hv)⟩

/-- On the overlap of a seam chart with the patch of its end the level is
positive, and the seam coordinates are `outerPoint` of the patch
coordinates. -/
theorem seamChart_of_tipPatch (D : SeamData f h i) (ch : Continuous (h i))
    {q : Attachment f h} (hs : q ∈ D.seamChart.source)
    (ht : q ∈ (tipPatch f h i ch).source) :
    D.seamChart q = outerPoint D.H (tipPatch f h i ch q) ∧ 0 < (D.seamChart q).1 := by
  obtain ⟨v,hv,rfl,val⟩ := exists_of_mem_tipPatch i ch ht
  have hc : v ∈ faceCollar D.H D.δ := (show Sum.inr (i,v) ∈ D.pre from hs).2
  have eq : D.seamChart (Quot.mk _ (Sum.inr (i,v))) = outerPoint D.H v :=
    D.toFun_mk (a := Sum.inr (i,v)) ⟨rfl,hc⟩
  rw [eq,val]
  exact ⟨rfl,sub_pos.mpr (norm_lt_of_tipFree D hc hv)⟩

/-- The negative levels of a seam chart lie in the middle patch, which reads
them through the collar map of the middle face chart. -/
theorem middlePatch_of_seamChart (D : SeamData f h i) (cf : ∀ j, Continuous (f j)) {p : P}
    (hp : p ∈ D.seamChart.target) (neg : p.1 < 0) :
    D.seamChart.symm p ∈ (middlePatch f h cf).source ∧
      (middlePatch f h cf (D.seamChart.symm p)).val = innerCollar D.F p := by
  obtain ⟨hv,-,-⟩ := innerCollar_spec D.F D.δ_le D.subF hp.1 neg.le hp.2.2
  have small : ‖innerCollar D.F p‖ < 1 := by
    rw [norm_innerCollar D.F (by linarith [hp.1,D.δ_le])]
    linarith
  have at_v := middlePatch_middle (h := h) cf
    (v := ⟨innerCollar D.F p,hv⟩) (mem_middleFree_of_norm_lt f small)
  rw [D.seamChart_symm,D.seamPoint_of_le neg.le]
  exact ⟨at_v.1,congrArg Subtype.val at_v.2⟩

/-- The positive levels of a seam chart lie in the patch of its end, which
reads them through the collar map of the end face chart. -/
theorem tipPatch_of_seamChart (D : SeamData f h i) (ch : Continuous (h i)) {p : P}
    (hp : p ∈ D.seamChart.target) (pos : 0 < p.1) :
    D.seamChart.symm p ∈ (tipPatch f h i ch).source ∧
      (tipPatch f h i ch (D.seamChart.symm p)).val = outerCollar D.H p := by
  obtain ⟨hv,-,-⟩ := outerCollar_spec D.H D.δ_le D.subH pos.le hp.2.1 hp.2.2
  have small : ‖outerCollar D.H p‖ < 1 := by
    rw [norm_outerCollar D.H (by linarith [hp.2.1,D.δ_le])]
    linarith
  have at_v := tipPatch_tip (f := f) i ch
    (v := ⟨outerCollar D.H p,hv⟩) (mem_tipFree_of_norm_lt h i small)
  rw [D.seamChart_symm,D.seamPoint_of_gt (not_le.mpr pos)]
  exact ⟨at_v.1,congrArg Subtype.val at_v.2⟩

end Overlap

/-! ### The cover away from the rims -/

/-- Every point of the attachment lies in the middle patch, in the patch of
an end, in the seam chart of a face, or on the rim of a face. -/
theorem ordinary_cover {f h : Bool → RoundBall.Source m → S} (D : ∀ i, SeamData f h i)
    (cf : ∀ j, Continuous (f j)) (ch : ∀ j, Continuous (h j)) (q : Attachment f h) :
    q ∈ (middlePatch f h cf).source ∨ (∃ i, q ∈ (tipPatch f h i (ch i)).source) ∨
      (∃ i, q ∈ (D i).seamChart.source) ∨
      ∃ i, ∃ x : RoundBall.Source m, ‖x.val‖ = 1 ∧ q = Attachment.middle f h (f i x).val := by
  have face (j : Bool) (x : RoundBall.Source m) :
      Quot.mk (Seam f h) (Sum.inl (RoundBall.boundaryInclusion (m+1) (f j x))) ∈
          (D j).seamChart.source ∨
        (‖x.val‖ = 1 ∧ Quot.mk (Seam f h) (Sum.inl (RoundBall.boundaryInclusion (m+1) (f j x))) =
          Attachment.middle f h (f j x).val) := by
    by_cases hx : ‖x.val‖ < 1
    · exact Or.inl (((D j).seam_face x).1.mpr hx)
    · exact Or.inr ⟨le_antisymm (mem_closedBall_zero_iff.mp x.property) (not_lt.mp hx),
        (middle_eq_mk f h (sphere_subset_closedBall (f j x).property)).symm⟩
  refine Quot.inductionOn q fun a => ?_
  rcases a with v | ⟨j,v⟩
  · by_cases hv : v ∈ middleFree f
    · exact Or.inl hv
    · have on_face : ∃ j x, v = RoundBall.boundaryInclusion (m+1) (f j x) := by
        by_contra no
        exact hv fun j x eq => no ⟨j,x,eq⟩
      obtain ⟨j,x,rfl⟩ := on_face
      rcases face j x with hs | ⟨hx,eq⟩
      · exact Or.inr (Or.inr (Or.inl ⟨j,hs⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j,x,hx,eq⟩))
  · by_cases hv : v ∈ tipFree h j
    · exact Or.inr (Or.inl ⟨j,⟨rfl,hv⟩⟩)
    · have on_face : ∃ x, v = RoundBall.boundaryInclusion (m+1) (h j x) := by
        by_contra no
        exact hv fun x eq => no ⟨x,eq⟩
      obtain ⟨x,rfl⟩ := on_face
      have glue : Quot.mk (Seam f h) (Sum.inr (j,RoundBall.boundaryInclusion (m+1) (h j x))) =
          Quot.mk (Seam f h) (Sum.inl (RoundBall.boundaryInclusion (m+1) (f j x))) :=
        (Quot.sound (Seam.glue j x)).symm
      rw [glue]
      rcases face j x with hs | ⟨hx,eq⟩
      · exact Or.inr (Or.inr (Or.inl ⟨j,hs⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j,x,hx,eq⟩))

/-! ### Seam data of a matching in prescribed open face charts -/

theorem disjoint_faces {f : Bool → RoundBall.Source m → S}
    (apart : Disjoint (range (f false)) (range (f true))) (i : Bool) :
    Disjoint (range (f i)) (range (f (!i))) := by
  cases i
  · exact apart
  · exact apart.symm

/-- Seam data of a prescribed depth from prescribed charts. -/
def SeamData.ofCharts {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    (cF cH : Bool → OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)))
    (srcF : ∀ i, closedBall (0:Ambient m) 1 ⊆ (cF i).source)
    (srcH : ∀ i, closedBall (0:Ambient m) 1 ⊆ (cH i).source)
    (extF : ∀ i (x : RoundBall.Source m), cF i x.val = f i x)
    (extH : ∀ i (x : RoundBall.Source m), cH i x.val = h i x)
    (apart : Disjoint (range (f false)) (range (f true)))
    {δ : ℝ} (pos : 0 < δ) (le : δ ≤ 1) (i : Bool) : SeamData f h i where
  F := cF i
  H := cH i
  δ := δ
  δ_pos := pos
  δ_le := le
  sourceF := srcF i
  sourceH := srcH i
  faceF := extF i
  faceH := extH i
  apart := disjoint_faces apart i

/-- A map of attachments which is the turn of the face parameter on the
collars of prescribed charts of all four families, at levels up to `δ`, is
the linear isometry `seamTurn (O i)` in the seam charts of depth `δ` built
from those charts. The hypothesis is the last conclusion of
`punctured_attachment_homeomorph_of_open_charts`. -/
theorem seam_charts_of_open_charts {f g h k : Bool → RoundBall.Source m → S}
    (cF cG cH cK : Bool → OpenPartialHomeomorph E S)
    (srcF : ∀ i, closedBall (0:E) 1 ⊆ (cF i).source)
    (srcG : ∀ i, closedBall (0:E) 1 ⊆ (cG i).source)
    (srcH : ∀ i, closedBall (0:E) 1 ⊆ (cH i).source)
    (srcK : ∀ i, closedBall (0:E) 1 ⊆ (cK i).source)
    (extF : ∀ i (x : RoundBall.Source m), cF i x.val = f i x)
    (extG : ∀ i (x : RoundBall.Source m), cG i x.val = g i x)
    (extH : ∀ i (x : RoundBall.Source m), cH i x.val = h i x)
    (extK : ∀ i (x : RoundBall.Source m), cK i x.val = k i x)
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true)))
    {ε δ : ℝ} (hε : 0 ≤ ε) (pos : 0 < δ) (le : δ ≤ 1) (O : Bool → E ≃ₗᵢ[ℝ] E)
    {Φ : Attachment f h → Attachment g k}
    (germ : ∀ i (p : P), p.2 ∈ closedBall (0:E) (1+ε) →
      (-δ ≤ p.1 → p.1 ≤ 0 → Φ (Attachment.middle f h (innerCollar (cF i) p)) =
        Attachment.middle g k (innerCollar (cG i) (seamTurn (O i) p))) ∧
      (0 ≤ p.1 → p.1 ≤ δ → Φ (Attachment.tip f h i (outerCollar (cH i) p)) =
        Attachment.tip g k i (outerCollar (cK i) (seamTurn (O i) p)))) (i : Bool) :
    (∀ p ∈ (SeamData.ofCharts cF cH srcF srcH extF extH apartf pos le i).seamChart.target,
      seamTurn (O i) p ∈
          (SeamData.ofCharts cG cK srcG srcK extG extK apartg pos le i).seamChart.target ∧
        Φ ((SeamData.ofCharts cF cH srcF srcH extF extH apartf pos le i).seamChart.symm p) =
          (SeamData.ofCharts cG cK srcG srcK extG extK apartg pos le i).seamChart.symm
            (seamTurn (O i) p)) ∧
    (∀ q ∈ (SeamData.ofCharts cF cH srcF srcH extF extH apartf pos le i).seamChart.source,
      Φ q ∈ (SeamData.ofCharts cG cK srcG srcK extG extK apartg pos le i).seamChart.source ∧
        (SeamData.ofCharts cG cK srcG srcK extG extK apartg pos le i).seamChart (Φ q) =
          seamTurn (O i)
            ((SeamData.ofCharts cF cH srcF srcH extF extH apartf pos le i).seamChart q)) :=
  seamChart_turn (SeamData.ofCharts cF cH srcF srcH extF extH apartf pos le i)
    (SeamData.ofCharts cG cK srcG srcK extG extK apartg pos le i) rfl (O i) hε (germ i)

/-- Two arbitrary closed attaching diagrams, with no relative framing
condition, and an arbitrary smooth hole strictly inside each of the four
ends. There are a ball-preserving matching `M` and seam data `D i`, `D' i`
at every face of the source and of the target such that:

* each end map of `M` sends its source hole onto its target hole and the
  glued homeomorphism `M.homeomorph` maps the punctured source onto the
  punctured target;
* the sources of all seam charts lie in the punctured attachments;
* in the seam charts `M.homeomorph` is the linear isometry
  `(t,x) ↦ (t,M.O i x)`, on both sheets of each seam and on the open face.

The disk patches and the cover need no matching: see `middlePatch_natural`,
`tipPatch_natural` and `ordinary_cover`. -/
theorem punctured_attachment_ordinary_charts [NeZero m]
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true)))
    (X Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ (M : BallMatch f g h k) (D : ∀ i, SeamData f h i) (D' : ∀ i, SeamData g k i),
      (∀ x, ‖M.A x‖ = ‖x‖) ∧
      (∀ i, M.C i '' (X i).image = (Y i).image) ∧
      M.homeomorph '' Attachment.punctured f h X = Attachment.punctured g k Y ∧
      (∀ i, OpenFaceChartOn (D i).F (D i).F.source ∧ OpenFaceChartOn (D i).H (D i).H.source ∧
        OpenFaceChartOn (D' i).F (D' i).F.source ∧
        OpenFaceChartOn (D' i).H (D' i).H.source) ∧
      (∀ i, (D i).seamChart.source ⊆ Attachment.punctured f h X ∧
        (D' i).seamChart.source ⊆ Attachment.punctured g k Y) ∧
      ∀ i,
        (∀ p ∈ (D i).seamChart.target, seamTurn (M.O i) p ∈ (D' i).seamChart.target ∧
          M.homeomorph ((D i).seamChart.symm p) = (D' i).seamChart.symm (seamTurn (M.O i) p)) ∧
        (∀ q ∈ (D i).seamChart.source, M.homeomorph q ∈ (D' i).seamChart.source ∧
          (D' i).seamChart (M.homeomorph q) = seamTurn (M.O i) ((D i).seamChart q)) := by
  choose cF hcF extF using fun i =>
    exists_open_face_homeomorph (f i) (smooth f (by simp) i) (inj f (by simp) i)
      (reg f (by simp) i)
  choose cG hcG extG using fun i =>
    exists_open_face_homeomorph (g i) (smooth g (by simp) i) (inj g (by simp) i)
      (reg g (by simp) i)
  choose cH hcH extH using fun i =>
    exists_open_face_homeomorph (h i) (smooth h (by simp) i) (inj h (by simp) i)
      (reg h (by simp) i)
  choose cK hcK extK using fun i =>
    exists_open_face_homeomorph (k i) (smooth k (by simp) i) (inj k (by simp) i)
      (reg k (by simp) i)
  have ext : ∀ i (x : RoundBall.Source m), (cF i : E → S) x.val = f i x ∧
      (cG i : E → S) x.val = g i x ∧ (cH i : E → S) x.val = h i x ∧
      (cK i : E → S) x.val = k i x :=
    fun i x => ⟨extF i x,extG i x,extH i x,extK i x⟩
  have charts : ∀ u ∈ [fun i => (cF i : E → S),fun i => (cG i : E → S),
      fun i => (cH i : E → S),fun i => (cK i : E → S)], ∀ i, ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨_,hcF i⟩
    · exact ⟨_,hcG i⟩
    · exact ⟨_,hcH i⟩
    · exact ⟨_,hcK i⟩
  obtain ⟨ε,δ,M,hε,hδ,hq,normA,inside,holes,punct,-,-,-,-,-,sheets⟩ :=
    punctured_attachment_homeomorph_of_open_charts f g h k (fun i => (cF i : E → S))
      (fun i => (cG i : E → S)) (fun i => (cH i : E → S)) (fun i => (cK i : E → S))
      ext charts apartf apartg X Y insideX insideY
  have le : δ ≤ 1 := by linarith
  refine ⟨M,
    SeamData.ofCharts cF cH (fun i => (hcF i).disk) (fun i => (hcH i).disk) extF extH apartf hδ le,
    SeamData.ofCharts cG cK (fun i => (hcG i).disk) (fun i => (hcK i).disk) extG extK apartg hδ le,
    normA,holes,punct,fun i => ⟨hcF i,hcH i,hcG i,hcK i⟩,?_,?_⟩
  · exact fun i => ⟨SeamData.source_subset_punctured _ (fun j => (inside j).1),
      SeamData.source_subset_punctured _ (fun j => (inside j).2)⟩
  · exact fun i => seam_charts_of_open_charts cF cG cH cK (fun i => (hcF i).disk)
      (fun i => (hcG i).disk) (fun i => (hcH i).disk) (fun i => (hcK i).disk) extF extG extH extK
      apartf apartg hε.le hδ le M.O sheets i

end Ordinary

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seamChart_of_middlePatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seamChart_of_tipPatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.middlePatch_of_seamChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.tipPatch_of_seamChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.ordinary_cover,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seam_charts_of_open_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.punctured_attachment_ordinary_charts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.ordinary_cover
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.punctured_attachment_ordinary_charts
