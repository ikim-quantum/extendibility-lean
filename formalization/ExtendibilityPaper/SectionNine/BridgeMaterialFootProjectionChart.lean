import ExtendibilityPaper.SectionNine.BridgeMaterialFootProjection
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The foot map is a local diffeomorphism at each contact point.

Read in a graph chart `g` of the boundary of the bridge at a boundary point
`n` on the inner sphere, the foot map is `y ↦ g.offsetMap (y,H y)` with
`H = rimHeight ∘ g.map`. The height is smooth near the base point, vanishes
there and is nonpositive, so its differential vanishes there. The
differential of the offset map at depth zero is the normal frame. Hence the
differential of the foot map at the contact point is the inclusion of the
normal hyperplane, which is the differential of the boundary of the bridge.

Composing with the orthogonal projection onto the hyperplane gives a map of
the hyperplane with differential the identity. By the inverse function
theorem the foot map has a left inverse, the local inverse of that map
after the projection, which is smooth at the contact point as a map of the
ambient space. The differential of the foot map is injective at every point
near the contact point, not only at the contact point, because invertible
maps are open.

With `RimNormalForm.rimFoot_image`, the foot map is a local diffeomorphism
of a neighborhood of each contact point onto an open subset of the inner
sphere. -/

noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

omit [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M] in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- At a boundary point on the inner sphere, the foot map in a graph chart
has the inclusion of the normal hyperplane as its differential. Near the
point it is smooth with injective differential, and it has a left inverse
which is smooth at the contact point as a map of the ambient space. -/
theorem rimFoot_chart_local_diffeomorphism {A : Set M} {G : SmoothDiskEmbedding d}
    {U : Set N} {ε : ℝ} (X : RimNormalForm p A G U ε)
    (smoothU : ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) U)
    {n : N} (hn : n ∈ U) (zero : rimHeight p G n = 0) {r : ℝ} (hr : 0 < r)
    (g : p.f.LocalBoundaryGraph p.normal n r) :
    HasFDerivAt (fun y : normalHyperplane (p.normal.map n) => rimFoot p G (g.map y))
      (normalHyperplane (p.normal.map n)).subtypeL (p.f.projectedBoundary p.normal n n) ∧
    (∀ᶠ y in 𝓝 (p.f.projectedBoundary p.normal n n),
      ContDiffAt ℝ ∞ (fun y : normalHyperplane (p.normal.map n) => rimFoot p G (g.map y)) y ∧
      Injective (fderiv ℝ
        (fun y : normalHyperplane (p.normal.map n) => rimFoot p G (g.map y)) y)) ∧
    ∃ L : Ambient d → normalHyperplane (p.normal.map n),
      ContDiffAt ℝ ∞ L (p.f.map (b.inclusion n)) ∧
      ∀ᶠ y in 𝓝 (p.f.projectedBoundary p.normal n n), L (rimFoot p G (g.map y)) = y := by
  let v := p.f.projectedBoundary p.normal n n
  have vB : v ∈ ball v r := mem_ball_self hr
  have base : g.map v = n := g.basepoint
  let B' : Set (normalHyperplane (p.normal.map n)) := ball v r ∩ g.map ⁻¹' U
  have openB' : IsOpen B' := g.smooth.continuousOn.isOpen_inter_preimage isOpen_ball X.isOpen
  have vB' : v ∈ B' := ⟨vB,by rw [mem_preimage,base]; exact hn⟩
  have nearB' : ∀ᶠ y in 𝓝 v, y ∈ B' := openB'.mem_nhds vB'
  let H : normalHyperplane (p.normal.map n) → ℝ := fun y => rimHeight p G (g.map y)
  have smoothH (y : normalHyperplane (p.normal.map n)) (hy : y ∈ B') : ContDiffAt ℝ ∞ H y := by
    have a : ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) (g.map y) :=
      smoothU.contMDiffAt (X.isOpen.mem_nhds hy.2)
    have c : ContMDiffAt 𝓘(ℝ,normalHyperplane (p.normal.map n)) (𝓡 (d-1)) ∞ g.map y :=
      g.smooth.contMDiffAt (isOpen_ball.mem_nhds hy.1)
    exact contMDiffAt_iff_contDiffAt.mp (a.comp y c)
  let Fg : normalHyperplane (p.normal.map n) → Ambient d := fun y => rimFoot p G (g.map y)
  have smoothF (y : normalHyperplane (p.normal.map n)) (hy : y ∈ B') : ContDiffAt ℝ ∞ Fg y := by
    have off : ContDiffAt ℝ ∞ g.offsetMap (y,H y) :=
      (g.offsetMap_contDiffOn univ (y,H y) ⟨hy.1,mem_univ _⟩).contDiffAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hy.1,mem_univ _⟩)
    exact ContDiffAt.comp (g := g.offsetMap)
      (f := fun y : normalHyperplane (p.normal.map n) => (y,H y)) y off
      (contDiffAt_id.prodMk (smoothH y hy))
  have H0 : H v = 0 := by
    change rimHeight p G (g.map v) = 0
    rw [base]
    exact zero
  have locMax : IsLocalMax H v := by
    filter_upwards [nearB'] with y hy
    rw [H0]
    exact X.nonpos _ hy.2
  have dH : HasFDerivAt H (0 : normalHyperplane (p.normal.map n) →L[ℝ] ℝ) v := by
    have diff := ((smoothH v vB').differentiableAt (by simp)).hasFDerivAt
    rwa [locMax.fderiv_eq_zero] at diff
  have pair : HasFDerivAt (fun y : normalHyperplane (p.normal.map n) => (y,H y))
      ((ContinuousLinearMap.id ℝ (normalHyperplane (p.normal.map n))).prod 0) v :=
    (hasFDerivAt_id v).prodMk dH
  have frame : HasFDerivAt g.offsetMap
      (normalFrame _ (p.normal.norm_one n)).toContinuousLinearMap (v,H v) := by
    rw [H0]
    exact hasFDerivAt_rim_frame p hr g
  have dF₀ : HasFDerivAt
      (g.offsetMap ∘ fun y : normalHyperplane (p.normal.map n) => (y,H y))
      ((normalFrame _ (p.normal.norm_one n)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (normalHyperplane (p.normal.map n))).prod 0)) v :=
    frame.comp v pair
  have same : (normalFrame _ (p.normal.norm_one n)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (normalHyperplane (p.normal.map n))).prod 0) =
      (normalHyperplane (p.normal.map n)).subtypeL := by
    refine ContinuousLinearMap.ext fun w => ?_
    change (w : Ambient d) + (0:ℝ) • p.normal.map n = w
    rw [zero_smul,add_zero]
  have dF : HasFDerivAt Fg (normalHyperplane (p.normal.map n)).subtypeL v := by
    have moved : HasFDerivAt
        (g.offsetMap ∘ fun y : normalHyperplane (p.normal.map n) => (y,H y))
        (normalHyperplane (p.normal.map n)).subtypeL v := by
      rw [←same]
      exact dF₀
    exact moved
  -- The orthogonal projection onto the hyperplane.
  let Pr : Ambient d →L[ℝ] normalHyperplane (p.normal.map n) :=
    projectionToHyperplane (p.normal.map n) (p.normal.norm_one n)
  have fixed (w : normalHyperplane (p.normal.map n)) : Pr (w : Ambient d) = w := by
    have e := congrArg Prod.fst
      ((normalFrame (p.normal.map n) (p.normal.norm_one n)).symm_apply_apply (w,(0:ℝ)))
    have val : normalFrame (p.normal.map n) (p.normal.norm_one n) (w,(0:ℝ)) =
        (w : Ambient d) := by
      rw [normalFrame_apply,zero_smul,add_zero]
    rw [val] at e
    exact e
  let Q : normalHyperplane (p.normal.map n) → normalHyperplane (p.normal.map n) :=
    fun y => Pr (Fg y)
  have smoothQ (y : normalHyperplane (p.normal.map n)) (hy : y ∈ B') : ContDiffAt ℝ ∞ Q y :=
    ContDiffAt.comp (g := Pr) (f := Fg) y Pr.contDiff.contDiffAt (smoothF y hy)
  have dQ : HasFDerivAt Q ((ContinuousLinearEquiv.refl ℝ (normalHyperplane (p.normal.map n)) :
      normalHyperplane (p.normal.map n) ≃L[ℝ] normalHyperplane (p.normal.map n)) :
      normalHyperplane (p.normal.map n) →L[ℝ] normalHyperplane (p.normal.map n)) v := by
    have comp : HasFDerivAt Q (Pr.comp (normalHyperplane (p.normal.map n)).subtypeL) v :=
      Pr.hasFDerivAt.comp v dF
    have eq : Pr.comp (normalHyperplane (p.normal.map n)).subtypeL =
        ((ContinuousLinearEquiv.refl ℝ (normalHyperplane (p.normal.map n)) :
          normalHyperplane (p.normal.map n) ≃L[ℝ] normalHyperplane (p.normal.map n)) :
          normalHyperplane (p.normal.map n) →L[ℝ] normalHyperplane (p.normal.map n)) :=
      ContinuousLinearMap.ext fun w => fixed w
    rw [←eq]
    exact comp
  have one_le : ((0:WithTop ℕ∞) + 1) ≤ ∞ := by
    rw [zero_add]
    exact WithTop.coe_le_coe.mpr le_top
  have contFd : ContinuousAt (fderiv ℝ Q) v :=
    ((smoothQ v vB').fderiv_right (m := 0) one_le).continuousAt
  have invNear : ∀ᶠ y in 𝓝 v, fderiv ℝ Q y ∈ range ((↑) :
      (normalHyperplane (p.normal.map n) ≃L[ℝ] normalHyperplane (p.normal.map n)) →
        normalHyperplane (p.normal.map n) →L[ℝ] normalHyperplane (p.normal.map n)) :=
    contFd.eventually (by
      rw [dQ.fderiv]
      exact ContinuousLinearEquiv.nhds _)
  have regular : ∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ Fg y ∧ Injective (fderiv ℝ Fg y) := by
    filter_upwards [nearB',invNear] with y hy inv
    obtain ⟨E,hE⟩ := inv
    refine ⟨smoothF y hy,fun w w' eq => ?_⟩
    have dFy := ((smoothF y hy).differentiableAt (by simp)).hasFDerivAt
    have chain : fderiv ℝ Q y = Pr.comp (fderiv ℝ Fg y) := (Pr.hasFDerivAt.comp y dFy).fderiv
    have img : (fderiv ℝ Q y) w = (fderiv ℝ Q y) w' := by
      rw [chain]
      exact congrArg Pr eq
    rw [←hE] at img
    exact E.injective img
  let e : OpenPartialHomeomorph (normalHyperplane (p.normal.map n))
      (normalHyperplane (p.normal.map n)) :=
    (smoothQ v vB').toOpenPartialHomeomorph Q dQ (by simp)
  have src : v ∈ e.source := (smoothQ v vB').mem_toOpenPartialHomeomorph_source dQ (by simp)
  have tgt : Q v ∈ e.target :=
    (smoothQ v vB').image_mem_toOpenPartialHomeomorph_target dQ (by simp)
  have back : e.symm (Q v) = v := e.left_inv src
  have sInv : ContDiffAt ℝ ∞ e.symm (Q v) :=
    e.contDiffAt_symm tgt (back.symm ▸ dQ) (back.symm ▸ smoothQ v vB')
  have center : Fg v = p.f.map (b.inclusion n) := by
    change rimFoot p G (g.map v) = _
    rw [base]
    exact rimFoot_of_height_zero p zero
  refine ⟨dF,regular,fun σ => e.symm (Pr σ),?_,?_⟩
  · rw [←center]
    exact ContDiffAt.comp (g := e.symm) (f := Pr) (Fg v) sInv Pr.contDiff.contDiffAt
  · filter_upwards [e.open_source.mem_nhds src] with y hy
    exact e.left_inv hy

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.rimFoot_chart_local_diffeomorphism] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.rimFoot_chart_local_diffeomorphism
