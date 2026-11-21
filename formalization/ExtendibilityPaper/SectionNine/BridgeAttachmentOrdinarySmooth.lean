import ExtendibilityPaper.SectionNine.BridgeAttachmentOrdinaryCover

/-! The changes of coordinates between a seam chart and the disk patches are
smooth.

On the overlap of the seam chart of a face with the middle patch, the change
from seam coordinates to the ambient coordinates of the ball is the collar
map `(t,x) ↦ (1 + t) • F x`, and the change back is
`collarRead F : v ↦ (‖v‖ - 1,F⁻¹ (v / ‖v‖))`. For an open face chart `F` the
collar map is a smooth open partial homeomorphism `collarChart F` of
`ℝ × E` into the ambient space, defined for all levels `t > -1`, with
invertible derivative. Its inverse `collarRead F` is therefore smooth on the
open cone over the image of `F`. So both changes of coordinates are smooth,
and each is the restriction of a smooth map defined across the face.

On the overlap with the patch of the end the changes are the collar map of
`H` with the level reversed, `(t,x) ↦ (1 - t) • H x`, and `collarRead H`
with the level reversed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open LocalRim

namespace Ordinary

variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-! ### An open face chart as a map into the ambient space -/

/-- An open face chart is smooth as a map into the ambient space. -/
theorem contDiffOn_face_val {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) :
    ContDiffOn ℝ ∞ (fun x => (F x).val) U :=
  contMDiffOn_iff_contDiffOn.mp
    ((RoundBall.contMDiff_boundary_coe (m+1)).comp_contMDiffOn c.smooth)

/-- The derivative of an open face chart, as a map into the ambient space, is
injective. -/
theorem exists_injective_fderiv {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) {x : E}
    (hx : x ∈ U) :
    ∃ D : E →L[ℝ] V, HasFDerivAt (fun y => (F y).val) D x ∧ Injective D := by
  have hF : MDifferentiableAt (𝓡 m) (𝓡 m) F x :=
    (c.smooth.contMDiffAt (c.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (F x) :=
    ((RoundBall.contMDiff_boundary_coe (m+1)) (F x)).mdifferentiableAt (by simp)
  have comp := mfderiv_comp x hv hF
  have inj : Injective (mfderiv (𝓡 m) (𝓡 (m+1)) ((fun n : S => (n : V)) ∘ F) x) := by
    rw [comp]
    exact (RoundBall.boundary_coe_derivative_injective (m+1) (F x)).comp (c.regular x hx)
  exact ⟨mfderiv (𝓡 m) (𝓡 (m+1)) ((fun n : S => (n : V)) ∘ F) x,
    (hv.comp x hF).hasMFDerivAt.hasFDerivAt,inj⟩

/-- The derivative of a map into the unit sphere is orthogonal to its value. -/
theorem inner_fderiv_eq_zero {N : E → V} (unit : ∀ y, ‖N y‖ = 1) {D : E →L[ℝ] V} {x : E}
    (hD : HasFDerivAt N D x) (ξ : E) : ⟪D ξ,N x⟫_ℝ = 0 := by
  have both : HasFDerivAt (fun y => ⟪N y,N y⟫_ℝ)
      ((fderivInnerCLM ℝ (N x,N x)).comp (D.prod D)) x := hD.inner ℝ hD
  have const : (fun y => ⟪N y,N y⟫_ℝ) = fun _ => (1:ℝ) := by
    funext y
    rw [real_inner_self_eq_norm_sq,unit,one_pow]
  rw [const] at both
  have zero := congrArg (fun L : E →L[ℝ] ℝ => L ξ) (both.unique (hasFDerivAt_const (1:ℝ) x))
  simp only [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,
    zero_apply] at zero
  have sym := real_inner_comm (N x) (D ξ)
  linarith

/-! ### The collar map -/

set_option synthInstance.maxHeartbeats 400000 in
/-- The collar map of an open face chart is smooth. -/
theorem contDiffOn_innerCollar {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) :
    ContDiffOn ℝ ∞ (fun p : P => innerCollar F p) {p | p.2 ∈ U} :=
  (contDiff_const.add contDiff_fst).contDiffOn.smul
    ((contDiffOn_face_val c).comp contDiff_snd.contDiffOn (fun _ hp => hp))

set_option synthInstance.maxHeartbeats 400000 in
/-- The collar map with the level reversed is smooth. -/
theorem contDiffOn_outerCollar {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) :
    ContDiffOn ℝ ∞ (fun p : P => outerCollar F p) {p | p.2 ∈ U} :=
  (contDiff_const.sub contDiff_fst).contDiffOn.smul
    ((contDiffOn_face_val c).comp contDiff_snd.contDiffOn (fun _ hp => hp))

set_option synthInstance.maxHeartbeats 400000 in
/-- The derivative of the collar map: the level moves along the radius and
the face parameter moves along the sphere of radius `1 + t`. -/
theorem innerCollar_hasFDerivAt {F : E → S} {D : E →L[ℝ] V} {p : P}
    (hD : HasFDerivAt (fun y => (F y).val) D p.2) :
    HasFDerivAt (fun q : P => innerCollar F q)
      ((1+p.1) • D.comp (ContinuousLinearMap.snd ℝ ℝ E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (F p.2).val) p := by
  have level : HasFDerivAt (fun q : P => 1+q.1) (ContinuousLinearMap.fst ℝ ℝ E) p :=
    hasFDerivAt_fst.const_add 1
  have face : HasFDerivAt (fun q : P => (F q.2).val)
      (D.comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
    HasFDerivAt.comp (g := fun y => (F y).val) (f := Prod.snd) p hD hasFDerivAt_snd
  exact level.smul face

set_option synthInstance.maxHeartbeats 400000 in
/-- A radial direction together with an injective tangential part is
injective. -/
theorem collar_derivative_injective {D : E →L[ℝ] V} {n : V} (hn : ‖n‖ = 1)
    (orth : ∀ ξ, ⟪D ξ,n⟫_ℝ = 0) (inj : Injective D) {r : ℝ} (hr : r ≠ 0) :
    Injective (r • D.comp (ContinuousLinearMap.snd ℝ ℝ E) +
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight n : P →L[ℝ] V) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨τ,ξ⟩ zero
  have val : r • D ξ + τ • n = 0 := zero
  have radial : τ = 0 := by
    have ip : ⟪r • D ξ + τ • n,n⟫_ℝ = 0 := by rw [val,inner_zero_left]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,orth,mul_zero,zero_add,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at ip
    exact ip
  rw [radial,zero_smul,add_zero] at val
  have flat : D ξ = 0 := (smul_eq_zero.mp val).resolve_left hr
  have still : ξ = 0 := inj (flat.trans (map_zero D).symm)
  rw [radial,still]
  rfl

/-- The seam coordinates of a nonzero vector over a face chart: its level and
the label of its radial projection. -/
def collarRead (e : OpenPartialHomeomorph E S) (v : V) : P := (‖v‖ - 1,label e v)

theorem innerPoint_eq_collarRead (e : OpenPartialHomeomorph E S) (v : RoundBall.Source (m+1)) :
    innerPoint e v = collarRead e v.val := rfl

theorem outerPoint_eq_collarRead (e : OpenPartialHomeomorph E S) (v : RoundBall.Source (m+1)) :
    outerPoint e v = (-(collarRead e v.val).1,(collarRead e v.val).2) :=
  Prod.ext (by
    change 1 - ‖v.val‖ = -(‖v.val‖ - 1)
    ring) rfl

/-- The collar map of a chart of the sphere, at all levels above `-1`, as an
open partial homeomorphism onto the open cone over the image of the chart. -/
def collarChart (e : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1))) :
    OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)) where
  toFun p := innerCollar e p
  invFun := collarRead e
  source := {p | -1 < p.1 ∧ p.2 ∈ e.source}
  target := {v | v ≠ 0 ∧ unitDir (basePoint (m+1)) v ∈ e.target}
  map_source' p hp := by
    have nv : ‖innerCollar e p‖ = 1+p.1 := norm_innerCollar e hp.1.le
    have dirv : unitDir (basePoint (m+1)) (innerCollar e p) = e p.2 :=
      unitDir_smul _ (e p.2) (by linarith [hp.1])
    refine ⟨fun h0 => ?_,?_⟩
    · rw [h0,norm_zero] at nv
      linarith [hp.1]
    · rw [dirv]
      exact e.map_source hp.2
  map_target' v hv := ⟨by
    change -1 < ‖v‖ - 1
    linarith [norm_pos_iff.mpr hv.1],e.map_target hv.2⟩
  left_inv' p hp := by
    have nv : ‖innerCollar e p‖ = 1+p.1 := norm_innerCollar e hp.1.le
    have dirv : unitDir (basePoint (m+1)) (innerCollar e p) = e p.2 :=
      unitDir_smul _ (e p.2) (by linarith [hp.1])
    refine Prod.ext ?_ ?_
    · change ‖innerCollar e p‖ - 1 = p.1
      rw [nv]
      ring
    · change e.symm (unitDir (basePoint (m+1)) (innerCollar e p)) = p.2
      rw [dirv]
      exact e.left_inv hp.2
  right_inv' v hv := by
    change (1 + (‖v‖ - 1)) • (e (e.symm (unitDir (basePoint (m+1)) v))).val = v
    rw [e.right_inv hv.2,show 1 + (‖v‖ - 1) = ‖v‖ by ring,norm_smul_unitDir _ hv.1]
  open_source :=
    (isOpen_lt continuous_const continuous_fst).inter (e.open_source.preimage continuous_snd)
  open_target :=
    (continuousOn_unitDir (basePoint (m+1))).isOpen_inter_preimage isOpen_ne e.open_target
  continuousOn_toFun := (SeamData.continuousOn_innerCollar e).mono (fun _ hp => hp.2)
  continuousOn_invFun :=
    (continuous_norm.sub continuous_const).continuousOn.prodMk
      (e.continuousOn_symm.comp ((continuousOn_unitDir _).mono (fun _ hv => hv.1))
        (fun _ hv => hv.2))

theorem collarChart_apply (e : OpenPartialHomeomorph E S) (p : P) :
    collarChart e p = innerCollar e p := rfl

theorem collarChart_symm_apply (e : OpenPartialHomeomorph E S) (v : V) :
    (collarChart e).symm v = collarRead e v := rfl

theorem finrank_seam : Module.finrank ℝ (ℝ × Ambient m) = Module.finrank ℝ (Ambient (m+1)) := by
  rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin,add_comm]

/-- The inverse of the collar map of an open face chart is smooth on the open
cone over the image of the chart. -/
theorem contDiffOn_collarRead (e : OpenPartialHomeomorph E S)
    (c : OpenFaceChartOn e e.source) : ContDiffOn ℝ ∞ (collarRead e) (collarChart e).target := by
  intro v hv
  apply ContDiffAt.contDiffWithinAt
  have hp : collarRead e v ∈ (collarChart e).source := (collarChart e).map_target hv
  obtain ⟨D,hD,inj⟩ := exists_injective_fderiv c hp.2
  have unit : ∀ y, ‖(e y).val‖ = 1 := fun y => mem_sphere_zero_iff_norm.mp (e y).property
  have der := innerCollar_hasFDerivAt (F := e) (p := collarRead e v) hD
  have linj := collar_derivative_injective (unit (collarRead e v).2)
    (inner_fderiv_eq_zero unit hD) inj (r := 1+(collarRead e v).1) (by linarith [hp.1])
  have smooth : ContDiffAt ℝ ∞ (collarChart e) (collarRead e v) :=
    (contDiffOn_innerCollar c).contDiffAt
      (Filter.mem_of_superset ((collarChart e).open_source.mem_nhds hp) (fun _ hq => hq.2))
  exact (collarChart e).contDiffAt_symm hv
    (f₀' := (LinearMap.linearEquivOfInjective _ linj finrank_seam).toContinuousLinearEquiv)
    der smooth

/-- The inverse of the collar map with the level reversed is smooth on the
same cone. -/
theorem contDiffOn_collarRead_neg (e : OpenPartialHomeomorph E S)
    (c : OpenFaceChartOn e e.source) :
    ContDiffOn ℝ ∞ (fun v => (-(collarRead e v).1,(collarRead e v).2)) (collarChart e).target :=
  (contDiffOn_collarRead e c).fst.neg.prodMk (contDiffOn_collarRead e c).snd

/-! ### The changes of coordinates of the attachment -/

section Transition
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {i : Bool}

/-- The collar of a ball over the open face lies in the cone on which the
seam coordinates are smooth. -/
theorem faceCollar_subset_cone (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) {v : RoundBall.Source (m+1)} (hv : v ∈ faceCollar e δ) :
    v.val ∈ (collarChart e).target := by
  obtain ⟨hn,x,xb,ex⟩ := hv
  refine ⟨ne_zero_of_level hδ hn,?_⟩
  rw [←ex]
  exact e.map_source (sub xb)

/-- The change of coordinates between the seam chart of a face and the middle
patch is smooth in both directions. From the seam chart it is the collar map
of `D.F`, and from the patch it is `collarRead D.F` of the ambient
coordinate. -/
theorem seam_middle_transition (D : SeamData f h i) (cD : OpenFaceChartOn D.F D.F.source)
    (cf : ∀ j, Continuous (f j)) :
    ContDiffOn ℝ ∞ (fun p : P => innerCollar D.F p) D.seamChart.target ∧
    ContDiffOn ℝ ∞ (collarRead D.F) (collarChart D.F).target ∧
    (∀ p ∈ D.seamChart.target, p.1 < 0 →
      D.seamChart.symm p ∈ (middlePatch f h cf).source ∧
        (middlePatch f h cf (D.seamChart.symm p)).val = innerCollar D.F p) ∧
    ∀ q ∈ D.seamChart.source, q ∈ (middlePatch f h cf).source →
      (middlePatch f h cf q).val ∈ (collarChart D.F).target ∧
        D.seamChart q = collarRead D.F (middlePatch f h cf q).val := by
  refine ⟨(contDiffOn_innerCollar cD).mono (fun p hp => D.subF (mem_ball_zero_iff.mpr hp.2.2)),
    contDiffOn_collarRead D.F cD,fun p hp neg => middlePatch_of_seamChart D cf hp neg,?_⟩
  intro q hs hm
  obtain ⟨v,-,rfl,val⟩ := exists_of_mem_middlePatch cf hm
  have hc : v ∈ faceCollar D.F D.δ := hs
  rw [(seamChart_of_middlePatch D cf hs hm).1,val]
  exact ⟨faceCollar_subset_cone D.F D.δ_le D.subF hc,rfl⟩

/-- The change of coordinates between the seam chart of a face and the patch
of its end is smooth in both directions. From the seam chart it is the collar
map of `D.H` with the level reversed, and from the patch it is
`collarRead D.H` of the ambient coordinate with the level reversed. -/
theorem seam_tip_transition (D : SeamData f h i) (cD : OpenFaceChartOn D.H D.H.source)
    (ch : Continuous (h i)) :
    ContDiffOn ℝ ∞ (fun p : P => outerCollar D.H p) D.seamChart.target ∧
    ContDiffOn ℝ ∞ (fun v => (-(collarRead D.H v).1,(collarRead D.H v).2))
      (collarChart D.H).target ∧
    (∀ p ∈ D.seamChart.target, 0 < p.1 →
      D.seamChart.symm p ∈ (tipPatch f h i ch).source ∧
        (tipPatch f h i ch (D.seamChart.symm p)).val = outerCollar D.H p) ∧
    ∀ q ∈ D.seamChart.source, q ∈ (tipPatch f h i ch).source →
      (tipPatch f h i ch q).val ∈ (collarChart D.H).target ∧
        D.seamChart q = (-(collarRead D.H (tipPatch f h i ch q).val).1,
          (collarRead D.H (tipPatch f h i ch q).val).2) := by
  refine ⟨(contDiffOn_outerCollar cD).mono (fun p hp => D.subH (mem_ball_zero_iff.mpr hp.2.2)),
    contDiffOn_collarRead_neg D.H cD,fun p hp pos => tipPatch_of_seamChart D ch hp pos,?_⟩
  intro q hs ht
  obtain ⟨v,-,rfl,val⟩ := exists_of_mem_tipPatch i ch ht
  have hc : v ∈ faceCollar D.H D.δ := (show Sum.inr (i,v) ∈ D.pre from hs).2
  rw [(seamChart_of_tipPatch D ch hs ht).1,val]
  exact ⟨faceCollar_subset_cone D.H D.δ_le D.subH hc,outerPoint_eq_collarRead D.H v⟩

end Transition

end Ordinary

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.collarChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.contDiffOn_innerCollar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.contDiffOn_collarRead,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seam_middle_transition,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seam_tip_transition] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seam_middle_transition
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seam_tip_transition
