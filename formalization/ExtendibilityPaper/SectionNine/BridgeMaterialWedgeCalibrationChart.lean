import ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration
import ExtendibilityPaper.SectionNine.BridgeSlitPhysicalFold

/-! One regular readout from the rim coordinates of the reference to a
transverse material cut.

The reference ball near a rim has the ordinary smooth coordinates of
`physicalChart`: a point `c` has the axial coordinate `⟪p, c⟫`, which is the
coordinate across the cutting face, and the distance `‖perp p c‖` from the
axis, which is at least one exactly on the ball. The point with rim
direction `θ` and square-root coordinates `z` of the two sheets is
`place p θ z`.

`wedgeMap` sends these coordinates to the physical half space of
`exists_wedge_chart`: the coordinate across the cut becomes `acrossCoord`,
the inward distance becomes the depth, and the part orthogonal to the axis
becomes the position along the rim hyperplane through a linear map `J`.
Only the norm is not linear in this map. If `J` is injective on the
orthogonal complement of the axis and sends the direction `θ₀` of the base
point to `e`, the differential at `θ₀` is injective, so `wedgeMap` is a
local diffeomorphism there. Such a `J` exists.

On a point `place p θ z` the map is `wedgePoint` over a rim point. Hence the
sheet of the middle disk, read as `plus`, lands in the tube wedge, the sheet
of the end, read as `minus`, lands in the end wedge, and both sheets are
read by the one map `wedgeMap`.

Composed with the inverse of the wedge chart this is a local
diffeomorphism `𝒦` from the reference coordinates to the normal coordinates
of the actual cut `k`: it maps the ball side to the material, the side
`⟪p, c⟫ ≥ 0` to the new tube, the side `⟪p, c⟫ ≤ 0` to the new end and the
cutting face to the new face. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half plus minus foldPoint place)
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim
open ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference (perp inner_perp norm_perp_sq)
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The position along the rim hyperplane of a vector orthogonal to the
axis. -/
def tangent (ℓ : H →L[ℝ] ℝ) (e : H) (J : X →L[ℝ] H) (u : X) : H := J u - ℓ (J u) • e

/-- The readout from the rim coordinates of the reference to the half
space of the linearized cut. -/
def wedgeMap (ℓ : H →L[ℝ] ℝ) (e v₁ : H) (p : X) (J : X →L[ℝ] H) (c : X) : H × ℝ :=
  (v₁ + tangent ℓ e J (perp p c) - (⟪p,c⟫_ℝ + (‖perp p c‖ - 1)) • e,1 - ‖perp p c‖)

variable {ℓ : H →L[ℝ] ℝ} {e v₁ : H} {p : X} {J : X →L[ℝ] H}

theorem tangent_smul (a : ℝ) (u : X) : tangent ℓ e J (a • u) = a • tangent ℓ e J u := by
  simp only [tangent,map_smul,smul_eq_mul,smul_sub,smul_smul]

theorem map_tangent (he : ℓ e = 1) (u : X) : ℓ (tangent ℓ e J u) = 0 := by
  rw [tangent,map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]

theorem depthCoord_wedgeMap (c : X) :
    depthCoord (wedgeMap ℓ e v₁ p J c) = ‖perp p c‖ - 1 := by
  change -(1 - ‖perp p c‖) = _
  ring

theorem acrossCoord_wedgeMap (he : ℓ e = 1) (c : X) :
    acrossCoord ℓ v₁ (wedgeMap ℓ e v₁ p J c) = ⟪p,c⟫_ℝ := by
  have split : v₁ + tangent ℓ e J (perp p c) - (⟪p,c⟫_ℝ + (‖perp p c‖ - 1)) • e - v₁ =
      tangent ℓ e J (perp p c) - (⟪p,c⟫_ℝ + (‖perp p c‖ - 1)) • e := by abel
  change 1 - ‖perp p c‖ - ℓ (v₁ + tangent ℓ e J (perp p c) -
    (⟪p,c⟫_ℝ + (‖perp p c‖ - 1)) • e - v₁) = _
  rw [split,map_sub,map_smul,map_tangent he,he,smul_eq_mul]
  ring

/-- The tangential reading of the readout. -/
theorem rimOffset_wedgeMap (he : ℓ e = 1) (c : X) :
    (wedgeMap ℓ e v₁ p J c).1 - v₁ - ℓ ((wedgeMap ℓ e v₁ p J c).1 - v₁) • e =
      tangent ℓ e J (perp p c) := by
  have split : (wedgeMap ℓ e v₁ p J c).1 - v₁ =
      tangent ℓ e J (perp p c) - (⟪p,c⟫_ℝ + (‖perp p c‖ - 1)) • e := by
    change v₁ + tangent ℓ e J (perp p c) - (⟪p,c⟫_ℝ + (‖perp p c‖ - 1)) • e - v₁ = _
    abel
  rw [split,map_sub,map_smul,map_tangent he,he,smul_eq_mul]
  module

/-- The readout maps the ball side onto the material and the two sides of
the cutting face onto the two wedges. -/
theorem wedgeMap_mem_iff (he : ℓ e = 1) (c : X) :
    (wedgeMap ℓ e v₁ p J c ∈ (material : Set (H × ℝ)) ↔ 1 ≤ ‖perp p c‖) ∧
    (wedgeMap ℓ e v₁ p J c ∈ recutTube (fun w => ℓ (w - v₁)) ↔
      0 ≤ ⟪p,c⟫_ℝ ∧ 1 ≤ ‖perp p c‖) ∧
    (wedgeMap ℓ e v₁ p J c ∈ recutEnd (fun w => ℓ (w - v₁)) ↔
      ⟪p,c⟫_ℝ ≤ 0 ∧ 1 ≤ ‖perp p c‖) ∧
    (wedgeMap ℓ e v₁ p J c ∈ recutFace (fun w => ℓ (w - v₁)) ↔
      ⟪p,c⟫_ℝ = 0 ∧ 1 ≤ ‖perp p c‖) := by
  have depth : 0 ≤ depthCoord (wedgeMap ℓ e v₁ p J c) ↔ 1 ≤ ‖perp p c‖ := by
    rw [depthCoord_wedgeMap]
    constructor <;> intro h <;> linarith
  rw [mem_material_iff,mem_recutTube_iff,mem_recutEnd_iff,mem_recutFace_iff,
    acrossCoord_wedgeMap he,depth]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

/-! ### The readout on the two sheets -/

theorem inner_place (hp : ‖p‖ = 1) {θ : X} (orth : ⟪p,θ⟫_ℝ = 0) (z : Half) :
    ⟪p,place p θ z⟫_ℝ = z.1 := by
  simp [place,inner_add_right,real_inner_smul_right,orth,hp]

theorem perp_place (hp : ‖p‖ = 1) {θ : X} (orth : ⟪p,θ⟫_ℝ = 0) (z : Half) :
    perp p (place p θ z) = (1 + z.2.val) • θ := by
  rw [perp,inner_place hp orth]
  unfold place
  abel

theorem norm_perp_place (hp : ‖p‖ = 1) {θ : X} (unit : ‖θ‖ = 1) (orth : ⟪p,θ⟫_ℝ = 0) (z : Half) :
    ‖perp p (place p θ z)‖ = 1 + z.2.val := by
  have y0 : (0:ℝ) ≤ z.2.val := z.2.property
  have nonneg : 0 ≤ 1 + z.2.val := by linarith
  rw [perp_place hp orth,norm_smul,Real.norm_of_nonneg nonneg,unit,mul_one]

/-- The rim point under the reference point with direction `θ` and inward
coordinate `y`. -/
def rimPoint (ℓ : H →L[ℝ] ℝ) (e v₁ : H) (J : X →L[ℝ] H) (θ : X) (y : ℝ) : H :=
  v₁ + (1 + y) • tangent ℓ e J θ

theorem rimPoint_mem (he : ℓ e = 1) (θ : X) (y : ℝ) : ℓ (rimPoint ℓ e v₁ J θ y - v₁) = 0 := by
  rw [rimPoint,add_sub_cancel_left,map_smul,map_tangent he,smul_zero]

/-- On a point of the reference in rim coordinates the readout is the
linear half plane coordinate over a rim point. -/
theorem wedgeMap_place (hp : ‖p‖ = 1) {θ : X} (unit : ‖θ‖ = 1) (orth : ⟪p,θ⟫_ℝ = 0)
    (z : Half) :
    wedgeMap ℓ e v₁ p J (place p θ z) = wedgePoint e (rimPoint ℓ e v₁ J θ z.2.val) z := by
  rw [wedgeMap,inner_place hp orth,norm_perp_place hp unit orth,perp_place hp orth,tangent_smul]
  apply Prod.ext
  · change v₁ + (1 + z.2.val) • tangent ℓ e J θ - (z.1 + (1 + z.2.val - 1)) • e =
      v₁ + (1 + z.2.val) • tangent ℓ e J θ - (z.1 + z.2.val) • e
    rw [add_sub_cancel_left]
  · change 1 - (1 + z.2.val) = -z.2.val
    ring

/-- The sheet of the middle disk is read into the tube wedge and the sheet
of the end into the end wedge, by the one readout. The two readings agree
exactly on the glued ray. -/
theorem wedgeMap_sheets (hp : ‖p‖ = 1) (he : ℓ e = 1) {θ : X} (unit : ‖θ‖ = 1)
    (orth : ⟪p,θ⟫_ℝ = 0) (q : Half) :
    wedgeMap ℓ e v₁ p J (place p θ (plus q)) =
        tubeParam e (rimPoint ℓ e v₁ J θ (plus q).2.val) q ∧
      wedgeMap ℓ e v₁ p J (place p θ (minus q)) =
        endParam e (rimPoint ℓ e v₁ J θ (plus q).2.val) q ∧
      wedgeMap ℓ e v₁ p J (place p θ (plus q)) ∈ recutTube (fun w => ℓ (w - v₁)) ∧
      wedgeMap ℓ e v₁ p J (place p θ (minus q)) ∈ recutEnd (fun w => ℓ (w - v₁)) ∧
      (wedgeMap ℓ e v₁ p J (place p θ (plus q)) = wedgeMap ℓ e v₁ p J (place p θ (minus q)) ↔
        q.2.val = 0 ∧ q.1 ≤ 0) := by
  have t : wedgeMap ℓ e v₁ p J (place p θ (plus q)) =
      tubeParam e (rimPoint ℓ e v₁ J θ (plus q).2.val) q := wedgeMap_place hp unit orth _
  have s : wedgeMap ℓ e v₁ p J (place p θ (minus q)) =
      endParam e (rimPoint ℓ e v₁ J θ (plus q).2.val) q := wedgeMap_place hp unit orth _
  refine ⟨t,s,t ▸ tubeParam_mem he (rimPoint_mem he _ _) q,
    s ▸ endParam_mem he (rimPoint_mem he _ _) q,?_⟩
  rw [t,s,tubeParam_eq_endParam_iff he (rimPoint_mem he _ _) (rimPoint_mem he _ _)]
  exact ⟨fun h => ⟨h.2.2.1,h.2.2.2⟩,fun h => ⟨rfl,rfl,h.1,h.2⟩⟩

/-! ### Regularity of the readout -/

theorem contDiff_perp (p : X) : ContDiff ℝ ∞ (perp p) :=
  contDiff_id.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const)

theorem contDiffAt_wedgeMap {c : X} (hc : perp p c ≠ 0) :
    ContDiffAt ℝ ∞ (wedgeMap ℓ e v₁ p J) c := by
  have sp : ContDiffAt ℝ ∞ (perp p) c := (contDiff_perp p).contDiffAt
  have sn : ContDiffAt ℝ ∞ (fun c => ‖perp p c‖) c := sp.norm ℝ hc
  have sx : ContDiffAt ℝ ∞ (fun c : X => ⟪p,c⟫_ℝ) c := contDiffAt_const.inner ℝ contDiffAt_id
  have sJ : ContDiffAt ℝ ∞ (fun c => J (perp p c)) c := J.contDiff.contDiffAt.comp c sp
  have st : ContDiffAt ℝ ∞ (fun c => tangent ℓ e J (perp p c)) c :=
    sJ.sub ((ℓ.contDiff.contDiffAt.comp c sJ).smul contDiffAt_const)
  exact ((contDiffAt_const.add st).sub ((sx.add (sn.sub contDiffAt_const)).smul
    contDiffAt_const)).prodMk (contDiffAt_const.sub sn)

/-- The differential of the readout at the base point is injective. -/
theorem wedgeMap_fderiv_injective (hp : ‖p‖ = 1) (he : ℓ e = 1) {θ₀ : X} (unit : ‖θ₀‖ = 1)
    (orth : ⟪p,θ₀⟫_ℝ = 0) (hJ : J θ₀ = e)
    (inj : ∀ w : X, ⟪p,w⟫_ℝ = 0 → J w = 0 → w = 0) :
    Injective (fderiv ℝ (wedgeMap ℓ e v₁ p J) θ₀) := by
  have perp₀ : perp p θ₀ = θ₀ := by simp [perp,orth]
  have ne : perp p θ₀ ≠ 0 := by
    rw [perp₀]
    intro h
    rw [h,norm_zero] at unit
    norm_num at unit
  have dΦ : HasFDerivAt (wedgeMap ℓ e v₁ p J) (fderiv ℝ (wedgeMap ℓ e v₁ p J) θ₀) θ₀ :=
    ((contDiffAt_wedgeMap ne).differentiableAt (by simp)).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro w hw
  -- The coordinate across the cut.
  have dA (z : H × ℝ) : HasFDerivAt (acrossCoord ℓ v₁)
      (ContinuousLinearMap.snd ℝ H ℝ - ℓ.comp (ContinuousLinearMap.fst ℝ H ℝ)) z :=
    hasFDerivAt_snd.sub (ℓ.hasFDerivAt.comp z (hasFDerivAt_fst.sub_const v₁))
  have a₁ := (dA _).comp θ₀ dΦ
  have a₂ : HasFDerivAt (fun c : X => ⟪p,c⟫_ℝ) (innerSL ℝ p) θ₀ := (innerSL ℝ p).hasFDerivAt
  have aeq : acrossCoord ℓ v₁ ∘ wedgeMap ℓ e v₁ p J = fun c : X => ⟪p,c⟫_ℝ :=
    funext (acrossCoord_wedgeMap he)
  rw [aeq] at a₁
  have across := DFunLike.congr_fun (a₁.unique a₂) w
  simp only [ContinuousLinearMap.comp_apply,hw,map_zero,innerSL_apply_apply] at across
  -- The squared distance from the axis.
  have b₁ := ((hasFDerivAt_const (1:ℝ) θ₀).sub (hasFDerivAt_snd.comp θ₀ dΦ)).pow 2
  have b₂ := ((hasStrictFDerivAt_norm_sq θ₀).hasFDerivAt).sub (a₂.pow 2)
  have beq : (fun c => (1 - (wedgeMap ℓ e v₁ p J c).2)^2) = fun c => ‖c‖^2 - ⟪p,c⟫_ℝ^2 := by
    funext c
    change (1 - (1 - ‖perp p c‖))^2 = _
    rw [sub_sub_cancel,norm_perp_sq hp]
  have b₁' : HasFDerivAt (fun c => ‖c‖^2 - ⟪p,c⟫_ℝ^2) _ θ₀ := beq ▸ b₁
  have depth := DFunLike.congr_fun (b₁'.unique b₂) w
  simp [hw,orth,innerSL_apply_apply] at depth
  -- The position along the rim.
  have dB (z : H × ℝ) : HasFDerivAt (fun z : H × ℝ => z.1 - v₁ - ℓ (z.1 - v₁) • e)
      (ContinuousLinearMap.fst ℝ H ℝ -
        (ℓ.comp (ContinuousLinearMap.fst ℝ H ℝ)).smulRight e) z :=
    (hasFDerivAt_fst.sub_const v₁).sub
      ((ℓ.hasFDerivAt.comp z (hasFDerivAt_fst.sub_const v₁)).smul_const e)
  have c₁ := (dB _).comp θ₀ dΦ
  let T : X →L[ℝ] H := (J - (ℓ.comp J).smulRight e).comp
    (ContinuousLinearMap.id ℝ X - (innerSL ℝ p).smulRight p)
  have Tval (c : X) : T c = tangent ℓ e J (perp p c) := by
    simp [T,tangent,perp]
    module
  have ceq : (fun z : H × ℝ => z.1 - v₁ - ℓ (z.1 - v₁) • e) ∘ wedgeMap ℓ e v₁ p J = T :=
    funext fun c => (rimOffset_wedgeMap he c).trans (Tval c).symm
  rw [ceq] at c₁
  have along := DFunLike.congr_fun (c₁.unique T.hasFDerivAt) w
  simp only [ContinuousLinearMap.comp_apply,hw,map_zero] at along
  -- Conclusion.
  have pw : ⟪p,w⟫_ℝ = 0 := across.symm
  have θw : ⟪θ₀,w⟫_ℝ = 0 := by linarith
  have perpw : perp p w = w := by simp [perp,pw]
  have tw : tangent ℓ e J w = 0 := by rw [←perpw,←Tval,←along]
  have line : J (w - ℓ (J w) • θ₀) = 0 := by
    rw [map_sub,map_smul,hJ]
    exact tw
  have zero := inj _ (by rw [inner_sub_right,real_inner_smul_right,pw,orth]; ring) line
  have coef : ℓ (J w) = 0 := by
    have := congrArg (fun x : X => ⟪θ₀,x⟫_ℝ) zero
    simp only [inner_sub_right,real_inner_smul_right,θw,real_inner_self_eq_norm_sq,unit,
      inner_zero_right] at this
    linarith
  rw [coef,zero_smul,sub_zero] at zero
  exact zero

/-! ### The readout as a local diffeomorphism -/

/-- The readout is a local diffeomorphism at the base point of the rim. -/
theorem exists_wedgeMap_chart [FiniteDimensional ℝ X] [FiniteDimensional ℝ H]
    (hp : ‖p‖ = 1) (he : ℓ e = 1) {θ₀ : X} (unit : ‖θ₀‖ = 1) (orth : ⟪p,θ₀⟫_ℝ = 0)
    (hJ : J θ₀ = e) (inj : ∀ w : X, ⟪p,w⟫_ℝ = 0 → J w = 0 → w = 0)
    (dim : Module.finrank ℝ X = Module.finrank ℝ (H × ℝ)) :
    ∃ Φ : OpenPartialHomeomorph X (H × ℝ), θ₀ ∈ Φ.source ∧
      (∀ c, Φ c = wedgeMap ℓ e v₁ p J c) ∧ Φ θ₀ = (v₁,0) ∧
      ContDiffAt ℝ ∞ Φ θ₀ ∧ ContDiffAt ℝ ∞ Φ.symm (v₁,0) := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have perp₀ : perp p θ₀ = θ₀ := by simp [perp,orth]
  have ne : perp p θ₀ ≠ 0 := by
    rw [perp₀]
    intro h
    rw [h,norm_zero] at unit
    norm_num at unit
  have sm := contDiffAt_wedgeMap (ℓ:=ℓ) (e:=e) (v₁:=v₁) (J:=J) ne
  have reg := wedgeMap_fderiv_injective (v₁:=v₁) hp he unit orth hJ inj
  let L := ((fderiv ℝ (wedgeMap ℓ e v₁ p J) θ₀).toLinearMap.linearEquivOfInjective reg
    dim).toContinuousLinearEquiv
  have der : HasFDerivAt (wedgeMap ℓ e v₁ p J) L.toContinuousLinearMap θ₀ :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  have val : wedgeMap ℓ e v₁ p J θ₀ = (v₁,0) := by
    rw [wedgeMap,perp₀,orth,unit]
    simp [tangent,hJ,he]
  refine ⟨sm.toOpenPartialHomeomorph (wedgeMap ℓ e v₁ p J) der (by simp),
    sm.mem_toOpenPartialHomeomorph_source der (by simp),fun c => rfl,val,sm,?_⟩
  have inv := sm.to_localInverse der (by simp)
  rw [val] at inv
  exact inv

end ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration

namespace ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half plus minus foldPoint place)
open ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference (perp inner_perp norm_perp_sq)
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- A linear frame of the rim at the base point: a linear map which is
injective on the orthogonal complement of the axis and sends the direction
of the base point to a given nonzero vector. -/
theorem exists_rim_frame {p θ₀ : X} (hp : ‖p‖ = 1) (unit : ‖θ₀‖ = 1) (orth : ⟪p,θ₀⟫_ℝ = 0)
    {e : H} (he : e ≠ 0) (dim : Module.finrank ℝ X = Module.finrank ℝ H + 1) :
    ∃ J : X →L[ℝ] H, J θ₀ = e ∧ ∀ w : X, ⟪p,w⟫_ℝ = 0 → J w = 0 → w = 0 := by
  have : Fact (Module.finrank ℝ X = Module.finrank ℝ H + 1) := ⟨dim⟩
  have p0 : p ≠ 0 := by
    intro h
    rw [h,norm_zero] at hp
    norm_num at hp
  have dimK : Module.finrank ℝ ↥(ℝ ∙ p)ᗮ = Module.finrank ℝ H :=
    Submodule.finrank_orthogonal_span_singleton p0
  let L : ↥(ℝ ∙ p)ᗮ ≃L[ℝ] H := (LinearEquiv.ofFinrankEq _ _ dimK).toContinuousLinearEquiv
  let π : X →L[ℝ] ↥(ℝ ∙ p)ᗮ :=
    (ContinuousLinearMap.id ℝ X - (innerSL ℝ p).smulRight p).codRestrict (ℝ ∙ p)ᗮ (fun c => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [inner_sub_right,real_inner_smul_right,hp])
  have πval (w : X) (hw : ⟪p,w⟫_ℝ = 0) : (π w : X) = w := by
    change w - ⟪p,w⟫_ℝ • p = w
    rw [hw,zero_smul,sub_zero]
  have h₀ne : L (π θ₀) ≠ 0 := by
    intro h
    have z : π θ₀ = 0 := L.map_eq_zero_iff.mp h
    have z' := congrArg Subtype.val z
    rw [πval θ₀ orth] at z'
    change θ₀ = 0 at z'
    rw [z',norm_zero] at unit
    norm_num at unit
  have scale : ‖e‖/‖L (π θ₀)‖ ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr he) (norm_ne_zero_iff.mpr h₀ne)
  have na : ‖(‖e‖/‖L (π θ₀)‖) • L (π θ₀)‖ = ‖e‖ := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h₀ne)]
  let R : H ≃ₗᵢ[ℝ] H := (ℝ ∙ ((‖e‖/‖L (π θ₀)‖) • L (π θ₀) - e))ᗮ.reflection
  have Ra : R ((‖e‖/‖L (π θ₀)‖) • L (π θ₀)) = e := Submodule.reflection_sub na
  refine ⟨R.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((‖e‖/‖L (π θ₀)‖) • (L.toContinuousLinearMap.comp π)),Ra,?_⟩
  intro w hw hJ
  change R ((‖e‖/‖L (π θ₀)‖) • L (π w)) = 0 at hJ
  have h1 : (‖e‖/‖L (π θ₀)‖) • L (π w) = 0 := R.map_eq_zero_iff.mp hJ
  have h2 : L (π w) = 0 := (smul_eq_zero.mp h1).resolve_left scale
  have h3 : π w = 0 := L.map_eq_zero_iff.mp h2
  have h4 := congrArg Subtype.val h3
  rw [πval w hw] at h4
  exact h4

/-- The calibration of an actual transverse cut. At a zero `v₁` of the cut
function `k` with nonzero differential, and for a base point `θ₀` of the
rim of the reference in its ordinary rim coordinates, there is a local
diffeomorphism `𝒦` from these coordinates to the normal coordinates of the
cut. It maps the ball side onto the material, with the inward distance as
depth, the side `⟪p, c⟫ ≥ 0` of the cutting face onto the new tube, the
side `⟪p, c⟫ ≤ 0` onto the new end, and the cutting face onto the new face.
-/
theorem exists_wedge_calibration {k : H → ℝ} {v₁ : H} (smooth : ContDiffAt ℝ ∞ k v₁)
    (zero : k v₁ = 0) (regular : fderiv ℝ k v₁ ≠ 0) {p θ₀ : X} (hp : ‖p‖ = 1)
    (unit : ‖θ₀‖ = 1) (orth : ⟪p,θ₀⟫_ℝ = 0)
    (dim : Module.finrank ℝ X = Module.finrank ℝ H + 1) :
    ∃ 𝒦 : OpenPartialHomeomorph X (H × ℝ), θ₀ ∈ 𝒦.source ∧ 𝒦 θ₀ = (v₁,0) ∧
      ContDiffAt ℝ ∞ 𝒦 θ₀ ∧ ContDiffAt ℝ ∞ 𝒦.symm (v₁,0) ∧
      ∀ c ∈ 𝒦.source, (𝒦 c).2 = 1 - ‖perp p c‖ ∧
        (𝒦 c ∈ (material : Set (H × ℝ)) ↔ 1 ≤ ‖perp p c‖) ∧
        (𝒦 c ∈ recutTube k ↔ 0 ≤ ⟪p,c⟫_ℝ ∧ 1 ≤ ‖perp p c‖) ∧
        (𝒦 c ∈ recutEnd k ↔ ⟪p,c⟫_ℝ ≤ 0 ∧ 1 ≤ ‖perp p c‖) ∧
        (𝒦 c ∈ recutFace k ↔ ⟪p,c⟫_ℝ = 0 ∧ 1 ≤ ‖perp p c‖) := by
  have : CompleteSpace H := FiniteDimensional.complete ℝ H
  obtain ⟨Ψ,src,fix,sΨ,sΨinv,depth,-,mat,ends,tubes,faces⟩ :=
    exists_wedge_chart smooth zero regular
  obtain ⟨e₀,he₀⟩ : ∃ e₀, fderiv ℝ k v₁ e₀ ≠ 0 := by
    by_contra no
    apply regular
    ext x
    by_contra hx
    exact no ⟨x,hx⟩
  have he : fderiv ℝ k v₁ ((fderiv ℝ k v₁ e₀)⁻¹ • e₀) = 1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ he₀]
  have ene : (fderiv ℝ k v₁ e₀)⁻¹ • e₀ ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    norm_num at he
  obtain ⟨J,hJ,inj⟩ := exists_rim_frame hp unit orth ene dim
  have dim' : Module.finrank ℝ X = Module.finrank ℝ (H × ℝ) := by
    rw [dim,Module.finrank_prod,Module.finrank_self]
  obtain ⟨Φ,srcΦ,valΦ,baseΦ,sΦ,sΦinv⟩ :=
    exists_wedgeMap_chart (v₁:=v₁) hp he unit orth hJ inj dim'
  have tgt : (v₁,(0:ℝ)) ∈ Ψ.target := fix ▸ Ψ.map_source src
  have back : Ψ.symm (v₁,(0:ℝ)) = (v₁,0) := by
    conv_lhs => rw [←fix]
    exact Ψ.left_inv src
  have s₁ : ContDiffAt ℝ ∞ Ψ.symm (Φ θ₀) := by
    rw [baseΦ]
    exact sΨinv
  have s₂ : ContDiffAt ℝ ∞ Φ.symm (Ψ (v₁,0)) := by
    rw [fix]
    exact sΦinv
  have mem : θ₀ ∈ (Φ.trans Ψ.symm).source := by
    refine ⟨srcΦ,?_⟩
    change Φ θ₀ ∈ Ψ.target
    rw [baseΦ]
    exact tgt
  refine ⟨Φ.trans Ψ.symm,mem,?_,?_,?_,?_⟩
  · change Ψ.symm (Φ θ₀) = (v₁,0)
    rw [baseΦ,back]
  · change ContDiffAt ℝ ∞ (fun c => Ψ.symm (Φ c)) θ₀
    exact s₁.comp θ₀ sΦ
  · change ContDiffAt ℝ ∞ (fun y => Φ.symm (Ψ y)) (v₁,0)
    exact s₂.comp (v₁,(0:ℝ)) sΨ
  · intro c hc
    have right : Ψ (Ψ.symm (Φ c)) = Φ c := Ψ.right_inv hc.2
    have read := wedgeMap_mem_iff (ℓ:=fderiv ℝ k v₁) (v₁:=v₁) (p:=p) (J:=J) he c
    change (Ψ.symm (Φ c)).2 = _ ∧ (Ψ.symm (Φ c) ∈ _ ↔ _) ∧ (Ψ.symm (Φ c) ∈ _ ↔ _) ∧
      (Ψ.symm (Φ c) ∈ _ ↔ _) ∧ (Ψ.symm (Φ c) ∈ _ ↔ _)
    rw [mat,tubes,ends,faces,←depth,right,valΦ]
    exact ⟨rfl,read⟩

/-- The calibration read on the two sheets. For a rim direction `θ` and
square-root coordinates `z` of the reference, the point `place p θ z` is
mapped into the material at depth `z.2`. It lies in the new tube exactly
when `z.1 ≥ 0`, which is the sheet of the middle disk read by `plus`, in the
new end exactly when `z.1 ≤ 0`, which is the sheet of the end read by
`minus`, and on the new face exactly when `z.1 = 0`. -/
theorem exists_wedge_calibration_sheets {k : H → ℝ} {v₁ : H} (smooth : ContDiffAt ℝ ∞ k v₁)
    (zero : k v₁ = 0) (regular : fderiv ℝ k v₁ ≠ 0) {p θ₀ : X} (hp : ‖p‖ = 1)
    (unit : ‖θ₀‖ = 1) (orth : ⟪p,θ₀⟫_ℝ = 0)
    (dim : Module.finrank ℝ X = Module.finrank ℝ H + 1) :
    ∃ 𝒦 : OpenPartialHomeomorph X (H × ℝ), θ₀ ∈ 𝒦.source ∧ 𝒦 θ₀ = (v₁,0) ∧
      ContDiffAt ℝ ∞ 𝒦 θ₀ ∧ ContDiffAt ℝ ∞ 𝒦.symm (v₁,0) ∧
      (∀ (θ : X) (z : Half), ‖θ‖ = 1 → ⟪p,θ⟫_ℝ = 0 → place p θ z ∈ 𝒦.source →
        𝒦 (place p θ z) ∈ (material : Set (H × ℝ)) ∧ (𝒦 (place p θ z)).2 = -z.2.val ∧
        (𝒦 (place p θ z) ∈ recutTube k ↔ 0 ≤ z.1) ∧
        (𝒦 (place p θ z) ∈ recutEnd k ↔ z.1 ≤ 0) ∧
        (𝒦 (place p θ z) ∈ recutFace k ↔ z.1 = 0)) ∧
      ∀ (θ : X) (q : Half), ‖θ‖ = 1 → ⟪p,θ⟫_ℝ = 0 → place p θ (plus q) ∈ 𝒦.source →
        place p θ (minus q) ∈ 𝒦.source →
        𝒦 (place p θ (plus q)) ∈ recutTube k ∧ 𝒦 (place p θ (minus q)) ∈ recutEnd k ∧
        (𝒦 (place p θ (plus q)) = 𝒦 (place p θ (minus q)) ↔ q.2.val = 0 ∧ q.1 ≤ 0) := by
  obtain ⟨𝒦,src,base,s𝒦,sInv,read⟩ :=
    exists_wedge_calibration smooth zero regular hp unit orth dim
  have sheet (θ : X) (z : Half) (uθ : ‖θ‖ = 1) (oθ : ⟪p,θ⟫_ℝ = 0)
      (mem : place p θ z ∈ 𝒦.source) :
      𝒦 (place p θ z) ∈ (material : Set (H × ℝ)) ∧ (𝒦 (place p θ z)).2 = -z.2.val ∧
        (𝒦 (place p θ z) ∈ recutTube k ↔ 0 ≤ z.1) ∧
        (𝒦 (place p θ z) ∈ recutEnd k ↔ z.1 ≤ 0) ∧
        (𝒦 (place p θ z) ∈ recutFace k ↔ z.1 = 0) := by
    obtain ⟨d,m,t,en,f⟩ := read _ mem
    have y0 : (0:ℝ) ≤ z.2.val := z.2.property
    have big : 1 ≤ ‖perp p (place p θ z)‖ := by
      rw [norm_perp_place hp uθ oθ]
      linarith
    rw [inner_place hp oθ] at t en f
    refine ⟨m.mpr big,?_,?_,?_,?_⟩
    · rw [d,norm_perp_place hp uθ oθ]
      ring
    · exact t.trans ⟨fun h => h.1,fun h => ⟨h,big⟩⟩
    · exact en.trans ⟨fun h => h.1,fun h => ⟨h,big⟩⟩
    · exact f.trans ⟨fun h => h.1,fun h => ⟨h,big⟩⟩
  refine ⟨𝒦,src,base,s𝒦,sInv,sheet,?_⟩
  intro θ q uθ oθ memPlus memMinus
  obtain ⟨-,-,tube,-,-⟩ := sheet θ (plus q) uθ oθ memPlus
  obtain ⟨-,-,-,en,-⟩ := sheet θ (minus q) uθ oθ memMinus
  refine ⟨tube.mpr (BridgeSpine.TubeFaces.LocalRim.plus_fst_nonneg q),
    en.mpr (BridgeSpine.TubeFaces.LocalRim.minus_fst_nonpos q),?_⟩
  constructor
  · intro eq
    have same : place p θ (plus q) = place p θ (minus q) := 𝒦.injOn memPlus memMinus eq
    have x := congrArg (fun c : X => ⟪p,c⟫_ℝ) same
    simp only [inner_place hp oθ] at x
    have flip : (minus q).1 = -(plus q).1 := rfl
    have z : (plus q).1 = 0 := by linarith
    exact BridgeSpine.TubeFaces.LocalRim.ray_of_plus_fst_eq_zero z
  · rintro ⟨flat,neg⟩
    have shape : q = (q.1,⟨0,le_refl (0:ℝ)⟩) := Prod.ext rfl (Subtype.ext flat)
    rw [shape,BridgeSpine.TubeFaces.LocalRim.plus_eq_minus_of_nonpos _ neg]

end ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration
