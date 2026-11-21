import ExtendibilityPaper.SectionNine.BridgeSpineAngularMark

/-! Filling a round hole through an arbitrary diffeomorphism of its sphere.

A body `M` of the ambient space has a round hole: it does not meet the open
ball of radius `a` about `c`. A cap, the closed ball of radius `a` about
`c`, is glued to `M` along the sphere by an arbitrary diffeomorphism `φ` of
the unit sphere: the point of the cap in the direction `n` is identified
with the point of `M` in the direction `φ n`. Nothing is assumed about
`φ`. It need not be isotopic to the identity or to an orthogonal map.

Abstract gluing and ambient matching are different. The inclusions of the
cap and of `M` in the ambient space respect the identification only when
`φ` is the identity (`inclusions_respect_seam_iff`). The abstract glued
space `CapGlue` is the quotient of the disjoint union.

The radial extension `capShift c φ` of `φ` about `c` is a homeomorphism of
the ambient space which preserves every sphere about `c`, acts on each of
them by `φ`, and is smooth with injective differential off `c`. Moving `M`
by `capShift c φ.symm` and including the cap by the identity respects the
identification. The resulting map `capFill` descends to an injective
continuous map of `CapGlue` onto the ambient set

  `closedBall c a ∪ capShift c φ.symm '' M = capShift c φ.symm '' (closedBall c a ∪ M)`,

an embedding when `M` is compact. On each piece it is smooth with injective
differential, and on both sides of the seam it maps the radial segment in
the direction glued to `n` onto the radial segment in the direction `n`.
So for the product collars of the two sides the glued smooth structure is
the ambient one of the filled set. The twist `φ` is absorbed by the body:
every other boundary component of `M`, at any distance, is moved by the
radial extension. Only the smooth structure at the single point `c` of the
untwisted filled body is changed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

/-! ### The radial extension about a center -/

/-- The radial extension of a diffeomorphism of the unit sphere about the
center `c`. -/
def capShift (c : Ambient d) (φ : SphereMark d) (v : Ambient d) : Ambient d :=
  c + radialMark φ (v - c)

variable {c : Ambient d} {φ : SphereMark d}

theorem radialMark_zero (φ : SphereMark d) : radialMark φ (0 : Ambient d) = 0 := by
  simp [radialMark]

theorem capShift_center : capShift c φ c = c := by
  rw [capShift,sub_self,radialMark_zero,add_zero]

/-- Every sphere about the center is preserved. -/
theorem dist_capShift (v : Ambient d) : dist (capShift c φ v) c = dist v c := by
  rw [dist_eq_norm,dist_eq_norm,capShift,add_sub_cancel_left,norm_radialMark]

theorem capShift_symm_capShift (v : Ambient d) : capShift c φ.symm (capShift c φ v) = v := by
  rw [capShift,capShift,add_sub_cancel_left,radialMark_inverse]
  abel

theorem capShift_capShift_symm (v : Ambient d) : capShift c φ (capShift c φ.symm v) = v :=
  capShift_symm_capShift (φ:=φ.symm) v

/-- On the sphere of radius `r` the radial extension is `φ`. -/
theorem capShift_polar (n : RoundBall.Boundary d) {r : ℝ} (hr : 0 < r) :
    capShift c φ (c + r • n.val) = c + r • (φ n : Ambient d) := by
  rw [capShift,add_sub_cancel_left,radialMark_on_sphere φ n hr]

theorem capShift_ne {v : Ambient d} (h : v ≠ c) : capShift c φ v ≠ c := by
  intro e
  have := dist_capShift (c:=c) (φ:=φ) v
  rw [e,dist_self] at this
  exact h (dist_eq_zero.mp this.symm)

/-- The radial extension is smooth off the center. -/
theorem contDiffAt_capShift {v : Ambient d} (h : v ≠ c) : ContDiffAt ℝ ∞ (capShift c φ) v :=
  contDiffAt_const.add (ContDiffAt.comp (g:=radialMark φ) (f:=fun y : Ambient d => y - c) v
    (smooth_radialMark φ (sub_ne_zero.mpr h)) (contDiffAt_id.sub contDiffAt_const))

/-- The differential of the radial extension is injective off the center. -/
theorem fderiv_capShift_injective {v : Ambient d} (h : v ≠ c) :
    Injective (fderiv ℝ (capShift c φ) v) := by
  have d₁ := (contDiffAt_capShift (φ:=φ) h).differentiableAt (by simp)
  have d₂ := (contDiffAt_capShift (φ:=φ.symm) (capShift_ne (φ:=φ) h)).differentiableAt (by simp)
  have comp := d₂.hasFDerivAt.comp v d₁.hasFDerivAt
  have idd : HasFDerivAt (capShift c φ.symm ∘ capShift c φ) (ContinuousLinearMap.id ℝ (Ambient d)) v :=
    (hasFDerivAt_id v).congr_of_eventuallyEq
      (Eventually.of_forall fun y => capShift_symm_capShift y)
  have eq := comp.unique idd
  have val (x : Ambient d) :
      fderiv ℝ (capShift c φ.symm) (capShift c φ v) (fderiv ℝ (capShift c φ) v x) = x := by
    have := DFunLike.congr_fun eq x
    simpa using this
  intro x y e
  rw [←val x,e,val y]

theorem continuous_radialMark (φ : SphereMark d) : Continuous (radialMark φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst h
    change Tendsto (radialMark φ) (𝓝 0) (𝓝 (radialMark φ 0))
    rw [radialMark_zero,tendsto_zero_iff_norm_tendsto_zero]
    have t := (continuous_norm (E:=Ambient d)).tendsto 0
    rw [norm_zero] at t
    exact t.congr fun y => (norm_radialMark φ y).symm
  · exact (smooth_radialMark φ h).continuousAt

theorem continuous_capShift (c : Ambient d) (φ : SphereMark d) : Continuous (capShift c φ) :=
  continuous_const.add ((continuous_radialMark φ).comp (continuous_id.sub continuous_const))

/-- The radial extension is a homeomorphism of the ambient space. -/
def capShiftHomeomorph (c : Ambient d) (φ : SphereMark d) : Ambient d ≃ₜ Ambient d where
  toFun := capShift c φ
  invFun := capShift c φ.symm
  left_inv := capShift_symm_capShift
  right_inv := capShift_capShift_symm
  continuous_toFun := continuous_capShift c φ
  continuous_invFun := continuous_capShift c φ.symm

theorem capShift_injective (c : Ambient d) (φ : SphereMark d) : Injective (capShift c φ) :=
  (capShiftHomeomorph c φ).injective

theorem capShift_mem_closedBall {v : Ambient d} {r : ℝ} :
    capShift c φ v ∈ closedBall c r ↔ v ∈ closedBall c r := by
  rw [mem_closedBall,mem_closedBall,dist_capShift]

theorem capShift_mem_ball {v : Ambient d} {r : ℝ} :
    capShift c φ v ∈ ball c r ↔ v ∈ ball c r := by
  rw [mem_ball,mem_ball,dist_capShift]

/-- Every closed ball about the center is mapped onto itself. -/
theorem capShift_image_closedBall (r : ℝ) : capShift c φ '' closedBall c r = closedBall c r := by
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact capShift_mem_closedBall.mpr hv
  · intro v hv
    exact ⟨capShift c φ.symm v,capShift_mem_closedBall.mpr hv,capShift_capShift_symm v⟩

/-! ### The abstract gluing -/

section Glue
variable (c : Ambient d) (a : ℝ) (φ : SphereMark d) (M : Set (Ambient d))

/-- The point of the cap in the direction `n` is glued to the point of the
body in the direction `φ n`. -/
inductive CapSeam : (↥(closedBall c a) ⊕ ↥M) → (↥(closedBall c a) ⊕ ↥M) → Prop
  | glue (n : RoundBall.Boundary d) (hx : c + a • n.val ∈ closedBall c a)
      (hy : c + a • (φ n : Ambient d) ∈ M) : CapSeam (Sum.inl ⟨_,hx⟩) (Sum.inr ⟨_,hy⟩)

/-- The abstract space obtained by gluing the cap to the body. -/
abbrev CapGlue : Type := Quot (CapSeam c a φ M)

/-- The cap by its inclusion and the body by the inverse radial
extension. -/
def capFill : (↥(closedBall c a) ⊕ ↥M) → Ambient d :=
  Sum.elim (fun x => x.val) (fun y => capShift c φ.symm y.val)

end Glue

variable {a : ℝ} {M : Set (Ambient d)}

/-- The filling respects the gluing. -/
theorem capFill_seam (ha : 0 < a) {p q : ↥(closedBall c a) ⊕ ↥M} (r : CapSeam c a φ M p q) :
    capFill c a φ M p = capFill c a φ M q := by
  obtain ⟨n,hx,hy⟩ := r
  change c + a • n.val = capShift c φ.symm (c + a • (φ n : Ambient d))
  rw [capShift_polar (φ n) ha,Diffeomorph.symm_apply_apply]

/-- A point of the cap is glued to a point of the body exactly when it is
on the sphere and the point of the body is its image under the radial
extension. -/
theorem capSeam_iff (ha : 0 < a) (x : ↥(closedBall c a)) (y : ↥M) :
    CapSeam c a φ M (Sum.inl x) (Sum.inr y) ↔ dist x.val c = a ∧ y.val = capShift c φ x.val := by
  constructor
  · intro r
    cases r with
    | glue n hx hy =>
      constructor
      · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,
          mem_sphere_zero_iff_norm.mp n.property,mul_one]
      · exact (capShift_polar n ha).symm
  · rintro ⟨hd,hy⟩
    have norm : ‖x.val - c‖ = a := by rw [←dist_eq_norm,hd]
    have radial := radial_unitDirection (x.val - c)
    rw [norm] at radial
    have point : x.val = c + a • (unitDirection (x.val - c) : Ambient d) := by
      rw [radial]
      abel
    have image : y.val = c + a • (φ (unitDirection (x.val - c)) : Ambient d) := by
      rw [hy]
      conv_lhs => rw [point]
      exact capShift_polar _ ha
    have ex : x = ⟨c + a • (unitDirection (x.val - c) : Ambient d),point ▸ x.property⟩ :=
      Subtype.ext point
    have ey : y = ⟨c + a • (φ (unitDirection (x.val - c)) : Ambient d),image ▸ y.property⟩ :=
      Subtype.ext image
    rw [ex,ey]
    exact CapSeam.glue _ _ _

/-- Two points with the same filling are equal in the glued space. -/
theorem quot_eq_of_capFill_eq (ha : 0 < a) (hole : Disjoint M (ball c a))
    {p q : ↥(closedBall c a) ⊕ ↥M} (e : capFill c a φ M p = capFill c a φ M q) :
    Quot.mk (CapSeam c a φ M) p = Quot.mk _ q := by
  have cross (x : ↥(closedBall c a)) (y : ↥M) (e : x.val = capShift c φ.symm y.val) :
      Quot.mk (CapSeam c a φ M) (Sum.inl x) = Quot.mk _ (Sum.inr y) := by
    apply Quot.sound
    rw [capSeam_iff ha]
    have same : dist x.val c = dist y.val c := by rw [e,dist_capShift]
    have le : dist x.val c ≤ a := mem_closedBall.mp x.property
    have ge : a ≤ dist y.val c := by
      by_contra h
      exact disjoint_left.mp hole y.property (mem_ball.mpr (not_le.mp h))
    exact ⟨le_antisymm le (same ▸ ge),by rw [e,capShift_capShift_symm]⟩
  rcases p with x | y <;> rcases q with x' | y'
  · exact congrArg _ (congrArg Sum.inl (Subtype.ext e))
  · exact cross x y' e
  · exact (cross x' y e.symm).symm
  · exact congrArg _ (congrArg Sum.inr (Subtype.ext (capShift_injective c φ.symm e)))

/-- The image of the filling: the cap and the moved body. -/
theorem range_capFill : range (capFill c a φ M) = closedBall c a ∪ capShift c φ.symm '' M := by
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    rcases p with x | y
    · exact Or.inl x.property
    · exact Or.inr ⟨y.val,y.property,rfl⟩
  · rintro v (hv | ⟨y,hy,rfl⟩)
    · exact ⟨Sum.inl ⟨v,hv⟩,rfl⟩
    · exact ⟨Sum.inr ⟨y,hy⟩,rfl⟩

/-- The filled set is the untwisted filled body moved by the radial
extension. -/
theorem filled_eq_image :
    closedBall c a ∪ capShift c φ.symm '' M = capShift c φ.symm '' (closedBall c a ∪ M) := by
  rw [image_union,capShift_image_closedBall]

theorem continuous_capFill : Continuous (capFill c a φ M) :=
  Continuous.sumElim continuous_subtype_val
    ((continuous_capShift c φ.symm).comp continuous_subtype_val)

/-- The filling on the glued space. -/
def capFillMap (ha : 0 < a) : CapGlue c a φ M → Ambient d :=
  Quot.lift (capFill c a φ M) (fun _ _ r => capFill_seam ha r)

theorem continuous_capFillMap (ha : 0 < a) : Continuous (capFillMap (φ:=φ) (M:=M) (c:=c) ha) :=
  continuous_quot_lift _ continuous_capFill

theorem capFillMap_injective (ha : 0 < a) (hole : Disjoint M (ball c a)) :
    Injective (capFillMap (φ:=φ) (M:=M) (c:=c) ha) := by
  intro p q
  induction p using Quot.inductionOn with | _ p => ?_
  induction q using Quot.inductionOn with | _ q => ?_
  exact quot_eq_of_capFill_eq ha hole

theorem range_capFillMap (ha : 0 < a) :
    range (capFillMap (φ:=φ) (M:=M) (c:=c) ha) = closedBall c a ∪ capShift c φ.symm '' M := by
  rw [←range_capFill]
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using Quot.inductionOn with | _ p => exact ⟨p,rfl⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨Quot.mk _ p,rfl⟩

/-- For a compact body the glued space is embedded in the ambient space
with image the filled set. -/
theorem isClosedEmbedding_capFillMap (ha : 0 < a) (hole : Disjoint M (ball c a))
    (compact : IsCompact M) : IsClosedEmbedding (capFillMap (φ:=φ) (M:=M) (c:=c) ha) := by
  have : CompactSpace ↥(closedBall c a) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall c a)
  have : CompactSpace ↥M := isCompact_iff_compactSpace.mp compact
  exact (continuous_capFillMap ha).isClosedEmbedding (capFillMap_injective ha hole)

/-! ### The pieces and the collars -/

/-- On the body the filling is smooth with injective differential. -/
theorem capFill_body_regular (ha : 0 < a) (hole : Disjoint M (ball c a)) {y : Ambient d}
    (hy : y ∈ M) :
    ContDiffAt ℝ ∞ (capShift c φ.symm) y ∧ Injective (fderiv ℝ (capShift c φ.symm) y) := by
  have ne : y ≠ c := by
    rintro rfl
    exact disjoint_left.mp hole hy (mem_ball_self ha)
  exact ⟨contDiffAt_capShift ne,fderiv_capShift_injective ne⟩

/-- The collar of the body: the radial segment of the body in the direction
glued to `n` is mapped onto the radial segment in the direction `n`, at the
same radius. Together with the inclusion of the cap this is one radial
line across the seam. -/
theorem capFill_body_collar (n : RoundBall.Boundary d) {r : ℝ} (hr : 0 < r)
    (hy : c + r • (φ n : Ambient d) ∈ M) :
    capFill c a φ M (Sum.inr ⟨_,hy⟩) = c + r • n.val := by
  change capShift c φ.symm (c + r • (φ n : Ambient d)) = _
  rw [capShift_polar (φ n) hr,Diffeomorph.symm_apply_apply]

theorem capFill_cap_collar (x : ↥(closedBall c a)) : capFill c a φ M (Sum.inl x) = x.val := rfl

/-! ### Abstract gluing against ambient matching -/

/-- The two inclusions respect the gluing only for the identity of the
sphere. -/
theorem inclusions_respect_seam_iff (ha : 0 < a) (rim : sphere c a ⊆ M) :
    (∀ p q : ↥(closedBall c a) ⊕ ↥M, CapSeam c a φ M p q →
      Sum.elim (fun x => x.val) (fun y => y.val) p = Sum.elim (fun x => x.val) (fun y => y.val) q) ↔
      ∀ n : RoundBall.Boundary d, φ n = n := by
  have unit (n : RoundBall.Boundary d) : ‖(n : Ambient d)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp n.property
  have onSphere (n : RoundBall.Boundary d) : c + a • n.val ∈ sphere c a := by
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,unit,
      mul_one]
  constructor
  · intro h n
    have eq := h _ _ (CapSeam.glue (φ:=φ) (M:=M) n (sphere_subset_closedBall (onSphere n))
      (rim (onSphere (φ n))))
    change c + a • n.val = c + a • (φ n : Ambient d) at eq
    exact Subtype.ext (smul_right_injective _ ha.ne' (add_left_cancel eq)).symm
  · intro h p q r
    obtain ⟨n,hx,hy⟩ := r
    change c + a • n.val = c + a • (φ n : Ambient d)
    rw [h n]

/-! ### A round body with a second hole -/

/-- Filling one hole of a round body with two round holes: the glued space
is the image, under the radial extension about the filled hole, of the round
body with the other hole only. The outer sphere and the other hole are moved
by the radial extension. -/
theorem filled_round_body {R : ℝ} {c₂ : Ambient d} {a₂ : ℝ}
    (inside : closedBall c a ⊆ closedBall (0 : Ambient d) R)
    (apart : Disjoint (closedBall c a) (ball c₂ a₂)) :
    closedBall c a ∪ capShift c φ.symm '' (closedBall (0 : Ambient d) R \ (ball c a ∪ ball c₂ a₂)) =
      capShift c φ.symm '' (closedBall (0 : Ambient d) R \ ball c₂ a₂) := by
  rw [filled_eq_image]
  congr 1
  ext v
  constructor
  · rintro (hv | ⟨hv,out⟩)
    · exact ⟨inside hv,fun h => disjoint_left.mp apart hv h⟩
    · exact ⟨hv,fun h => out (Or.inr h)⟩
  · rintro ⟨hv,out⟩
    by_cases h : v ∈ ball c a
    · exact Or.inl (ball_subset_closedBall h)
    · exact Or.inr ⟨hv,fun k => k.elim h out⟩

/-- With the filled hole at the center of the round body, the outer sphere
is preserved: the glued space is the round ball without the image of the
other hole under the radial extension. -/
theorem filled_concentric_body {R : ℝ} {c₂ : Ambient d} {a₂ : ℝ} {ψ : SphereMark d} (hR : a ≤ R)
    (apart : Disjoint (closedBall (0 : Ambient d) a) (ball c₂ a₂)) :
    closedBall (0 : Ambient d) a ∪ capShift 0 ψ.symm ''
        (closedBall (0 : Ambient d) R \ (ball 0 a ∪ ball c₂ a₂)) =
      closedBall (0 : Ambient d) R \ capShift 0 ψ.symm '' ball c₂ a₂ := by
  have inj : Injective (fun v : Ambient d => capShift 0 ψ.symm v) := capShift_injective 0 ψ.symm
  rw [filled_round_body (closedBall_subset_closedBall hR) apart]
  change (fun v : Ambient d => capShift 0 ψ.symm v) '' _ = _
  rw [image_sdiff inj]
  change capShift 0 ψ.symm '' closedBall (0 : Ambient d) R \ _ = _
  rw [capShift_image_closedBall]

/-! ### A round shell: the complete case of one hole -/

/-- A round shell capped along its inner sphere through an arbitrary
diffeomorphism of the sphere is the round ball. The glued space is embedded
in the ambient space with image the closed ball of the outer radius. -/
theorem shell_capped_eq_ball {R : ℝ} (ha : 0 < a) (hR : a ≤ R) :
    IsClosedEmbedding (capFillMap (φ:=φ) (M:=closedBall c R \ ball c a) (c:=c) ha) ∧
      range (capFillMap (φ:=φ) (M:=closedBall c R \ ball c a) (c:=c) ha) = closedBall c R := by
  have hole : Disjoint (closedBall c R \ ball c a) (ball c a) :=
    disjoint_left.mpr fun _ h k => h.2 k
  refine ⟨isClosedEmbedding_capFillMap ha hole
    ((isCompact_closedBall c R).diff isOpen_ball),?_⟩
  rw [range_capFillMap,filled_eq_image]
  have fill : closedBall c a ∪ (closedBall c R \ ball c a) = closedBall c R := by
    ext v
    constructor
    · rintro (h | h)
      · exact closedBall_subset_closedBall hR h
      · exact h.1
    · intro h
      by_cases k : v ∈ ball c a
      · exact Or.inl (ball_subset_closedBall k)
      · exact Or.inr ⟨h,k⟩
  rw [fill,capShift_image_closedBall]

/-- In the capped shell the twist is on the outer sphere: the point of the
outer sphere of the shell in the direction `φ n` is the point of the round
ball in the direction `n`. -/
theorem shell_capped_outer {R : ℝ} (ha : 0 < a) (hR : a ≤ R) (n : RoundBall.Boundary d) :
    ∃ hy : c + R • (φ n : Ambient d) ∈ closedBall c R \ ball c a,
      capFill c a φ (closedBall c R \ ball c a) (Sum.inr ⟨_,hy⟩) = c + R • n.val := by
  have hRpos : 0 < R := ha.trans_le hR
  have dist' : dist (c + R • (φ n : Ambient d)) c = R := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hRpos.le,
      mem_sphere_zero_iff_norm.mp (φ n).property,mul_one]
  have hy : c + R • (φ n : Ambient d) ∈ closedBall c R \ ball c a :=
    ⟨mem_closedBall.mpr dist'.le,fun h => by
      have := mem_ball.mp h
      rw [dist'] at this
      linarith⟩
  exact ⟨hy,capFill_body_collar n hRpos hy⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.capShiftHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.fderiv_capShift_injective,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.capSeam_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.isClosedEmbedding_capFillMap,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.range_capFillMap,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.capFill_body_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.inclusions_respect_seam_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.filled_round_body,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.filled_concentric_body,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.shell_capped_eq_ball,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.shell_capped_outer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
