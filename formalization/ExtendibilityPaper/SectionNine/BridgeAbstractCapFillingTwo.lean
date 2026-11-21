import ExtendibilityPaper.SectionNine.BridgeAbstractCapFillingMatcher

/-! Two caps on a round body with two round holes.

The body is the closed ball of radius `R` about the center without the open
ball of radius `a` about the center and without the open ball of radius `a₂`
about `c₂`. The two caps are the closed balls of these radii. Each cap is
glued to the body along its sphere through an arbitrary diffeomorphism of
the sphere: the point of the cap in the direction `n` is glued to the point
of the body in the direction `φᵢ n`. The product collars are the radial
ones, so that the collar coordinates `(s,n)` across the seam of a cap about
`c` are

  the point `c + s • n` of the cap,          for `s` at most the radius,
  the point `c + s • φᵢ n` of the body,      for `s` at least the radius.

The glued space is mapped onto the closed ball of radius `R` by

  `capOne`   on the first cap,   `x ↦ capShift 0 φ₂.symm (A x)`,
  `capTwo`   on the second cap,  `y ↦ shrink R (y - c₂)`,
  `bodyMap`  on the body,        `v ↦ capShift 0 φ₂.symm (A (capShift 0 φ₁.symm v))`,

where `A` is the marked matcher of the moved second hole. Each of the three
maps is smooth with injective differential, and in the collar coordinates of
either seam the glued map is one such map: `capOne (s • n)` for all `s > 0`
at the first seam, `capTwo (c₂ + s • n)` for `0 < s ≤ r` at the second, with
`r` larger than the radius of the second cap.

A map which respects the two seams need not have this property. The map
`twoPre` below, in which the second cap enters through the radial extension
about `c₂`, respects both seams and is a homeomorphism of the glued space
onto the round ball, yet on the second cap it is not differentiable at the
center. The matcher is what makes the composition smooth there: it reads
the moved collar of the second hole, point by point, in a radial model about
the center, and then the second radial extension about the center
untwists the second cap. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

/-! ### Radial extensions about the center -/

theorem capShift_zero_polar (φ : SphereMark d) (n : RoundBall.Boundary d) {s : ℝ} (hs : 0 < s) :
    capShift 0 φ (s • n.val) = s • (φ n : Ambient d) := by
  have h := capShift_polar (c:=(0 : Ambient d)) (φ:=φ) n hs
  rwa [zero_add,zero_add] at h

theorem norm_capShift_zero (φ : SphereMark d) (v : Ambient d) : ‖capShift 0 φ v‖ = ‖v‖ := by
  have h := dist_capShift (c:=(0 : Ambient d)) (φ:=φ) v
  rwa [dist_zero_right,dist_zero_right] at h

/-- The radial model commutes with the radial extension about the center. -/
theorem capShift_shrink {R : ℝ} (hR : 0 < R) (φ : SphereMark d) (x : Ambient d) :
    capShift 0 φ (shrink R x) = shrink R (capShift 0 φ x) := by
  by_cases h : x = 0
  · subst h
    rw [shrink_zero,capShift_center,shrink_zero]
  · have pos : 0 < ‖x‖ := norm_pos_iff.mpr h
    have polar (n : RoundBall.Boundary d) :
        capShift 0 φ (shrink R (‖x‖ • n.val)) = shrink R (capShift 0 φ (‖x‖ • n.val)) := by
      rw [shrink_polar n pos.le,capShift_zero_polar φ n (shrinkRadius_pos hR pos),
        capShift_zero_polar φ n pos,shrink_polar (φ n) pos.le]
    have h := polar (unitDirection x)
    rwa [radial_unitDirection] at h

/-! ### Differentials -/

omit [NeZero d] in
theorem fderiv_injective_comp {f g : Ambient d → Ambient d} {x : Ambient d}
    (dg : DifferentiableAt ℝ g (f x)) (df : DifferentiableAt ℝ f x)
    (ig : Injective (fderiv ℝ g (f x))) (jf : Injective (fderiv ℝ f x)) :
    Injective (fderiv ℝ (fun y => g (f y)) x) := by
  have eq : fderiv ℝ (fun y => g (f y)) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
    (dg.hasFDerivAt.comp x df.hasFDerivAt).fderiv
  intro u w h
  rw [eq] at h
  exact jf (ig h)

omit [NeZero d] in
theorem fderiv_diffeomorph_injective (A : Ambient d ≃ₘ[ℝ] Ambient d) (x : Ambient d) :
    Injective (fderiv ℝ A x) := by
  have dA := (A.contDiff.contDiffAt (x:=x)).differentiableAt (by simp)
  have dS := (A.symm.contDiff.contDiffAt (x:=A x)).differentiableAt (by simp)
  have comp := dS.hasFDerivAt.comp x dA.hasFDerivAt
  have idd : HasFDerivAt (A.symm ∘ A) (ContinuousLinearMap.id ℝ (Ambient d)) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => A.symm_apply_apply y)
  have eq := comp.unique idd
  have val (u : Ambient d) : fderiv ℝ A.symm (A x) (fderiv ℝ A x u) = u := by
    have := DFunLike.congr_fun eq u
    simpa using this
  intro u w h
  rw [←val u,h,val w]

/-! ### The matcher as a hypothesis -/

/-- The properties of the marked matcher of the moved second hole. -/
structure IsMarkedMatcher (φ₁ : SphereMark d) (c₂ : Ambient d) (r R : ℝ)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (A : Ambient d ≃ₘ[ℝ] Ambient d) : Prop where
  outer : ∀ x, R ≤ ‖x‖ → A x = O x
  ball : A '' closedBall (0 : Ambient d) R = closedBall (0 : Ambient d) R
  read : ∀ x ∈ closedBall (0 : Ambient d) r, A (capShift 0 φ₁.symm (c₂ + x)) = shrink R x

theorem exists_isMarkedMatcher (φ₁ : SphereMark d) {c₂ : Ambient d} {r R : ℝ} (hr : 0 < r)
    (off : r < ‖c₂‖) (inside : ‖c₂‖ + r < R) :
    ∃ (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (A : Ambient d ≃ₘ[ℝ] Ambient d),
      IsMarkedMatcher φ₁ c₂ r R O A := by
  obtain ⟨O,A,outer,ball,read⟩ := exists_marked_hole_matcher φ₁ hr off inside
  exact ⟨O,A,outer,ball,read⟩

/-! ### The pieces, the two seams and the maps -/

section Two
variable (φ₁ φ₂ : SphereMark d) (c₂ : Ambient d) (a a₂ R : ℝ)

/-- The round body with two round holes. -/
def holed : Set (Ambient d) := closedBall (0 : Ambient d) R \ (ball 0 a ∪ ball c₂ a₂)

/-- The two caps and the body. -/
abbrev TwoPieces : Type :=
  (↥(closedBall (0 : Ambient d) a) ⊕ ↥(closedBall c₂ a₂)) ⊕ ↥(holed c₂ a a₂ R)

/-- The two seams: each is the original gluing of one cap to the body. -/
inductive TwoSeam : TwoPieces c₂ a a₂ R → TwoPieces c₂ a a₂ R → Prop
  | first {x : ↥(closedBall (0 : Ambient d) a)} {v : ↥(holed c₂ a a₂ R)} :
      CapSeam 0 a φ₁ (holed c₂ a a₂ R) (Sum.inl x) (Sum.inr v) →
        TwoSeam (Sum.inl (Sum.inl x)) (Sum.inr v)
  | second {y : ↥(closedBall c₂ a₂)} {v : ↥(holed c₂ a a₂ R)} :
      CapSeam c₂ a₂ φ₂ (holed c₂ a a₂ R) (Sum.inl y) (Sum.inr v) →
        TwoSeam (Sum.inl (Sum.inr y)) (Sum.inr v)

/-- The abstract space obtained by gluing both caps to the body. -/
abbrev TwoGlue : Type := Quot (TwoSeam φ₁ φ₂ c₂ a a₂ R)

variable (A : Ambient d ≃ₘ[ℝ] Ambient d)

/-- The map on the first cap. -/
def capOne (x : Ambient d) : Ambient d := capShift 0 φ₂.symm (A x)

/-- The map on the second cap. -/
def capTwo (y : Ambient d) : Ambient d := shrink R (y - c₂)

/-- The map on the body. -/
def bodyMap (v : Ambient d) : Ambient d := capShift 0 φ₂.symm (A (capShift 0 φ₁.symm v))

/-- The map on the three pieces. -/
def twoFill : TwoPieces c₂ a a₂ R → Ambient d :=
  Sum.elim (Sum.elim (fun x => capOne φ₂ A x.val) (fun y => capTwo c₂ R y.val))
    (fun v => bodyMap φ₁ φ₂ A v.val)

/-- The map before the matcher: the first cap by its inclusion, the body by
the first radial extension, and the second cap through the radial extension
about its own center. It respects both seams, and on the second cap it is
not differentiable at the center. -/
def twoPre : TwoPieces c₂ a a₂ R → Ambient d :=
  Sum.elim (Sum.elim (fun x => x.val) (fun y => capShift 0 φ₁.symm (capShift c₂ φ₂ y.val)))
    (fun v => capShift 0 φ₁.symm v.val)

end Two

variable {φ₁ φ₂ : SphereMark d} {c₂ : Ambient d} {a a₂ r R : ℝ}
  {O : Ambient d ≃ₗᵢ[ℝ] Ambient d} {A : Ambient d ≃ₘ[ℝ] Ambient d}

theorem bodyMap_eq (v : Ambient d) :
    bodyMap φ₁ φ₂ A v = capOne φ₂ A (capShift 0 φ₁.symm v) := rfl

/-! ### The exact comparison at the second seam -/

/-- On the whole neighborhood of the second hole read by the matcher, the
map on the body after the radial extension about `c₂` is the map on the
second cap. -/
theorem bodyMap_capShift (hR : 0 < R) (hA : IsMarkedMatcher φ₁ c₂ r R O A) {y : Ambient d}
    (hy : y ∈ closedBall c₂ r) : bodyMap φ₁ φ₂ A (capShift c₂ φ₂ y) = capTwo c₂ R y := by
  have small : radialMark φ₂ (y - c₂) ∈ closedBall (0 : Ambient d) r := by
    rw [mem_closedBall_zero_iff,norm_radialMark,←dist_eq_norm]
    exact mem_closedBall.mp hy
  have mark : radialMark φ₂ (y - c₂) = capShift 0 φ₂ (y - c₂) := by
    rw [capShift,sub_zero,zero_add]
  change capShift 0 φ₂.symm (A (capShift 0 φ₁.symm (c₂ + radialMark φ₂ (y - c₂)))) =
    shrink R (y - c₂)
  rw [hA.read _ small,mark,←capShift_shrink hR,capShift_symm_capShift]

omit [NeZero d] in
theorem capTwo_polar (n : RoundBall.Boundary d) {s : ℝ} (hs : 0 ≤ s) :
    capTwo c₂ R (c₂ + s • n.val) = shrinkRadius R s • n.val := by
  rw [capTwo,add_sub_cancel_left,shrink_polar n hs]

/-- The collar of the second seam: in the collar coordinates the glued map
is the map on the second cap, up to the radius `r`. -/
theorem second_collar (hR : 0 < R) (hA : IsMarkedMatcher φ₁ c₂ r R O A)
    (n : RoundBall.Boundary d) {s : ℝ} (hs : 0 < s) (le : s ≤ r) :
    bodyMap φ₁ φ₂ A (c₂ + s • (φ₂ n : Ambient d)) = capTwo c₂ R (c₂ + s • n.val) := by
  rw [←capShift_polar (c:=c₂) (φ:=φ₂) n hs]
  apply bodyMap_capShift hR hA
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le,
    mem_sphere_zero_iff_norm.mp n.property,mul_one]
  exact le

/-- The collar of the first seam: in the collar coordinates the glued map is
the map on the first cap, at every radius. -/
theorem first_collar (n : RoundBall.Boundary d) {s : ℝ} (hs : 0 < s) :
    bodyMap φ₁ φ₂ A (s • (φ₁ n : Ambient d)) = capOne φ₂ A (s • n.val) := by
  rw [bodyMap_eq,capShift_zero_polar φ₁.symm (φ₁ n) hs,Diffeomorph.symm_apply_apply]

/-- The outer sphere: the body is moved there by the two radial extensions
and one linear isometry. -/
theorem bodyMap_outer (hR : 0 < R) (hA : IsMarkedMatcher φ₁ c₂ r R O A)
    (n : RoundBall.Boundary d) :
    bodyMap φ₁ φ₂ A (R • n.val) = capShift 0 φ₂.symm (O (R • (φ₁.symm n : Ambient d))) := by
  rw [bodyMap,capShift_zero_polar φ₁.symm n hR,hA.outer]
  rw [norm_smul,Real.norm_of_nonneg hR.le,mem_sphere_zero_iff_norm.mp (φ₁.symm n).property,mul_one]

theorem norm_bodyMap_outer (hA : IsMarkedMatcher φ₁ c₂ r R O A) {v : Ambient d} (hv : ‖v‖ = R) :
    ‖bodyMap φ₁ φ₂ A v‖ = R := by
  have big : R ≤ ‖capShift 0 φ₁.symm v‖ := by rw [norm_capShift_zero,hv]
  rw [bodyMap,norm_capShift_zero,hA.outer _ big,LinearIsometryEquiv.norm_map,norm_capShift_zero,hv]

/-! ### The pieces are smooth with injective differential -/

theorem matcher_zero (hr : 0 ≤ r) (hA : IsMarkedMatcher φ₁ c₂ r R O A) :
    A (capShift 0 φ₁.symm c₂) = 0 := by
  have h := hA.read 0 (mem_closedBall_self hr)
  rwa [add_zero,shrink_zero] at h

/-- The map on the first cap is smooth with injective differential away from
one point, which is at the distance `‖c₂‖` from the center. -/
theorem capOne_regular (hr : 0 ≤ r) (hA : IsMarkedMatcher φ₁ c₂ r R O A) {x : Ambient d}
    (hx : x ≠ capShift 0 φ₁.symm c₂) :
    ContDiffAt ℝ ∞ (capOne φ₂ A) x ∧ Injective (fderiv ℝ (capOne φ₂ A) x) := by
  have ne : A x ≠ 0 := by
    intro h
    exact hx (A.injective (h.trans (matcher_zero hr hA).symm))
  have sA : ContDiffAt ℝ ∞ A x := A.contDiff.contDiffAt
  have sS : ContDiffAt ℝ ∞ (capShift 0 φ₂.symm) (A x) := contDiffAt_capShift ne
  have inj := fderiv_injective_comp (f:=fun y : Ambient d => A y) (g:=capShift 0 φ₂.symm) (x:=x)
    (sS.differentiableAt (by simp)) (sA.differentiableAt (by simp))
    (fderiv_capShift_injective ne) (fderiv_diffeomorph_injective A x)
  exact ⟨ContDiffAt.comp (g:=capShift 0 φ₂.symm) (f:=A) x sS sA,inj⟩

/-- In particular on the whole open ball of radius `‖c₂‖`, which contains
the first cap and a collar of it in the body. -/
theorem capOne_regular_of_norm_lt (hr : 0 ≤ r) (hA : IsMarkedMatcher φ₁ c₂ r R O A)
    {x : Ambient d} (hx : ‖x‖ < ‖c₂‖) :
    ContDiffAt ℝ ∞ (capOne φ₂ A) x ∧ Injective (fderiv ℝ (capOne φ₂ A) x) := by
  apply capOne_regular hr hA
  rintro rfl
  rw [norm_capShift_zero] at hx
  exact lt_irrefl _ hx

omit [NeZero d] in
set_option synthInstance.maxHeartbeats 400000 in
/-- The map on the second cap is smooth with injective differential
everywhere. -/
theorem capTwo_regular (hR : 0 < R) (c₂ : Ambient d) :
    ContDiff ℝ ∞ (capTwo c₂ R) ∧ ∀ y, Injective (fderiv ℝ (capTwo c₂ R) y) := by
  have sT : ContDiff ℝ ∞ fun y : Ambient d => y - c₂ := contDiff_id.sub contDiff_const
  refine ⟨(contDiff_shrink R).comp sT,fun y => ?_⟩
  have shift : HasFDerivAt (fun y : Ambient d => y - c₂) (ContinuousLinearMap.id ℝ (Ambient d)) y :=
    (hasFDerivAt_id y).sub_const c₂
  have inj : Injective (fderiv ℝ (fun y : Ambient d => y - c₂) y) := by
    rw [shift.fderiv]
    exact fun _ _ h => h
  have comp := fderiv_injective_comp (f:=fun y : Ambient d => y - c₂) (g:=shrink R) (x:=y)
    (((contDiff_shrink R).contDiffAt).differentiableAt (by simp)) shift.differentiableAt
    (fderiv_shrink_injective hR _) inj
  exact comp

/-- The map on the body is smooth with injective differential away from the
two centers. -/
theorem bodyMap_regular (hr : 0 ≤ r) (hA : IsMarkedMatcher φ₁ c₂ r R O A) {v : Ambient d}
    (h0 : v ≠ 0) (h2 : v ≠ c₂) :
    ContDiffAt ℝ ∞ (bodyMap φ₁ φ₂ A) v ∧ Injective (fderiv ℝ (bodyMap φ₁ φ₂ A) v) := by
  have ne : capShift 0 φ₁.symm v ≠ capShift 0 φ₁.symm c₂ :=
    fun h => h2 (capShift_injective 0 φ₁.symm h)
  obtain ⟨sC,iC⟩ := capOne_regular (φ₂:=φ₂) hr hA ne
  have sS : ContDiffAt ℝ ∞ (capShift 0 φ₁.symm) v := contDiffAt_capShift h0
  have inj := fderiv_injective_comp (f:=capShift 0 φ₁.symm) (g:=capOne φ₂ A) (x:=v)
    (sC.differentiableAt (by simp)) (sS.differentiableAt (by simp))
    iC (fderiv_capShift_injective h0)
  exact ⟨ContDiffAt.comp (g:=capOne φ₂ A) (f:=capShift 0 φ₁.symm) v sC sS,inj⟩

omit [NeZero d] in
theorem ne_centers_of_mem_holed (ha : 0 < a) (ha₂ : 0 < a₂) {v : Ambient d}
    (hv : v ∈ holed c₂ a a₂ R) : v ≠ 0 ∧ v ≠ c₂ := by
  constructor
  · rintro rfl
    exact hv.2 (Or.inl (mem_ball_self ha))
  · rintro rfl
    exact hv.2 (Or.inr (mem_ball_self ha₂))

/-! ### The glued map -/

/-- The map on the pieces is the map of the first cap after the map before
the matcher. -/
theorem twoFill_eq_pre (hR : 0 < R) (collar : a₂ ≤ r) (hA : IsMarkedMatcher φ₁ c₂ r R O A)
    (p : TwoPieces c₂ a a₂ R) :
    twoFill φ₁ φ₂ c₂ a a₂ R A p = capOne φ₂ A (twoPre φ₁ φ₂ c₂ a a₂ R p) := by
  rcases p with (x | y) | v
  · rfl
  · exact (bodyMap_capShift hR hA (closedBall_subset_closedBall collar y.property)).symm
  · rfl

theorem capOne_injective (φ₂ : SphereMark d) (A : Ambient d ≃ₘ[ℝ] Ambient d) :
    Injective (capOne φ₂ A) :=
  (capShift_injective 0 φ₂.symm).comp A.injective

/-- The map before the matcher respects the two seams and separates all
other points. -/
theorem quot_eq_of_twoPre_eq (ha : 0 < a) (ha₂ : 0 < a₂) (apart : a + a₂ < ‖c₂‖)
    {p q : TwoPieces c₂ a a₂ R}
    (e : twoPre φ₁ φ₂ c₂ a a₂ R p = twoPre φ₁ φ₂ c₂ a a₂ R q) :
    Quot.mk (TwoSeam φ₁ φ₂ c₂ a a₂ R) p = Quot.mk _ q := by
  have cross₁ (x : ↥(closedBall (0 : Ambient d) a)) (v : ↥(holed c₂ a a₂ R))
      (e : x.val = capShift 0 φ₁.symm v.val) :
      Quot.mk (TwoSeam φ₁ φ₂ c₂ a a₂ R) (Sum.inl (Sum.inl x)) = Quot.mk _ (Sum.inr v) := by
    apply Quot.sound
    apply TwoSeam.first
    rw [capSeam_iff ha]
    have same : dist x.val 0 = dist v.val 0 := by rw [e,dist_capShift]
    have le : dist x.val 0 ≤ a := mem_closedBall.mp x.property
    have ge : a ≤ dist v.val 0 := by
      by_contra h
      exact v.property.2 (Or.inl (mem_ball.mpr (not_le.mp h)))
    exact ⟨le_antisymm le (same ▸ ge),by rw [e,capShift_capShift_symm]⟩
  have cross₂ (y : ↥(closedBall c₂ a₂)) (v : ↥(holed c₂ a a₂ R))
      (e : capShift c₂ φ₂ y.val = v.val) :
      Quot.mk (TwoSeam φ₁ φ₂ c₂ a a₂ R) (Sum.inl (Sum.inr y)) = Quot.mk _ (Sum.inr v) := by
    apply Quot.sound
    apply TwoSeam.second
    rw [capSeam_iff ha₂]
    have same : dist y.val c₂ = dist v.val c₂ := by rw [←e,dist_capShift]
    have le : dist y.val c₂ ≤ a₂ := mem_closedBall.mp y.property
    have ge : a₂ ≤ dist v.val c₂ := by
      by_contra h
      exact v.property.2 (Or.inr (mem_ball.mpr (not_le.mp h)))
    exact ⟨le_antisymm le (same ▸ ge),e.symm⟩
  have never (x : ↥(closedBall (0 : Ambient d) a)) (y : ↥(closedBall c₂ a₂))
      (e : x.val = capShift 0 φ₁.symm (capShift c₂ φ₂ y.val)) : False := by
    have nx : ‖x.val‖ ≤ a := mem_closedBall_zero_iff.mp x.property
    have near : ‖capShift c₂ φ₂ y.val - c₂‖ ≤ a₂ := by
      rw [←dist_eq_norm,dist_capShift]
      exact mem_closedBall.mp y.property
    have tri := norm_sub_le (capShift c₂ φ₂ y.val) (capShift c₂ φ₂ y.val - c₂)
    rw [sub_sub_cancel] at tri
    rw [e,norm_capShift_zero] at nx
    linarith
  have inj := capShift_injective (0 : Ambient d) φ₁.symm
  rcases p with (x | y) | v <;> rcases q with (x' | y') | v'
  · exact congrArg _ (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext e)))
  · exact (never x y' e).elim
  · exact cross₁ x v' e
  · exact (never x' y e.symm).elim
  · exact congrArg _ (congrArg Sum.inl (congrArg Sum.inr
      (Subtype.ext (capShift_injective c₂ φ₂ (inj e)))))
  · exact cross₂ y v' (inj e)
  · exact (cross₁ x' v e.symm).symm
  · exact (cross₂ y' v (inj e.symm)).symm
  · exact congrArg _ (congrArg Sum.inr (Subtype.ext (inj e)))

/-- The image of the map before the matcher is the round ball. -/
theorem range_twoPre (ha₂ : 0 < a₂) (apart : a + a₂ < ‖c₂‖)
    (inside : ‖c₂‖ + a₂ ≤ R) :
    range (twoPre φ₁ φ₂ c₂ a a₂ R) = closedBall (0 : Ambient d) R := by
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    rw [mem_closedBall_zero_iff]
    rcases p with (x | y) | v
    · have nx : ‖x.val‖ ≤ a := mem_closedBall_zero_iff.mp x.property
      change ‖x.val‖ ≤ R
      linarith [norm_nonneg c₂]
    · change ‖capShift 0 φ₁.symm (capShift c₂ φ₂ y.val)‖ ≤ R
      have near : ‖capShift c₂ φ₂ y.val - c₂‖ ≤ a₂ := by
        rw [←dist_eq_norm,dist_capShift]
        exact mem_closedBall.mp y.property
      have tri := norm_add_le c₂ (capShift c₂ φ₂ y.val - c₂)
      rw [add_sub_cancel] at tri
      rw [norm_capShift_zero]
      linarith
    · change ‖capShift 0 φ₁.symm v.val‖ ≤ R
      rw [norm_capShift_zero]
      exact mem_closedBall_zero_iff.mp v.property.1
  · intro z hz
    have nz : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    by_cases h1 : ‖z‖ ≤ a
    · exact ⟨Sum.inl (Sum.inl ⟨z,mem_closedBall_zero_iff.mpr h1⟩),rfl⟩
    · have back : capShift 0 φ₁.symm (capShift 0 φ₁ z) = z := capShift_symm_capShift z
      have norm : ‖capShift 0 φ₁ z‖ = ‖z‖ := norm_capShift_zero φ₁ z
      by_cases h2 : capShift 0 φ₁ z ∈ ball c₂ a₂
      · have mem : capShift c₂ φ₂.symm (capShift 0 φ₁ z) ∈ closedBall c₂ a₂ :=
          capShift_mem_closedBall.mpr (ball_subset_closedBall h2)
        refine ⟨Sum.inl (Sum.inr ⟨_,mem⟩),?_⟩
        change capShift 0 φ₁.symm (capShift c₂ φ₂ (capShift c₂ φ₂.symm (capShift 0 φ₁ z))) = z
        rw [capShift_capShift_symm,back]
      · have mem : capShift 0 φ₁ z ∈ holed c₂ a a₂ R := by
          refine ⟨mem_closedBall_zero_iff.mpr (norm ▸ nz),?_⟩
          rintro (h | h)
          · rw [mem_ball_zero_iff,norm] at h
            exact h1 h.le
          · exact h2 h
        exact ⟨Sum.inr ⟨_,mem⟩,back⟩

theorem capOne_image_closedBall (hA : IsMarkedMatcher φ₁ c₂ r R O A) :
    capOne φ₂ A '' closedBall (0 : Ambient d) R = closedBall (0 : Ambient d) R := by
  have h := image_image (capShift 0 φ₂.symm) (fun x : Ambient d => A x) (closedBall (0 : Ambient d) R)
  rw [hA.ball,capShift_image_closedBall] at h
  exact h.symm

/-- The image of the map on the pieces is the round ball. -/
theorem range_twoFill (ha₂ : 0 < a₂) (collar : a₂ ≤ r) (apart : a + a₂ < ‖c₂‖)
    (inside : ‖c₂‖ + a₂ ≤ R) (hA : IsMarkedMatcher φ₁ c₂ r R O A) :
    range (twoFill φ₁ φ₂ c₂ a a₂ R A) = closedBall (0 : Ambient d) R := by
  have hR : 0 < R := by linarith [norm_nonneg c₂]
  have eq : twoFill φ₁ φ₂ c₂ a a₂ R A = capOne φ₂ A ∘ twoPre φ₁ φ₂ c₂ a a₂ R :=
    funext (twoFill_eq_pre hR collar hA)
  rw [eq,range_comp,range_twoPre ha₂ apart inside,capOne_image_closedBall hA]

/-- The map on the pieces respects the two seams. -/
theorem twoFill_seam (ha : 0 < a) (ha₂ : 0 < a₂) (hR : 0 < R) (collar : a₂ ≤ r)
    (hA : IsMarkedMatcher φ₁ c₂ r R O A) {p q : TwoPieces c₂ a a₂ R}
    (s : TwoSeam φ₁ φ₂ c₂ a a₂ R p q) :
    twoFill φ₁ φ₂ c₂ a a₂ R A p = twoFill φ₁ φ₂ c₂ a a₂ R A q := by
  cases s with
  | first s =>
    rename_i x v
    obtain ⟨-,hv⟩ := (capSeam_iff ha x v).mp s
    change capOne φ₂ A x.val = bodyMap φ₁ φ₂ A v.val
    rw [bodyMap_eq,hv,capShift_symm_capShift]
  | second s =>
    rename_i y v
    obtain ⟨-,hv⟩ := (capSeam_iff ha₂ y v).mp s
    change capTwo c₂ R y.val = bodyMap φ₁ φ₂ A v.val
    rw [hv,bodyMap_capShift hR hA (closedBall_subset_closedBall collar y.property)]

/-- Two points with the same image are equal in the glued space. -/
theorem quot_eq_of_twoFill_eq (ha : 0 < a) (ha₂ : 0 < a₂) (hR : 0 < R) (collar : a₂ ≤ r)
    (apart : a + a₂ < ‖c₂‖) (hA : IsMarkedMatcher φ₁ c₂ r R O A) {p q : TwoPieces c₂ a a₂ R}
    (e : twoFill φ₁ φ₂ c₂ a a₂ R A p = twoFill φ₁ φ₂ c₂ a a₂ R A q) :
    Quot.mk (TwoSeam φ₁ φ₂ c₂ a a₂ R) p = Quot.mk _ q := by
  rw [twoFill_eq_pre hR collar hA,twoFill_eq_pre hR collar hA] at e
  exact quot_eq_of_twoPre_eq ha ha₂ apart (capOne_injective φ₂ A e)

theorem continuous_twoFill (φ₁ φ₂ : SphereMark d) (c₂ : Ambient d) (a a₂ R : ℝ)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) : Continuous (twoFill φ₁ φ₂ c₂ a a₂ R A) := by
  have cA : Continuous (fun x : Ambient d => A x) := A.continuous
  have c1 : Continuous (capOne φ₂ A) := (continuous_capShift 0 φ₂.symm).comp cA
  have c2 : Continuous (capTwo c₂ R) :=
    (contDiff_shrink R).continuous.comp (continuous_id.sub continuous_const)
  have c3 : Continuous (bodyMap φ₁ φ₂ A) := c1.comp (continuous_capShift 0 φ₁.symm)
  exact Continuous.sumElim
    (Continuous.sumElim (c1.comp continuous_subtype_val) (c2.comp continuous_subtype_val))
    (c3.comp continuous_subtype_val)

/-- The map on the glued space. -/
def twoFillMap (ha : 0 < a) (ha₂ : 0 < a₂) (hR : 0 < R) (collar : a₂ ≤ r)
    (hA : IsMarkedMatcher φ₁ c₂ r R O A) : TwoGlue φ₁ φ₂ c₂ a a₂ R → Ambient d :=
  Quot.lift (twoFill φ₁ φ₂ c₂ a a₂ R A) (fun _ _ s => twoFill_seam (φ₂:=φ₂) ha ha₂ hR collar hA s)

theorem twoFillMap_mk (ha : 0 < a) (ha₂ : 0 < a₂) (hR : 0 < R) (collar : a₂ ≤ r)
    (hA : IsMarkedMatcher φ₁ c₂ r R O A) (p : TwoPieces c₂ a a₂ R) :
    twoFillMap (φ₂:=φ₂) ha ha₂ hR collar hA (Quot.mk _ p) = twoFill φ₁ φ₂ c₂ a a₂ R A p := rfl

/-- The glued space is embedded in the ambient space, and its image is the
round ball. -/
theorem twoFillMap_isClosedEmbedding (ha : 0 < a) (ha₂ : 0 < a₂) (hR : 0 < R) (collar : a₂ ≤ r)
    (apart : a + a₂ < ‖c₂‖) (inside : ‖c₂‖ + a₂ ≤ R) (hA : IsMarkedMatcher φ₁ c₂ r R O A) :
    IsClosedEmbedding (twoFillMap (φ₂:=φ₂) ha ha₂ hR collar hA) ∧
      range (twoFillMap (φ₂:=φ₂) ha ha₂ hR collar hA) = closedBall (0 : Ambient d) R := by
  have : CompactSpace ↥(closedBall (0 : Ambient d) a) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 a)
  have : CompactSpace ↥(closedBall c₂ a₂) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall c₂ a₂)
  have : CompactSpace ↥(holed c₂ a a₂ R) :=
    isCompact_iff_compactSpace.mp
      ((isCompact_closedBall (0 : Ambient d) R).diff (isOpen_ball.union isOpen_ball))
  have cont : Continuous (twoFillMap (φ₂:=φ₂) ha ha₂ hR collar hA) :=
    continuous_quot_lift _ (continuous_twoFill φ₁ φ₂ c₂ a a₂ R A)
  have inj : Injective (twoFillMap (φ₂:=φ₂) ha ha₂ hR collar hA) := by
    intro p q
    induction p using Quot.inductionOn with | _ p => ?_
    induction q using Quot.inductionOn with | _ q => ?_
    exact quot_eq_of_twoFill_eq ha ha₂ hR collar apart hA
  refine ⟨cont.isClosedEmbedding inj,?_⟩
  rw [←range_twoFill (φ₂:=φ₂) ha₂ collar apart inside hA]
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using Quot.inductionOn with | _ p => exact ⟨p,rfl⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨Quot.mk _ p,rfl⟩

/-! ### The two caps absorbed -/

/-- A round body with two round holes, capped along both holes through
arbitrary diffeomorphisms of the spheres with the radial product collars, is
the round ball.

The glued space is embedded in the ambient space with image the closed ball
of radius `R`. The three pieces are mapped smoothly with injective
differential. In the collar coordinates of the first seam the glued map is
the map on the first cap at every radius, and in those of the second seam it
is the map on the second cap up to a radius `r` larger than the radius of
that cap. On the outer sphere the body is moved by the two radial extensions
and one linear isometry. -/
theorem two_caps_absorbed (φ₁ φ₂ : SphereMark d) {c₂ : Ambient d} {a a₂ R : ℝ} (ha : 0 < a)
    (ha₂ : 0 < a₂) (apart : a + a₂ < ‖c₂‖) (inside : ‖c₂‖ + a₂ < R) :
    ∃ (r : ℝ) (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (A : Ambient d ≃ₘ[ℝ] Ambient d)
      (fill : TwoGlue φ₁ φ₂ c₂ a a₂ R → Ambient d),
      a₂ < r ∧ IsMarkedMatcher φ₁ c₂ r R O A ∧
      (∀ p, fill (Quot.mk _ p) = twoFill φ₁ φ₂ c₂ a a₂ R A p) ∧
      IsClosedEmbedding fill ∧ range fill = closedBall (0 : Ambient d) R ∧
      (∀ x : Ambient d, ‖x‖ < ‖c₂‖ →
        ContDiffAt ℝ ∞ (capOne φ₂ A) x ∧ Injective (fderiv ℝ (capOne φ₂ A) x)) ∧
      (ContDiff ℝ ∞ (capTwo c₂ R) ∧ ∀ y, Injective (fderiv ℝ (capTwo c₂ R) y)) ∧
      (∀ v : Ambient d, v ≠ 0 → v ≠ c₂ →
        ContDiffAt ℝ ∞ (bodyMap φ₁ φ₂ A) v ∧ Injective (fderiv ℝ (bodyMap φ₁ φ₂ A) v)) ∧
      (∀ (n : RoundBall.Boundary d) (s : ℝ), 0 < s →
        bodyMap φ₁ φ₂ A (s • (φ₁ n : Ambient d)) = capOne φ₂ A (s • n.val)) ∧
      (∀ (n : RoundBall.Boundary d) (s : ℝ), 0 < s → s ≤ r →
        bodyMap φ₁ φ₂ A (c₂ + s • (φ₂ n : Ambient d)) = capTwo c₂ R (c₂ + s • n.val)) ∧
      ∀ n : RoundBall.Boundary d,
        bodyMap φ₁ φ₂ A (R • n.val) = capShift 0 φ₂.symm (O (R • (φ₁.symm n : Ambient d))) := by
  have hR : 0 < R := by linarith [norm_nonneg c₂]
  obtain ⟨r,lo,hi⟩ := exists_between (lt_min (by linarith : a₂ < ‖c₂‖) (by linarith : a₂ < R - ‖c₂‖))
  have off : r < ‖c₂‖ := hi.trans_le (min_le_left _ _)
  have room : ‖c₂‖ + r < R := by linarith [hi.trans_le (min_le_right ‖c₂‖ (R - ‖c₂‖))]
  have hr : 0 < r := ha₂.trans lo
  obtain ⟨O,A,hA⟩ := exists_isMarkedMatcher φ₁ hr off room
  obtain ⟨emb,rng⟩ := twoFillMap_isClosedEmbedding (φ₂:=φ₂) ha ha₂ hR lo.le apart inside.le hA
  exact ⟨r,O,A,twoFillMap (φ₂:=φ₂) ha ha₂ hR lo.le hA,lo,hA,fun _ => rfl,emb,rng,
    fun _ hx => capOne_regular_of_norm_lt hr.le hA hx,capTwo_regular hR c₂,
    fun _ h0 h2 => bodyMap_regular hr.le hA h0 h2,fun n _ hs => first_collar n hs,
    fun n _ hs le => second_collar hR hA n hs le,fun n => bodyMap_outer hR hA n⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.two_caps_absorbed,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.twoFillMap_isClosedEmbedding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.quot_eq_of_twoPre_eq,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.range_twoPre,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.bodyMap_capShift,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.second_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.first_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.bodyMap_outer,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.norm_bodyMap_outer,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.capOne_regular,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.capTwo_regular,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.bodyMap_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
