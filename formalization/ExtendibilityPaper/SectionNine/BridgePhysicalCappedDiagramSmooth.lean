import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagram
import ExtendibilityPaper.SectionNine.BridgeAttachmentRimCompatibilityChart
import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotientRim

/-! Can the physical smooth germ be recovered from an independently
parametrized disk cover? Three tests, all negative without further input.

The homeomorphism of a capped diagram is canonical as a map. Whether it is
smooth for the physical structure of the source is a question about the
physical position read in the charts of the quotient. Here the physical
positions of the middle disk and of an end are maps `a`, `b` of the ambient
space, differentiable at the points considered, for instance the smooth
extensions of the immersion composed with the two parametrizations.

**Across a face.** In the seam parametrization the physical position is
`a ∘ innerCollar F` at levels `t ≤ 0` and `b ∘ outerCollar H` at levels
`t > 0`. If this map is differentiable at a face point then

  `a' (F x) + b' (H x) = 0`:

the outward radial derivatives of the two disks are opposite there. This is
`seam_collar_derivative_match`, and `CappedDiagram.seam_first_order` for the
homeomorphism of a diagram. The attaching equivalences give only
`a ∘ F = b ∘ H` on the face, which is the tangential part. The condition is
not a consequence of the diagram: `CappedDiagram.reparam` replaces each end
parametrization by its composition with any homeomorphism of the ball which
fixes the sphere pointwise, with the same attaching maps and the same three
images, and `seam_collar_rescaled_not_differentiable` shows that a radial
rescaling with normal derivative `λ ≠ 1` on the sphere destroys the
condition. So a collar compatibility of the two parametrizations is a
genuine extra input. It is a normalization of the parametrization of an
end, not a restriction on the bridge.

**At a rim, in the ambient space.** Let both disks be differentiable up to
the rim point `q`, on opposite sides of their common tangent hyperplane
there, and let `ρ` be a function, differentiable at `q`, which vanishes on
the free wall of the middle disk beyond the rim and is nonpositive along the
inward radial segments of the two disks at `q`. Then the derivative of `ρ`
at `q` is zero: `rim_defining_function_degenerate`. So the union of two
smoothly parametrized disks glued exactly along a closed face is not, near
the rim, the sublevel set of a regular function. Its two free walls leave
the rim tangentially and enclose a slit. A source with smooth boundary on
which the physical map is an immersion is therefore never exactly covered
near a rim by two disks which are immersed up to the rim. Either the cover
omits a rounding region, or one of the pieces is not smoothly parametrized
at the rim.

**At a rim, in the rim charts of the quotient.** The inverse rim chart at
`y` is the point with collar coordinates `rimToSeam y` on its sheet
(`rimChart_symm_collar`). The curve `s ↦ rimToSeam (θ,(s u,s v))` has zero
velocity at the rim. So if a map `ψ` of rim coordinates agrees on one sheet
with `G ∘ rimToSeam`, with `G` differentiable, then every derivative of `ψ`
within that sheet vanishes on the normal directions `(0,(u,v))` of the
sheet: `rim_chart_normal_derivative_zero`. The physical position of a disk
which is differentiable up to the rim has this form. It is not an immersion
in the rim chart, so the canonical homeomorphism is not a diffeomorphism at
the rims onto any structure in which the physical map is an immersion.

These statements are calculus in the ambient and coordinate spaces. They do
not use a smooth structure on the quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m
local notation "R" => Ambient m × (ℝ × ℝ)

/-- A function of one variable which vanishes at zero and is nonpositive just
to the right of zero has nonpositive derivative there. -/
theorem deriv_nonpos_of_nonpos_right {κ : ℝ → ℝ} {d : ℝ} (hκ : HasDerivAt κ d 0)
    (zero : κ 0 = 0) (neg : ∀ᶠ t in 𝓝[>] (0:ℝ), κ t ≤ 0) : d ≤ 0 := by
  by_contra hd
  rw [not_le] at hd
  have lim : Tendsto (slope κ 0) (𝓝[>] (0:ℝ)) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hκ.hasDerivWithinAt
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope κ 0 t := lim.eventually (lt_mem_nhds hd)
  obtain ⟨t,⟨ht,hneg⟩,hpos⟩ := ((eventually_mem_nhdsWithin.and neg).and pos).exists
  have ht' : (0:ℝ) < t := ht
  rw [slope_def_field,zero,sub_zero,sub_zero] at hpos
  have : 0 < κ t := (div_pos_iff_of_pos_right ht').mp hpos
  linarith

/-! ### Across a face -/

set_option synthInstance.maxHeartbeats 400000 in
omit m in
/-- A map which is the physical position of the middle disk on the inner
collar and of the end on the outer collar, and is differentiable at a face
point, has the radial derivative of the middle disk as its transversal
derivative, and minus the radial derivative of the end. -/
theorem seam_collar_derivative_match {m : ℕ} {a b : Ambient (m+1) → Ambient (m+1)}
    {a' b' : Ambient (m+1) →L[ℝ] Ambient (m+1)}
    {F H : Ambient m → RoundBall.Boundary (m+1)} {x : Ambient m}
    {c : ℝ × Ambient m → Ambient (m+1)} {c' : ℝ × Ambient m →L[ℝ] Ambient (m+1)}
    (ha : HasFDerivAt a a' (F x).val) (hb : HasFDerivAt b b' (H x).val)
    (hc : HasFDerivAt c c' (0,x))
    (low : ∀ᶠ t in 𝓝[≤] (0:ℝ), c (t,x) = a (innerCollar F (t,x)))
    (high : ∀ᶠ t in 𝓝[>] (0:ℝ), c (t,x) = b (outerCollar H (t,x)))
    (face : a (F x).val = b (H x).val) :
    c' (1,0) = a' (F x).val ∧ c' (1,0) = -b' (H x).val := by
  have curve : HasDerivAt (fun t : ℝ => ((t,x) : ℝ × Ambient m)) ((1,0) : ℝ × Ambient m) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
  have hγ : HasDerivAt (fun t : ℝ => c (t,x)) (c' (1,0)) 0 := hc.comp_hasDerivAt (0:ℝ) curve
  have innerA : HasDerivAt (fun t : ℝ => (1+t) • (F x).val) ((1:ℝ) • (F x).val) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const _
  have ha0 : HasFDerivAt a a' ((1+(0:ℝ)) • (F x).val) := by simpa using ha
  have hα : HasDerivAt (fun t : ℝ => a ((1+t) • (F x).val)) (a' ((1:ℝ) • (F x).val)) 0 :=
    ha0.comp_hasDerivAt (0:ℝ) innerA
  have innerB : HasDerivAt (fun t : ℝ => (1-t) • (H x).val) ((-1:ℝ) • (H x).val) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_sub 1).smul_const _
  have hb0 : HasFDerivAt b b' ((1-(0:ℝ)) • (H x).val) := by simpa using hb
  have hβ : HasDerivAt (fun t : ℝ => b ((1-t) • (H x).val)) (b' ((-1:ℝ) • (H x).val)) 0 :=
    hb0.comp_hasDerivAt (0:ℝ) innerB
  have at0 : c (0,x) = a ((1+(0:ℝ)) • (F x).val) := low.self_of_nhdsWithin (by simp)
  constructor
  · have h2 := (hα.hasDerivWithinAt (s := Iic 0)).congr_of_eventuallyEq low at0
    have key : c' (1,0) = a' ((1:ℝ) • (F x).val) :=
      UniqueDiffWithinAt.eq_deriv (Iic (0:ℝ)) (uniqueDiffWithinAt_Iic (0:ℝ))
        hγ.hasDerivWithinAt h2
    rw [key,one_smul]
  · have at0' : c (0,x) = b ((1-(0:ℝ)) • (H x).val) := by
      rw [at0]
      simpa using face
    have h2 := (hβ.hasDerivWithinAt (s := Ioi 0)).congr_of_eventuallyEq high at0'
    have key : c' (1,0) = b' ((-1:ℝ) • (H x).val) :=
      UniqueDiffWithinAt.eq_deriv (Ioi (0:ℝ)) (uniqueDiffWithinAt_Ioi (0:ℝ))
        hγ.hasDerivWithinAt h2
    rw [key,neg_smul,one_smul,map_neg]

omit m in
/-- The first order condition across a face: if the two-collar map is
differentiable at a face point, the outward radial derivatives of the two
disks are opposite there. -/
theorem seam_collar_radial_opposite {m : ℕ} {a b : Ambient (m+1) → Ambient (m+1)}
    {a' b' : Ambient (m+1) →L[ℝ] Ambient (m+1)}
    {F H : Ambient m → RoundBall.Boundary (m+1)} {x : Ambient m}
    {c : ℝ × Ambient m → Ambient (m+1)} {c' : ℝ × Ambient m →L[ℝ] Ambient (m+1)}
    (ha : HasFDerivAt a a' (F x).val) (hb : HasFDerivAt b b' (H x).val)
    (hc : HasFDerivAt c c' (0,x))
    (low : ∀ᶠ t in 𝓝[≤] (0:ℝ), c (t,x) = a (innerCollar F (t,x)))
    (high : ∀ᶠ t in 𝓝[>] (0:ℝ), c (t,x) = b (outerCollar H (t,x)))
    (face : a (F x).val = b (H x).val) :
    a' (F x).val + b' (H x).val = 0 := by
  obtain ⟨e₁,e₂⟩ := seam_collar_derivative_match ha hb hc low high face
  rw [←e₁,e₂]
  exact neg_add_cancel _

omit m in
/-- The first order condition is not preserved by a reparametrization of the
end which fixes the sphere: a radial rescaling `r` of the end with normal
derivative `lam ≠ 1` at the face point leaves no differentiable two-collar
map, if the original pair satisfied the condition and the end is regular. -/
theorem seam_collar_rescaled_not_differentiable {m : ℕ}
    {a b r : Ambient (m+1) → Ambient (m+1)}
    {a' b' r' : Ambient (m+1) →L[ℝ] Ambient (m+1)}
    {F H : Ambient m → RoundBall.Boundary (m+1)} {x : Ambient m} {lam : ℝ}
    (ha : HasFDerivAt a a' (F x).val) (hb : HasFDerivAt b b' (H x).val)
    (hr : HasFDerivAt r r' (H x).val) (fix : r (H x).val = (H x).val)
    (stretch : r' (H x).val = lam • (H x).val) (hlam : lam ≠ 1)
    (matched : a' (F x).val + b' (H x).val = 0) (regular : b' (H x).val ≠ 0)
    (face : a (F x).val = b (H x).val)
    {c : ℝ × Ambient m → Ambient (m+1)} {c' : ℝ × Ambient m →L[ℝ] Ambient (m+1)}
    (hc : HasFDerivAt c c' (0,x))
    (low : ∀ᶠ t in 𝓝[≤] (0:ℝ), c (t,x) = a (innerCollar F (t,x)))
    (high : ∀ᶠ t in 𝓝[>] (0:ℝ), c (t,x) = b (r (outerCollar H (t,x)))) : False := by
  have hb' : HasFDerivAt b b' (r (H x).val) := by
    rw [fix]
    exact hb
  have hbr : HasFDerivAt (b ∘ r) (b'.comp r') (H x).val := hb'.comp _ hr
  have face' : a (F x).val = (b ∘ r) (H x).val := by
    change a (F x).val = b (r (H x).val)
    rw [fix]
    exact face
  have new := seam_collar_radial_opposite ha hbr hc low high face'
  have e₃ : a' (F x).val = -(lam • b' (H x).val) := by
    have := eq_neg_of_add_eq_zero_left new
    rw [this]
    change -b' (r' (H x).val) = _
    rw [stretch,map_smul]
  have e₄ : a' (F x).val = -b' (H x).val := eq_neg_of_add_eq_zero_left matched
  have e₅ : (1-lam) • b' (H x).val = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    exact neg_injective (e₄.symm.trans e₃)
  rcases smul_eq_zero.mp e₅ with hz | hz
  · exact hlam (by linarith)
  · exact regular hz

section Diagram
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {C : Type*}
  [TopologicalSpace C]

/-- Reparametrize each end by a homeomorphism of the ball which fixes the
sphere pointwise. The attaching maps, the three images and all fields of the
diagram are unchanged. -/
def CappedDiagram.reparam (D : CappedDiagram f h C)
    (ρ : Bool → RoundBall.Source (m+1) ≃ₜ RoundBall.Source (m+1))
    (fix : ∀ i (n : S), ρ i (RoundBall.boundaryInclusion (m+1) n) =
      RoundBall.boundaryInclusion (m+1) n) : CappedDiagram f h C where
  mid := D.mid
  tip i := D.tip i ∘ ρ i
  continuous_mid := D.continuous_mid
  continuous_tip i := (D.continuous_tip i).comp (ρ i).continuous
  injective_mid := D.injective_mid
  injective_tip i := (D.injective_tip i).comp (ρ i).injective
  cover c := by
    rcases D.cover c with hc | ⟨i,v,hv⟩
    · exact Or.inl hc
    · exact Or.inr ⟨i,(ρ i).symm v,by
        change D.tip i (ρ i ((ρ i).symm v)) = c
        rw [(ρ i).apply_symm_apply,hv]⟩
  apart v w := D.apart _ _
  attach i v w := by
    change D.mid v = D.tip i (ρ i w) ↔ _
    rw [D.attach]
    constructor
    · rintro ⟨x,rfl,hw⟩
      refine ⟨x,rfl,(ρ i).injective ?_⟩
      rw [hw,fix]
    · rintro ⟨x,rfl,rfl⟩
      exact ⟨x,rfl,fix i _⟩

variable [T2Space C]

/-- The canonical homeomorphism in the seam parametrization, on the sheet of
the middle disk. -/
theorem CappedDiagram.homeomorph_seamPoint_low (D : CappedDiagram f h C) (i : Bool)
    (Fc Hc : E → S) {p : P} (lo : -1 ≤ p.1) (hi : p.1 ≤ 0) :
    D.homeomorph (Attachment.seamPoint f h i Fc Hc p) =
      D.mid ⟨innerCollar Fc p,by
        rw [mem_closedBall_zero_iff,norm_innerCollar Fc lo]
        linarith⟩ := by
  simp only [Attachment.seamPoint,hi,↓reduceIte]
  exact D.homeomorph_middle _

/-- The canonical homeomorphism in the seam parametrization, on the sheet of
the end. -/
theorem CappedDiagram.homeomorph_seamPoint_high (D : CappedDiagram f h C) (i : Bool)
    (Fc Hc : E → S) {p : P} (lo : 0 < p.1) (hi : p.1 ≤ 1) :
    D.homeomorph (Attachment.seamPoint f h i Fc Hc p) =
      D.tip i ⟨outerCollar Hc p,by
        rw [mem_closedBall_zero_iff,norm_outerCollar Hc hi]
        linarith⟩ := by
  have no : ¬ p.1 ≤ 0 := not_le.mpr lo
  simp only [Attachment.seamPoint,no,↓reduceIte]
  exact D.homeomorph_tip i _

/-- If the physical position of the canonical homeomorphism, read in the seam
parametrization of a face, is differentiable at a point of the closed face,
then the outward radial derivatives of the physical positions of the middle
disk and of the end are opposite there. -/
theorem CappedDiagram.seam_first_order (D : CappedDiagram f h C) (i : Bool) {Fc Hc : E → S}
    (x : RoundBall.Source m) (extF : Fc x.val = f i x) (extH : Hc x.val = h i x)
    {pos : C → V} {a b : V → V} {a' b' : V →L[ℝ] V}
    (onMid : ∀ v : RoundBall.Source (m+1), pos (D.mid v) = a v.val)
    (onTip : ∀ v : RoundBall.Source (m+1), pos (D.tip i v) = b v.val)
    (ha : HasFDerivAt a a' (Fc x.val).val) (hb : HasFDerivAt b b' (Hc x.val).val)
    {c' : P →L[ℝ] V}
    (hc : HasFDerivAt (fun p => pos (D.homeomorph (Attachment.seamPoint f h i Fc Hc p))) c'
      (0,x.val)) :
    a' (Fc x.val).val + b' (Hc x.val).val = 0 := by
  have face : a (Fc x.val).val = b (Hc x.val).val := by
    rw [extF,extH]
    have glued := congrArg pos ((D.attach i _ _).mpr ⟨x,rfl,rfl⟩)
    rw [onMid,onTip] at glued
    exact glued
  have low : ∀ᶠ t in 𝓝[≤] (0:ℝ),
      pos (D.homeomorph (Attachment.seamPoint f h i Fc Hc (t,x.val))) =
        a (innerCollar Fc (t,x.val)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ici_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t ht ht1
    rw [D.homeomorph_seamPoint_low i Fc Hc (p := (t,x.val)) ht1 ht,onMid]
  have high : ∀ᶠ t in 𝓝[>] (0:ℝ),
      pos (D.homeomorph (Attachment.seamPoint f h i Fc Hc (t,x.val))) =
        b (outerCollar Hc (t,x.val)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht1
    rw [D.homeomorph_seamPoint_high i Fc Hc (p := (t,x.val)) ht ht1,onTip]
  exact seam_collar_radial_opposite ha hb hc low high face

end Diagram

/-! ### At a rim, in the ambient space -/

set_option synthInstance.maxHeartbeats 400000 in
omit m in
/-- Two disks, differentiable up to a common rim point and on opposite sides
of their common tangent hyperplane there. A function which vanishes on the
free wall of the first disk beyond the rim and is nonpositive along the
inward radial segments of both disks has zero derivative at the rim point.
So the union of the two disks is not a regular sublevel set near the rim. -/
theorem rim_defining_function_degenerate {m : ℕ} {a b : Ambient (m+1) → Ambient (m+1)}
    {a' b' : Ambient (m+1) →L[ℝ] Ambient (m+1)} {F : Ambient m → RoundBall.Boundary (m+1)}
    {F' : Ambient m →L[ℝ] Ambient (m+1)} {x₀ : Ambient m} {w₀ : Ambient (m+1)}
    (unit : ‖x₀‖ = 1) (hF : HasFDerivAt (fun x => (F x).val) F' x₀)
    (ha : HasFDerivAt a a' (F x₀).val) (hb : HasFDerivAt b b' w₀)
    (same : a (F x₀).val = b w₀)
    {ρ : Ambient (m+1) → ℝ} {ρ' : Ambient (m+1) →L[ℝ] ℝ}
    (hρ : HasFDerivAt ρ ρ' (a (F x₀).val))
    (free : ∀ᶠ x in 𝓝[{x : Ambient m | 1 < ‖x‖}] x₀, ρ (a (F x).val) = 0)
    (insideA : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (a ((1-t) • (F x₀).val)) ≤ 0)
    (insideB : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (b ((1-t) • w₀)) ≤ 0)
    (opposite : ∃ c : ℝ, 0 < c ∧ ∃ y : Ambient m,
      b' w₀ = -(c • a' (F x₀).val) + a' (F' y))
    (span : ∀ u : Ambient (m+1), ∃ (y : Ambient m) (s : ℝ),
      u = a' (F' y) + s • a' (F x₀).val) :
    ρ' = 0 := by
  -- The tangential directions: the function vanishes on the free wall.
  have hψ : HasFDerivAt (fun x => ρ (a (F x).val)) (ρ'.comp (a'.comp F')) x₀ :=
    hρ.comp x₀ (ha.comp x₀ hF)
  let s : Set (Ambient m) := ball ((2:ℝ) • x₀) 1
  have sub : s ⊆ {x : Ambient m | 1 < ‖x‖} := by
    intro x hx
    have h₁ : ‖x - (2:ℝ) • x₀‖ < 1 := by
      rw [←dist_eq_norm]
      exact mem_ball.mp hx
    have h₂ : ‖(2:ℝ) • x₀‖ = 2 := by
      rw [norm_smul,unit]
      norm_num
    have h₃ : ‖(2:ℝ) • x₀‖ ≤ ‖x‖ + ‖x - (2:ℝ) • x₀‖ := by
      have := norm_sub_le x (x - (2:ℝ) • x₀)
      rwa [sub_sub_cancel] at this
    change 1 < ‖x‖
    linarith
  have clos : x₀ ∈ closure s := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_eq_norm]
    have eq : x₀ - (2:ℝ) • x₀ = -x₀ := by
      rw [two_smul]
      abel
    exact le_of_eq (by rw [eq,norm_neg,unit])
  have uniq : UniqueDiffWithinAt ℝ s x₀ :=
    uniqueDiffWithinAt_convex (convex_ball _ _)
      (by rw [isOpen_ball.interior_eq]; exact ⟨_,mem_ball_self one_pos⟩) clos
  have ev : ∀ᶠ x in 𝓝[s] x₀, ρ (a (F x).val) = 0 := free.filter_mono (nhdsWithin_mono _ sub)
  have rim0 : ρ (a (F x₀).val) = 0 := by
    have : (𝓝[s] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp clos
    have t₁ : Tendsto (fun x => ρ (a (F x).val)) (𝓝[s] x₀) (𝓝 (ρ (a (F x₀).val))) :=
      hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t₂ : Tendsto (fun x => ρ (a (F x).val)) (𝓝[s] x₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (ev.mono fun x hx => hx.symm)
    exact tendsto_nhds_unique t₁ t₂
  have zeroD : HasFDerivWithinAt (fun x => ρ (a (F x).val)) (0 : Ambient m →L[ℝ] ℝ) s x₀ :=
    (hasFDerivWithinAt_const (0:ℝ) x₀ s).congr_of_eventuallyEq ev rim0
  have tang : ρ'.comp (a'.comp F') = 0 := uniq.eq hψ.hasFDerivWithinAt zeroD
  have tangential (y : Ambient m) : ρ' (a' (F' y)) = 0 :=
    congrArg (fun L : Ambient m →L[ℝ] ℝ => L y) tang
  -- The normal direction: both disks lie in the nonpositive set.
  have inner (w : Ambient (m+1)) : HasDerivAt (fun t : ℝ => (1-t) • w) ((-1:ℝ) • w) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_sub 1).smul_const w
  have ha0 : HasFDerivAt a a' ((1-(0:ℝ)) • (F x₀).val) := by simpa using ha
  have hρ0 : HasFDerivAt ρ ρ' (a ((1-(0:ℝ)) • (F x₀).val)) := by simpa using hρ
  have hκA : HasDerivAt (fun t : ℝ => ρ (a ((1-t) • (F x₀).val)))
      (ρ' (a' ((-1:ℝ) • (F x₀).val))) 0 :=
    hρ0.comp_hasDerivAt (0:ℝ) (ha0.comp_hasDerivAt (0:ℝ) (inner _))
  have nA : ρ' (a' ((-1:ℝ) • (F x₀).val)) ≤ 0 :=
    deriv_nonpos_of_nonpos_right hκA (by simpa using rim0) insideA
  have hb0 : HasFDerivAt b b' ((1-(0:ℝ)) • w₀) := by simpa using hb
  have hρb : HasFDerivAt ρ ρ' (b ((1-(0:ℝ)) • w₀)) := by
    rw [sub_zero,one_smul,←same]
    exact hρ
  have hκB : HasDerivAt (fun t : ℝ => ρ (b ((1-t) • w₀))) (ρ' (b' ((-1:ℝ) • w₀))) 0 :=
    hρb.comp_hasDerivAt (0:ℝ) (hb0.comp_hasDerivAt (0:ℝ) (inner _))
  have nB : ρ' (b' ((-1:ℝ) • w₀)) ≤ 0 :=
    deriv_nonpos_of_nonpos_right hκB (by
      rw [sub_zero,one_smul,←same]
      exact rim0) insideB
  obtain ⟨c,hc,y,opp⟩ := opposite
  have normal : ρ' (a' (F x₀).val) = 0 := by
    have pA : 0 ≤ ρ' (a' (F x₀).val) := by
      rw [neg_smul,one_smul,map_neg,map_neg] at nA
      linarith
    have pB : 0 ≤ ρ' (b' w₀) := by
      rw [neg_smul,one_smul,map_neg,map_neg] at nB
      linarith
    rw [opp,map_add,map_neg,map_smul,tangential y,add_zero,smul_eq_mul] at pB
    nlinarith
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨y,t,rfl⟩ := span u
  rw [map_add,map_smul,tangential y,normal,smul_zero,add_zero]
  rfl

/-! ### At a rim, in the rim charts of the quotient -/

omit m in
/-- A map of rim coordinates which on a sheet `Q` is a differentiable map of
the collar coordinates `rimToSeam`. Its derivative within the sheet at a rim
point vanishes on every normal direction `(0,(u,v))` whose ray stays in the
sheet. -/
theorem rim_chart_normal_derivative_zero {m : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {G : ℝ × Ambient m → W} {G' : ℝ × Ambient m →L[ℝ] W} {θ : Ambient m}
    (hG : HasFDerivAt G G' (0,θ))
    {ψ : Ambient m × (ℝ × ℝ) → W} {ψ' : Ambient m × (ℝ × ℝ) →L[ℝ] W}
    {Q : Set (Ambient m × (ℝ × ℝ))} (hψ : HasFDerivWithinAt ψ ψ' Q (θ,(0,0)))
    (eq : ∀ y ∈ Q, ψ y = G (rimToSeam y)) {u v : ℝ}
    (ray : ∀ s : ℝ, 0 ≤ s → (θ,(s*u,s*v)) ∈ Q) :
    ψ' (0,(u,v)) = 0 := by
  have curve : HasDerivAt (fun s : ℝ => ((θ,(s*u,s*v)) : Ambient m × (ℝ × ℝ)))
      ((0,(u,v)) : Ambient m × (ℝ × ℝ)) 0 := by
    have h₁ : HasDerivAt (fun s : ℝ => s*u) u 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const u
    have h₂ : HasDerivAt (fun s : ℝ => s*v) v 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const v
    exact (hasDerivAt_const (0:ℝ) θ).prodMk (h₁.prodMk h₂)
  have hψ0 : HasFDerivWithinAt ψ ψ' Q
      ((fun s : ℝ => ((θ,(s*u,s*v)) : Ambient m × (ℝ × ℝ))) 0) := by
    simpa using hψ
  have left : HasDerivWithinAt (fun s : ℝ => ψ (θ,(s*u,s*v))) (ψ' (0,(u,v))) (Ici 0) 0 :=
    hψ0.comp_hasDerivWithinAt (0:ℝ) curve.hasDerivWithinAt (fun s hs => ray s hs)
  have formula (s : ℝ) : rimToSeam ((θ,(s*u,s*v)) : Ambient m × (ℝ × ℝ)) =
      (s^2*(-(2*u*v)),(1+s^2*(u^2-v^2)) • θ) := by
    refine Prod.ext ?_ ?_
    · change -(2*(s*u)*(s*v)) = s^2*(-(2*u*v))
      ring
    · change (1+((s*u)^2-(s*v)^2)) • θ = (1+s^2*(u^2-v^2)) • θ
      congr 2
      ring
  have vel : HasDerivAt (fun s : ℝ => rimToSeam ((θ,(s*u,s*v)) : Ambient m × (ℝ × ℝ)))
      ((0,0) : ℝ × Ambient m) 0 := by
    have p₂ : HasDerivAt (fun s : ℝ => s^2) (0:ℝ) 0 := by simpa using hasDerivAt_pow 2 (0:ℝ)
    have c₁ : HasDerivAt (fun s : ℝ => s^2*(-(2*u*v))) (0:ℝ) 0 := by
      simpa using p₂.mul_const (-(2*u*v))
    have c₂ : HasDerivAt (fun s : ℝ => (1+s^2*(u^2-v^2)) • θ) (0:Ambient m) 0 := by
      simpa using ((p₂.mul_const (u^2-v^2)).const_add 1).smul_const θ
    exact (c₁.prodMk c₂).congr_of_eventuallyEq (Eventually.of_forall formula)
  have hG0 : HasFDerivAt G G'
      ((fun s : ℝ => rimToSeam ((θ,(s*u,s*v)) : Ambient m × (ℝ × ℝ))) 0) := by
    change HasFDerivAt G G' (rimToSeam ((θ,((0:ℝ)*u,(0:ℝ)*v)) : Ambient m × (ℝ × ℝ)))
    rw [formula]
    simpa using hG
  have right : HasDerivAt (fun s : ℝ => G (rimToSeam ((θ,(s*u,s*v)) : Ambient m × (ℝ × ℝ))))
      (G' ((0,0) : ℝ × Ambient m)) 0 :=
    hG0.comp_hasDerivAt (0:ℝ) vel
  have right' : HasDerivWithinAt (fun s : ℝ => ψ (θ,(s*u,s*v)))
      (G' ((0,0) : ℝ × Ambient m)) (Ici 0) 0 :=
    right.hasDerivWithinAt.congr (fun s hs => eq _ (ray s hs)) (eq _ (ray 0 le_rfl))
  have key := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ left right'
  rw [key]
  exact map_zero G'

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.seam_collar_derivative_match,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.seam_collar_radial_opposite,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.seam_collar_rescaled_not_differentiable,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.reparam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.seam_first_order,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rim_defining_function_degenerate,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rim_chart_normal_derivative_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.seam_first_order
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rim_defining_function_degenerate
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rim_chart_normal_derivative_zero
