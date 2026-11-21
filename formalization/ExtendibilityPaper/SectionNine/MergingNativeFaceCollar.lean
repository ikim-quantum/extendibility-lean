import ExtendibilityPaper.SectionNine.BridgeCapClosedFacePlacement
import ExtendibilityPaper.SectionNine.BridgeCapRimIsotopyExtension
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter

/-!
# Placement of a closed face of the round ball with a prescribed collar

`BridgeSpine.CapHandle.place_closed_face_at_port` puts the round ball on the
cap of the physical handle so that a given collar chart `c` of a closed
face becomes the handle chart. The identity
`A (c p) = physicalHandle (s * (1 + p.1), p.2)` is obtained there only on an
open neighborhood `W` of the zero section `{0} × closedBall 0 1`, whose
depth is not controlled.

Here the depth is prescribed. For a collar chart `c` whose source contains
the box `[-T,T] × closedBall 0 (1+μ)`, on which the unit ball is the side
`0 ≤ t`, and for every `T₀ < T`, there is a threshold `0 < κ₀ ≤ 1` such that for every factor
`0 < κ ≤ κ₀` there is a diffeomorphism `A` with

`A (c (t,x)) = physicalHandle (s * (1 + κ * t), x)` for all `|t| ≤ T₀`,
`‖x‖ ≤ 1`,

which maps the closed unit ball onto the cap of center `(3s,0)`
(`place_face_collar`). The diffeomorphism is the one of
`place_closed_face_at_port` after the squeeze of the collar depth
`t ↦ κ t`, cut off in `t` and in `x` inside the box
(`collarSqueeze`). The squeeze is a diffeomorphism of the collar
coordinates which is the identity off the box and preserves the sign of
`t`, so the ambient motion which it defines preserves the unit ball.

* `collarCut`, `collarSqueeze` and their properties;
* `exists_collarSqueeze_diffeomorph`: the squeeze is a diffeomorphism;
* `place_face_collar`: the placement with prescribed collar depth;
* `place_face_collar_of_side`: the same from the side condition alone, the
  face and transversality conditions being consequences;
* `place_disk_face_collar`: the same for an arbitrary smooth disk in place
  of the round ball. This is the statement that a smooth disk with a
  collared boundary face is standard on the whole collar.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry
open _root_.ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

/-- The cutoff of a squared radius: one up to `a²`, zero from `b²` on. -/
def collarCut (a b r : ℝ) : ℝ := Real.smoothTransition ((b^2 - r)/(b^2 - a^2))

section Cut
variable {a b : ℝ}

theorem collarCut_nonneg (a b r : ℝ) : 0 ≤ collarCut a b r := Real.smoothTransition.nonneg _

theorem collarCut_le_one (a b r : ℝ) : collarCut a b r ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_collarCut (a b : ℝ) : ContDiff ℝ ∞ (collarCut a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

variable (ha : 0 ≤ a) (hab : a < b)
include ha hab

theorem collarCut_one {r : ℝ} (hr : r ≤ a^2) : collarCut a b r = 1 := by
  have pos : 0 < b^2 - a^2 := by nlinarith
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ pos]
  linarith

theorem collarCut_zero {r : ℝ} (hr : b^2 ≤ r) : collarCut a b r = 0 := by
  have pos : 0 < b^2 - a^2 := by nlinarith
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le

theorem collarCut_antitone {r r' : ℝ} (h : r ≤ r') : collarCut a b r' ≤ collarCut a b r := by
  have pos : 0 < b^2 - a^2 := by nlinarith
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) pos.le

end Cut

section Squeeze
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The factor of the squeeze of the collar depth. -/
def collarFactor (κ T₀ T μ : ℝ) (p : ℝ × X) : ℝ :=
  1 - (1-κ) * collarCut 1 (1+μ) (‖p.2‖^2) * collarCut T₀ T (p.1^2)

/-- The squeeze of the collar depth: `t ↦ κ t` for `|t| ≤ T₀` and `‖x‖ ≤ 1`,
the identity off the box `[-T,T] × closedBall 0 (1+μ)`. -/
def collarSqueeze (κ T₀ T μ : ℝ) (p : ℝ × X) : ℝ × X := (p.1 * collarFactor κ T₀ T μ p,p.2)

variable {κ T₀ T μ : ℝ}

theorem contDiff_collarFactor : ContDiff ℝ ∞ (collarFactor (X := X) κ T₀ T μ) :=
  contDiff_const.sub ((contDiff_const.mul
    ((contDiff_collarCut 1 (1+μ)).comp ((contDiff_norm_sq ℝ).comp contDiff_snd))).mul
    ((contDiff_collarCut T₀ T).comp (contDiff_fst.pow 2)))

theorem contDiff_collarSqueeze : ContDiff ℝ ∞ (collarSqueeze (X := X) κ T₀ T μ) :=
  (contDiff_fst.mul contDiff_collarFactor).prodMk contDiff_snd

@[simp] theorem collarSqueeze_snd (p : ℝ × X) : (collarSqueeze κ T₀ T μ p).2 = p.2 := rfl

variable (hκ : 0 < κ) (hκ1 : κ ≤ 1)
include hκ hκ1

theorem collarFactor_ge (p : ℝ × X) : κ ≤ collarFactor κ T₀ T μ p := by
  have h1 := collarCut_nonneg 1 (1+μ) (‖p.2‖^2)
  have h2 := collarCut_le_one 1 (1+μ) (‖p.2‖^2)
  have h3 := collarCut_nonneg T₀ T (p.1^2)
  have h4 := collarCut_le_one T₀ T (p.1^2)
  have prod : collarCut 1 (1+μ) (‖p.2‖^2) * collarCut T₀ T (p.1^2) ≤ 1 := by nlinarith
  have nonneg : 0 ≤ collarCut 1 (1+μ) (‖p.2‖^2) * collarCut T₀ T (p.1^2) := mul_nonneg h1 h3
  unfold collarFactor
  nlinarith

theorem collarFactor_le_one (p : ℝ × X) : collarFactor κ T₀ T μ p ≤ 1 := by
  have h1 := collarCut_nonneg 1 (1+μ) (‖p.2‖^2)
  have h3 := collarCut_nonneg T₀ T (p.1^2)
  have nonneg : 0 ≤ collarCut 1 (1+μ) (‖p.2‖^2) * collarCut T₀ T (p.1^2) := mul_nonneg h1 h3
  unfold collarFactor
  nlinarith

/-- The squeeze preserves the sign of the depth. -/
theorem collarSqueeze_fst_nonneg (p : ℝ × X) : 0 ≤ (collarSqueeze κ T₀ T μ p).1 ↔ 0 ≤ p.1 := by
  have pos : 0 < collarFactor κ T₀ T μ p := hκ.trans_le (collarFactor_ge hκ hκ1 p)
  change 0 ≤ p.1 * collarFactor κ T₀ T μ p ↔ 0 ≤ p.1
  constructor
  · intro h
    by_contra neg
    have neg' : p.1 < 0 := lt_of_not_ge neg
    nlinarith
  · intro h
    exact mul_nonneg h pos.le

variable (hT₀ : 0 < T₀) (hT : T₀ < T) (hμ : 0 < μ)
include hT₀ hT hμ

/-- Off the box the squeeze is the identity. -/
theorem collarSqueeze_of_not_mem {p : ℝ × X}
    (hp : p ∉ Icc (-T) T ×ˢ closedBall (0 : X) (1+μ)) : collarSqueeze κ T₀ T μ p = p := by
  have zero : collarCut 1 (1+μ) (‖p.2‖^2) * collarCut T₀ T (p.1^2) = 0 := by
    by_cases h1 : p.1 ∈ Icc (-T) T
    · have h2 : p.2 ∉ closedBall (0 : X) (1+μ) := fun h => hp ⟨h1,h⟩
      rw [mem_closedBall_zero_iff,not_le] at h2
      rw [collarCut_zero zero_le_one (by linarith) (by nlinarith [norm_nonneg p.2]),zero_mul]
    · have big : T^2 ≤ p.1^2 := by
        by_contra h
        have h' : p.1^2 < T^2 := lt_of_not_ge h
        have := abs_lt_of_sq_lt_sq' h' (by linarith)
        exact h1 ⟨this.1.le,this.2.le⟩
      rw [collarCut_zero hT₀.le hT big,mul_zero]
  apply Prod.ext
  · change p.1 * collarFactor κ T₀ T μ p = p.1
    unfold collarFactor
    rw [mul_assoc,zero,mul_zero,sub_zero,mul_one]
  · rfl

/-- On the inner box the squeeze is the multiplication of the depth by
`κ`. -/
theorem collarSqueeze_inner {t : ℝ} {x : X} (ht : t ∈ Icc (-T₀) T₀) (hx : ‖x‖ ≤ 1) :
    collarSqueeze κ T₀ T μ (t,x) = (κ * t,x) := by
  have c1 : collarCut 1 (1+μ) (‖x‖^2) = 1 :=
    collarCut_one zero_le_one (by linarith) (by nlinarith [norm_nonneg x])
  have c2 : collarCut T₀ T (t^2) = 1 :=
    collarCut_one hT₀.le hT (by nlinarith [ht.1,ht.2])
  apply Prod.ext
  · change t * collarFactor κ T₀ T μ (t,x) = κ * t
    unfold collarFactor
    simp only [c1,c2]
    ring
  · rfl

/-- The depth of the squeeze increases at rate at least `κ` along every
line of the collar. -/
theorem collarSqueeze_slope (x : X) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    κ * (t₂ - t₁) ≤ (collarSqueeze κ T₀ T μ (t₂,x)).1 - (collarSqueeze κ T₀ T μ (t₁,x)).1 := by
  have g1 := collarFactor_ge (T₀ := T₀) (T := T) (μ := μ) hκ hκ1 (t₁,x)
  have g2 := collarFactor_ge (T₀ := T₀) (T := T) (μ := μ) hκ hκ1 (t₂,x)
  have θ0 := collarCut_nonneg 1 (1+μ) (‖x‖^2)
  have coef : 0 ≤ (1-κ) * collarCut 1 (1+μ) (‖x‖^2) := mul_nonneg (by linarith) θ0
  change κ * (t₂ - t₁) ≤ t₂ * collarFactor κ T₀ T μ (t₂,x) - t₁ * collarFactor κ T₀ T μ (t₁,x)
  rcases le_total 0 t₁ with pos|neg
  · -- both nonnegative: the factor is larger at `t₂`
    have anti : collarCut T₀ T (t₂^2) ≤ collarCut T₀ T (t₁^2) :=
      collarCut_antitone hT₀.le hT (by nlinarith)
    have mono : collarFactor κ T₀ T μ (t₁,x) ≤ collarFactor κ T₀ T μ (t₂,x) := by
      unfold collarFactor
      nlinarith
    nlinarith
  · rcases le_total t₂ 0 with neg₂|pos₂
    · have anti : collarCut T₀ T (t₁^2) ≤ collarCut T₀ T (t₂^2) :=
        collarCut_antitone hT₀.le hT (by nlinarith)
      have mono : collarFactor κ T₀ T μ (t₂,x) ≤ collarFactor κ T₀ T μ (t₁,x) := by
        unfold collarFactor
        nlinarith
      nlinarith
    · nlinarith

theorem collarSqueeze_regular (p : ℝ × X) :
    Injective (fderiv ℝ (collarSqueeze (X := X) κ T₀ T μ) p) := by
  let g : ℝ × X → ℝ := fun q => q.1 * collarFactor κ T₀ T μ q
  have sg : ContDiff ℝ ∞ g := contDiff_fst.mul contDiff_collarFactor
  have dg : HasFDerivAt g (fderiv ℝ g p) p := (sg.differentiable (by simp) p).hasFDerivAt
  have whole : HasFDerivAt (collarSqueeze (X := X) κ T₀ T μ)
      ((fderiv ℝ g p).prod (ContinuousLinearMap.snd ℝ ℝ X)) p := dg.prodMk hasFDerivAt_snd
  -- the derivative of the depth along the line of the collar
  have line : HasDerivAt (fun t : ℝ => (t,p.2)) ((1 : ℝ),(0 : X)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have slice : HasDerivAt (fun t : ℝ => g (t,p.2)) (fderiv ℝ g p (1,0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (x := p.1) (l := g) (l' := fderiv ℝ g p)
      (f := fun t : ℝ => (t,p.2)) dg line
  have lower : κ ≤ fderiv ℝ g p (1,0) := by
    have sub : Ioi p.1 ⊆ ({p.1}ᶜ : Set ℝ) := fun y (hy : p.1 < y) => ne_of_gt hy
    have lim : Tendsto (slope (fun t : ℝ => g (t,p.2)) p.1) (𝓝[>] p.1)
        (𝓝 (fderiv ℝ g p (1,0))) :=
      (hasDerivAt_iff_tendsto_slope.mp slice).mono_left (nhdsWithin_mono p.1 sub)
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : p.1 < y := hy
    rw [slope_def_field,le_div_iff₀ (by linarith)]
    exact collarSqueeze_slope hκ hκ1 hT₀ hT hμ p.2 hy'
  rw [whole.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have w2 : w.2 = 0 := congrArg Prod.snd hw
  have w1 : fderiv ℝ g p w = 0 := congrArg Prod.fst hw
  have split : w = w.1 • ((1 : ℝ),(0 : X)) := by
    apply Prod.ext
    · simp
    · simp [w2]
  rw [split,map_smul,smul_eq_mul] at w1
  have : w.1 = 0 := (mul_eq_zero.mp w1).resolve_right (by linarith)
  exact Prod.ext this w2

/-- The squeeze of the collar depth is a diffeomorphism of the collar
coordinates. -/
theorem exists_collarSqueeze_diffeomorph [FiniteDimensional ℝ X] :
    ∃ D : (ℝ × X) ≃ₘ[ℝ] (ℝ × X), ⇑D = collarSqueeze κ T₀ T μ :=
  RimIsotopy.supported_regular_diffeomorph contDiff_collarSqueeze
    (isCompact_Icc.prod (isCompact_closedBall (0 : X) (1+μ)))
    (fun _ hp => collarSqueeze_of_not_mem hκ hκ1 hT₀ hT hμ hp)
    (fun p _ => collarSqueeze_regular hκ hκ1 hT₀ hT hμ p)

end Squeeze

variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

/-- **Placement of a closed face of the round ball with a prescribed
collar.** Let `c` be a smooth chart whose source contains the box
`[-T,T] × closedBall 0 (1+μ)`, on which the closed unit ball is the side
`0 ≤ t`, with the zero section over the closed unit disk on the unit sphere
and transverse to it. Let `K` be a compact subset of the open unit ball off
the chart image of the box. For every `0 < T₀ < T` there is `0 < κ₀ ≤ 1`
such that for every `0 < κ ≤ κ₀` a diffeomorphism `A` maps the closed unit
ball onto the cap of center `(3s,0)`, maps `K` into the distal patch of the
cap, and is the physical handle on the whole collar of depth `T₀` over the
closed unit disk, with the depth scaled by `κ`. -/
theorem place_face_collar (c : OpenPartialHomeomorph P V) {T₀ T μ : ℝ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hμ : 0 < μ)
    (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (side : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (‖c p‖ ≤ 1 ↔ 0 ≤ p.1))
    (face : ∀ x ∈ closedBall (0 : E) 1, ‖c (0,x)‖ = 1)
    (orientation : ∀ x ∈ closedBall (0 : E) 1,
      0 < fderiv ℝ (fun p => 1 - ‖c p‖^2) (0,x) (1,0))
    {K : Set V} (compactK : IsCompact K) (inside : K ⊆ ball 0 1)
    (clear : Disjoint K (c '' (Icc (-T) T ×ˢ closedBall (0 : E) (1+μ))))
    (s : ℝ) (hs : |s| = 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ A : V ≃ₘ[ℝ] P,
      (∀ z, ((A z).1 - 3*s)^2 + ‖(A z).2‖^2 ≤ 1 ↔ z ∈ closedBall 0 1) ∧
      A '' K ⊆ distalCapPatch s ∧
      ∀ t ∈ Icc (-T₀) T₀, ∀ x ∈ closedBall (0 : E) 1,
        A (c (t,x)) = physicalHandle (s*(1 + κ*t),x) := by
  have hTpos : 0 < T := hT₀.trans hT
  have cover : ({0} : Set ℝ) ×ˢ closedBall (0 : E) 1 ⊆ c.source := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have t0 : t = 0 := ht
    subst t0
    exact box ⟨⟨by linarith,by linarith⟩,
      closedBall_subset_closedBall (by linarith) hx⟩
  obtain ⟨A₀,W,oW,covW,-,caps,away,place,-⟩ :=
    place_closed_face_at_port c cover sc sic face orientation compactK inside s hs
  -- a uniform depth of the neighborhood of the zero section
  obtain ⟨u,v,ou,-,hu,hv,huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_closedBall (0 : E) 1) oW covW
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ou 0 (hu rfl)
  refine ⟨min 1 (ε/(2*T₀)),lt_min one_pos (by positivity),min_le_left _ _,?_⟩
  intro κ hκ hκ₀
  have hκ1 : κ ≤ 1 := hκ₀.trans (min_le_left _ _)
  have depth : κ * T₀ < ε := by
    have le : κ ≤ ε/(2*T₀) := hκ₀.trans (min_le_right _ _)
    have eq : ε/(2*T₀) * T₀ = ε/2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right le hT₀.le]
  obtain ⟨D,hD⟩ := exists_collarSqueeze_diffeomorph (X := E) hκ hκ1 hT₀ hT hμ
  let Kb : Set P := Icc (-T) T ×ˢ closedBall (0 : E) (1+μ)
  have cKb : IsCompact Kb := isCompact_Icc.prod (isCompact_closedBall (0 : E) (1+μ))
  have fix : ∀ p, p ∉ Kb → D p = p := fun p hp => by
    rw [hD]
    exact collarSqueeze_of_not_mem hκ hκ1 hT₀ hT hμ hp
  let σ : V ≃ₘ[ℝ] V := SmoothChartSupportedMotion.ambientDiffeomorph c D cKb box fix sc sic
  have σchart (p : P) (hp : p ∈ c.source) : σ (c p) = c (D p) :=
    SmoothChartSupportedMotion.ambientDiffeomorph_apply c D cKb box fix sc sic hp
  have σfix (z : V) (hz : z ∉ c '' Kb) : σ z = z :=
    SmoothChartSupportedMotion.ambientDiffeomorph_fixed c D cKb box fix sc sic hz
  have keep (p : P) : D p ∈ Kb ↔ p ∈ Kb := RimIsotopy.supported_mem_iff D fix p
  have σball (z : V) : σ z ∈ closedBall (0 : V) 1 ↔ z ∈ closedBall (0 : V) 1 := by
    by_cases hz : z ∈ c '' Kb
    · obtain ⟨p,hp,rfl⟩ := hz
      rw [σchart p (box hp),mem_closedBall_zero_iff,mem_closedBall_zero_iff,
        side (D p) ((keep p).mpr hp),side p hp,hD]
      exact collarSqueeze_fst_nonneg hκ hκ1 p
    · rw [σfix z hz]
  refine ⟨σ.trans A₀,?_,?_,?_⟩
  · intro z
    change ((A₀ (σ z)).1 - 3*s)^2 + ‖(A₀ (σ z)).2‖^2 ≤ 1 ↔ _
    rw [caps (σ z),σball z]
  · rintro _ ⟨z,hz,rfl⟩
    change A₀ (σ z) ∈ _
    rw [σfix z (fun h => disjoint_left.mp clear hz h)]
    exact away ⟨z,hz,rfl⟩
  · intro t ht x hx
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have inBox : ((t,x) : P) ∈ Kb :=
      ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
        closedBall_subset_closedBall (by linarith) hx⟩
    change A₀ (σ (c (t,x))) = _
    rw [σchart (t,x) (box inBox),hD,collarSqueeze_inner hκ hκ1 hT₀ hT hμ ht hx']
    have small : |κ * t| < ε := by
      rw [abs_mul,abs_of_pos hκ]
      have : |t| ≤ T₀ := abs_le.mpr ht
      nlinarith
    have inW : ((κ * t,x) : P) ∈ W :=
      huv ⟨hball (by rw [mem_ball_zero_iff]; exact small),hv hx⟩
    exact place (κ * t,x) inW hx

/-- On a collar box on which the closed unit ball is the side `0 ≤ t`, the
zero section is on the unit sphere. -/
theorem collar_face_of_side (c : OpenPartialHomeomorph P V) {T μ : ℝ} (hT : 0 < T)
    (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (side : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (‖c p‖ ≤ 1 ↔ 0 ≤ p.1))
    {y : E} (hy : y ∈ closedBall (0 : E) (1+μ)) : ‖c (0,y)‖ = 1 := by
  have mem0 : ((0 : ℝ),y) ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) :=
    ⟨⟨by linarith,by linarith⟩,hy⟩
  apply le_antisymm ((side _ mem0).mpr le_rfl)
  have inner : ContinuousAt (fun t : ℝ => ((t,y) : P)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have cont : ContinuousAt (fun t : ℝ => ‖c (t,y)‖) 0 :=
    (ContinuousAt.comp (g := c) (f := fun t : ℝ => ((t,y) : P)) (x := 0)
      (c.continuousAt (box mem0)) inner).norm
  have lim : Tendsto (fun t : ℝ => ‖c (t,y)‖) (𝓝[<] 0) (𝓝 ‖c (0,y)‖) :=
    cont.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (by linarith : -T < 0)] with t ht
  have memt : ((t,y) : P) ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) :=
    ⟨⟨ht.1.le,by linarith [ht.2]⟩,hy⟩
  by_contra h
  have le : ‖c (t,y)‖ ≤ 1 := (lt_of_not_ge h).le
  have := (side _ memt).mp le
  change 0 ≤ t at this
  linarith [ht.2]

/-- On such a box the collar direction is transverse to the unit sphere,
inward. -/
theorem collar_orientation_of_side (c : OpenPartialHomeomorph P V) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (side : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (‖c p‖ ≤ 1 ↔ 0 ≤ p.1))
    {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    0 < fderiv ℝ (fun p => 1 - ‖c p‖^2) (0,x) (1,0) := by
  let p₀ : P := (0,x)
  have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have mem0 : p₀ ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) :=
    ⟨⟨by linarith,by linarith⟩,closedBall_subset_closedBall (by linarith) hx⟩
  have src : p₀ ∈ c.source := box mem0
  have face0 : ‖c p₀‖ = 1 :=
    collar_face_of_side c hT box side (closedBall_subset_closedBall (by linarith) hx)
  let ρ : P → ℝ := fun p => 1 - ‖c p‖^2
  have dc : HasFDerivAt c (fderiv ℝ c p₀) p₀ :=
    ((sc.contDiffAt (c.open_source.mem_nhds src)).differentiableAt (by simp)).hasFDerivAt
  have dn : HasFDerivAt (fun z : V => 1 - ‖z‖^2) (-(2 • innerSL ℝ (c p₀))) (c p₀) :=
    ((hasStrictFDerivAt_norm_sq (c p₀)).hasFDerivAt).const_sub 1
  have dρ : HasFDerivAt ρ ((-(2 • innerSL ℝ (c p₀))).comp (fderiv ℝ c p₀)) p₀ :=
    dn.comp p₀ dc
  have dρ' : HasFDerivAt ρ (fderiv ℝ ρ p₀) p₀ := dρ.differentiableAt.hasFDerivAt
  have Leq : fderiv ℝ ρ p₀ = (-(2 • innerSL ℝ (c p₀))).comp (fderiv ℝ c p₀) := dρ.fderiv
  have ρ0 : ρ p₀ = 0 := by
    change 1 - ‖c p₀‖^2 = 0
    rw [face0]
    norm_num
  -- the normal derivative is nonnegative
  have line : HasDerivAt (fun t : ℝ => ((t,x) : P)) ((1 : ℝ),(0 : E)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have slice : HasDerivAt (fun t : ℝ => ρ (t,x)) (fderiv ℝ ρ p₀ (1,0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := ρ) (l' := fderiv ℝ ρ p₀)
      (f := fun t : ℝ => ((t,x) : P)) dρ' line
  have nonneg : 0 ≤ fderiv ℝ ρ p₀ (1,0) := by
    have sub : Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun y (hy : 0 < y) => ne_of_gt hy
    have lim : Tendsto (slope (fun t : ℝ => ρ (t,x)) 0) (𝓝[>] 0)
        (𝓝 (fderiv ℝ ρ p₀ (1,0))) :=
      (hasDerivAt_iff_tendsto_slope.mp slice).mono_left (nhdsWithin_mono 0 sub)
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have memt : ((t,x) : P) ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) :=
      ⟨⟨by linarith [ht.1],ht.2.le⟩,closedBall_subset_closedBall (by linarith) hx⟩
    have le : ‖c (t,x)‖ ≤ 1 := (side _ memt).mpr ht.1.le
    have val : 0 ≤ ρ (t,x) := by
      change 0 ≤ 1 - ‖c (t,x)‖^2
      nlinarith [norm_nonneg (c (t,x))]
    rw [slope_def_field]
    have base : ρ ((0 : ℝ),x) = 0 := ρ0
    rw [base,sub_zero,sub_zero]
    exact div_nonneg val ht.1.le
  -- the tangential derivatives vanish
  have tangent (w : E) : fderiv ℝ ρ p₀ (0,w) = 0 := by
    have lw : HasDerivAt (fun r : ℝ => ((0 : ℝ),x + r • w)) ((0 : ℝ),(1 : ℝ) • w) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
    have base : (((0 : ℝ),x + (0 : ℝ) • w) : P) = p₀ := by simp [p₀]
    have dρ'' : HasFDerivAt ρ (fderiv ℝ ρ p₀) ((0 : ℝ),x + (0 : ℝ) • w) := base ▸ dρ'
    have along : HasDerivAt (fun r : ℝ => ρ ((0 : ℝ),x + r • w))
        (fderiv ℝ ρ p₀ ((0 : ℝ),(1 : ℝ) • w)) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := ρ) (l' := fderiv ℝ ρ p₀)
        (f := fun r : ℝ => ((0 : ℝ),x + r • w)) dρ'' lw
    have cont : Continuous fun r : ℝ => ‖x + r • w‖ :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    have near : ‖x + (0 : ℝ) • w‖ < 1 + μ := by
      rw [zero_smul,add_zero]
      linarith
    have ev : (fun r : ℝ => ρ ((0 : ℝ),x + r • w)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds near)] with r hr
      have hr' : ‖x + r • w‖ < 1 + μ := hr
      have unit := collar_face_of_side c hT box side
        (mem_closedBall_zero_iff.mpr hr'.le : x + r • w ∈ closedBall (0 : E) (1+μ))
      change 1 - ‖c ((0 : ℝ),x + r • w)‖^2 = 0
      rw [unit]
      norm_num
    have zero : HasDerivAt (fun r : ℝ => ρ ((0 : ℝ),x + r • w)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ev
    have := along.unique zero
    rwa [one_smul] at this
  -- the derivative of the chart is onto
  have ds : HasFDerivAt c.symm (fderiv ℝ c.symm (c p₀)) (c p₀) :=
    ((sic.contDiffAt (c.open_target.mem_nhds (c.map_source src))).differentiableAt
      (by simp)).hasFDerivAt
  have dc' : HasFDerivAt c (fderiv ℝ c p₀) (c.symm (c p₀)) := by
    rw [c.left_inv src]
    exact dc
  have comp : HasFDerivAt (c ∘ c.symm) ((fderiv ℝ c p₀).comp (fderiv ℝ c.symm (c p₀)))
      (c p₀) := dc'.comp (c p₀) ds
  have idd : HasFDerivAt (c ∘ c.symm) (ContinuousLinearMap.id ℝ V) (c p₀) :=
    (hasFDerivAt_id (c p₀)).congr_of_eventuallyEq (by
      filter_upwards [c.open_target.mem_nhds (c.map_source src)] with z hz
      exact c.right_inv hz)
  have onto : fderiv ℝ c p₀ (fderiv ℝ c.symm (c p₀) (c p₀)) = c p₀ := by
    have := congrArg (fun M : V →L[ℝ] V => M (c p₀)) (comp.unique idd)
    simpa using this
  have value : fderiv ℝ ρ p₀ (fderiv ℝ c.symm (c p₀) (c p₀)) = -2 := by
    rw [Leq,ContinuousLinearMap.comp_apply,onto]
    simp [face0]
  rcases nonneg.lt_or_eq with pos|zero
  · exact pos
  · exfalso
    have all (v : P) : fderiv ℝ ρ p₀ v = 0 := by
      have split : v = v.1 • ((1 : ℝ),(0 : E)) + ((0 : ℝ),v.2) := by
        apply Prod.ext <;> simp
      rw [split,map_add,map_smul,← zero,tangent v.2]
      simp
    rw [all] at value
    norm_num at value

/-- **Placement of a closed face of the round ball with a prescribed
collar, from the side condition alone.** -/
theorem place_face_collar_of_side (c : OpenPartialHomeomorph P V) {T₀ T μ : ℝ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hμ : 0 < μ)
    (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (side : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (‖c p‖ ≤ 1 ↔ 0 ≤ p.1))
    {K : Set V} (compactK : IsCompact K) (inside : K ⊆ ball 0 1)
    (clear : Disjoint K (c '' (Icc (-T) T ×ˢ closedBall (0 : E) (1+μ))))
    (s : ℝ) (hs : |s| = 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ A : V ≃ₘ[ℝ] P,
      (∀ z, ((A z).1 - 3*s)^2 + ‖(A z).2‖^2 ≤ 1 ↔ z ∈ closedBall 0 1) ∧
      A '' K ⊆ distalCapPatch s ∧
      ∀ t ∈ Icc (-T₀) T₀, ∀ x ∈ closedBall (0 : E) 1,
        A (c (t,x)) = physicalHandle (s*(1 + κ*t),x) :=
  place_face_collar c hT₀ hT hμ box sc sic side
    (fun x hx => collar_face_of_side c (hT₀.trans hT) box side
      (closedBall_subset_closedBall (by linarith) hx))
    (fun x hx => collar_orientation_of_side c (hT₀.trans hT) hμ box sc sic side hx)
    compactK inside clear s hs

/-- **A smooth disk with a collared boundary face is standard on the whole
collar.** Let `D` be a smooth disk and `c` a smooth chart whose source
contains the box `[-T,T] × closedBall 0 (1+μ)`, on which `D` is the side
`0 ≤ t`. Let `K` be a compact subset of the interior of `D` off the chart
image of the box. For every `0 < T₀ < T` there is `0 < κ₀ ≤ 1` such that
for every `0 < κ ≤ κ₀` a diffeomorphism `A` of the ambient space onto the
handle coordinates maps `D` onto the cap of center `(3s,0)`, maps `K` into
the distal patch of the cap, and is the physical handle on the collar of
depth `T₀` over the closed unit disk, with the depth scaled by `κ`. -/
theorem place_disk_face_collar (D : SmoothDiskEmbedding (m+1))
    (c : OpenPartialHomeomorph P V) {T₀ T μ : ℝ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hμ : 0 < μ)
    (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (side : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (c p ∈ D.image ↔ 0 ≤ p.1))
    {K : Set V} (compactK : IsCompact K) (inside : K ⊆ interior D.image)
    (clear : Disjoint K (c '' (Icc (-T) T ×ˢ closedBall (0 : E) (1+μ))))
    (s : ℝ) (hs : |s| = 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ A : V ≃ₘ[ℝ] P,
      (∀ z, ((A z).1 - 3*s)^2 + ‖(A z).2‖^2 ≤ 1 ↔ z ∈ D.image) ∧
      A '' K ⊆ distalCapPatch s ∧
      ∀ t ∈ Icc (-T₀) T₀, ∀ x ∈ closedBall (0 : E) 1,
        A (c (t,x)) = physicalHandle (s*(1 + κ*t),x) := by
  obtain ⟨-,-,-,H,-,-,-,-,body,open'⟩ :=
    ((FilledDiskExterior.roundifiable D).change_center 0).exists_prescribed_radius zero_lt_one
  let J : V ≃ₘ[ℝ] V := H 1
  have Jbody : J '' D.image = closedBall (0 : V) 1 := body
  have Jopen : J '' interior D.image = ball (0 : V) 1 := open'
  have Jmem (z : V) : J z ∈ closedBall (0 : V) 1 ↔ z ∈ D.image := by
    rw [← Jbody]
    exact J.injective.mem_set_image
  let c' : OpenPartialHomeomorph P V := c.transHomeomorph J.toHomeomorph
  have app (p : P) : c' p = J (c p) := rfl
  have sc' : ContDiffOn ℝ ∞ c' c'.source := J.contDiff.comp_contDiffOn sc
  have sic' : ContDiffOn ℝ ∞ c'.symm c'.target :=
    sic.comp J.symm.contDiff.contDiffOn (fun _ hz => hz)
  have side' : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (‖c' p‖ ≤ 1 ↔ 0 ≤ p.1) := by
    intro p hp
    rw [app,← mem_closedBall_zero_iff,Jmem,side p hp]
  have imageBox : c' '' (Icc (-T) T ×ˢ closedBall (0 : E) (1+μ)) =
      J '' (c '' (Icc (-T) T ×ˢ closedBall (0 : E) (1+μ))) := (image_image J c _).symm
  obtain ⟨κ₀,hκ₀,hκ₀1,all⟩ := place_face_collar_of_side c' hT₀ hT hμ box sc' sic'
    side' (compactK.image J.continuous)
    (by rw [← Jopen]; exact image_mono inside)
    (by rw [imageBox]; exact (disjoint_image_iff J.injective).mpr clear) s hs
  refine ⟨κ₀,hκ₀,hκ₀1,?_⟩
  intro κ hκ hκle
  obtain ⟨A₀,caps,away,collar⟩ := all κ hκ hκle
  refine ⟨J.trans A₀,?_,?_,?_⟩
  · intro z
    change ((A₀ (J z)).1 - 3*s)^2 + ‖(A₀ (J z)).2‖^2 ≤ 1 ↔ _
    rw [caps (J z),Jmem]
  · rintro _ ⟨z,hz,rfl⟩
    exact away ⟨J z,⟨z,hz,rfl⟩,rfl⟩
  · intro t ht x hx
    exact collar t ht x hx

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_collarSqueeze,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collarSqueeze_fst_nonneg,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collarSqueeze_of_not_mem,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collarSqueeze_inner,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collarSqueeze_slope,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collarSqueeze_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_collarSqueeze_diffeomorph,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.place_face_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_face_of_side,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_orientation_of_side,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.place_face_collar_of_side,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.place_disk_face_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
