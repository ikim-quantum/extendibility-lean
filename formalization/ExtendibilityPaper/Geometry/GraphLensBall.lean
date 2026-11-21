import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity
import Mathlib.Topology.Homeomorph.Lemmas

/-! An explicit closed-ball filling of a graph lens.
The horizontal coordinate is fixed and each vertical segment is interpolated
between the two sheets. At the equator the sheets agree, proving continuity
by squeezing. This construction makes no assertion about linking degree. -/

noncomputable section
open Set Topology

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E : Type*} [NormedAddCommGroup E]

/-- The closed unit ball with the same Euclidean sum norm as `UnitSphere`. -/
abbrev UnitBall (E : Type*) [NormedAddCommGroup E] :=
  {p : WithLp 2 (E × ℝ) // ‖p‖ ≤ 1}

def sphereToBall (p : UnitSphere E) : UnitBall E := ⟨p.val,p.property.le⟩

theorem ball_fst_norm_le (p : UnitBall E) : ‖p.val.fst‖ ≤ 1 :=
  (WithLp.norm_fst_le E p.val).trans p.property

theorem ball_norm_sq_le (p : UnitBall E) : ‖p.val.fst‖^2 + p.val.snd^2 ≤ 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p.val
  simp only [Real.norm_eq_abs,sq_abs] at h
  nlinarith [p.property,norm_nonneg p.val]

/-- The half-height of a vertical slice of the Euclidean unit ball. -/
def ballHeight (x : E) : ℝ := Real.sqrt (1-‖x‖^2)

theorem ballHeight_nonneg (x : E) : 0 ≤ ballHeight x := Real.sqrt_nonneg _

theorem ballHeight_sq (x : E) (hx : ‖x‖ ≤ 1) : (ballHeight x)^2 = 1-‖x‖^2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg x])

theorem ballHeight_pos (x : E) (hx : ‖x‖ < 1) : 0 < ballHeight x :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg x])

theorem ball_snd_bounds (p : UnitBall E) :
    -ballHeight p.val.fst ≤ p.val.snd ∧ p.val.snd ≤ ballHeight p.val.fst := by
  have h := ball_norm_sq_le p
  have hs := ballHeight_sq p.val.fst (ball_fst_norm_le p)
  have hn := ballHeight_nonneg p.val.fst
  constructor <;> nlinarith

theorem ball_snd_eq_zero_of_fst_boundary (p : UnitBall E) (h : ‖p.val.fst‖ = 1) :
    p.val.snd = 0 := by
  have hs := ball_norm_sq_le p
  rw [h] at hs
  nlinarith [sq_nonneg p.val.snd]

theorem continuous_ballHeight : Continuous (ballHeight : E → ℝ) :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))

/-- Fraction of a vertical slice; its arbitrary value 1/2 at the degenerate
equator is harmless because the two lens endpoints coincide there. -/
def ballFraction (p : UnitBall E) : ℝ := (1+p.val.snd/ballHeight p.val.fst)/2

theorem ballFraction_mem (p : UnitBall E) : ballFraction p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl,hu⟩ := ball_snd_bounds p
  by_cases hzero : ballHeight p.val.fst = 0
  · simp only [ballFraction,hzero,div_zero,add_zero]
    norm_num
  · have hpos := lt_of_le_of_ne (ballHeight_nonneg p.val.fst) (Ne.symm hzero)
    have hl' : -1 ≤ p.val.snd/ballHeight p.val.fst :=
      (le_div_iff₀ hpos).mpr (by simpa only [neg_one_mul] using hl)
    have hu' : p.val.snd/ballHeight p.val.fst ≤ 1 :=
      (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hu)
    constructor <;> dsimp only [ballFraction] <;> linarith

namespace GraphLens

/-- The explicit filling, preserving the horizontal coordinate. -/
def ballMap (g : GraphLens E) (p : UnitBall E) : E × ℝ :=
  (p.val.fst,g.lower p.val.fst + ballFraction p*(g.upper p.val.fst-g.lower p.val.fst))

theorem ballMap_mem (g : GraphLens E) (p : UnitBall E) : g.ballMap p ∈ g.closedLens := by
  have hx := ball_fst_norm_le p
  have hgap := g.lower_le_upper_on_closedBall p.val.fst hx
  have hf := ballFraction_mem p
  exact ⟨hx,by dsimp only [ballMap]; nlinarith [hf.1,hf.2],
    by dsimp only [ballMap]; nlinarith [hf.1,hf.2]⟩

/-- The degenerate vertical slice maps to the common sheet value. -/
theorem ballMap_boundary (g : GraphLens E) (p : UnitBall E) (hx : ‖p.val.fst‖ = 1) :
    g.ballMap p = (p.val.fst,g.lower p.val.fst) := by
  simp only [ballMap,← g.boundary_eq p.val.fst hx,sub_self,mul_zero,add_zero]

theorem continuous_ballMap (g : GraphLens E) : Continuous g.ballMap := by
  have hfst : Continuous (fun p : UnitBall E => p.val.fst) :=
    (WithLp.continuous_fst 2 E ℝ).comp continuous_subtype_val
  have hsnd : Continuous (fun p : UnitBall E => p.val.snd) :=
    (WithLp.continuous_snd 2 E ℝ).comp continuous_subtype_val
  have hlo := g.lower_lipschitz.continuous.comp hfst
  have hup := g.upper_lipschitz.continuous.comp hfst
  have hh := continuous_ballHeight.comp hfst
  rw [continuous_iff_continuousAt]
  intro p
  apply hfst.continuousAt.prodMk
  rcases lt_or_eq_of_le (ball_fst_norm_le p) with hp | hp
  · exact hlo.continuousAt.add
      (((continuousAt_const.add (hsnd.continuousAt.div hh.continuousAt
        (ballHeight_pos p.val.fst hp).ne')).div_const 2).mul
          (hup.continuousAt.sub hlo.continuousAt))
  · have he := g.boundary_eq p.val.fst hp
    have hvalue : (g.ballMap p).2 = g.lower p.val.fst := congrArg Prod.snd (g.ballMap_boundary p hp)
    change Filter.Tendsto (fun q => (g.ballMap q).2) (𝓝 p) (𝓝 (g.ballMap p).2)
    rw [hvalue]
    apply Filter.Tendsto.squeeze hlo.continuousAt
      (show Filter.Tendsto (fun q : UnitBall E => g.upper q.val.fst) (𝓝 p)
        (𝓝 (g.lower p.val.fst)) from he.symm ▸ hup.continuousAt)
    · exact fun q => (g.ballMap_mem q).2.1
    · exact fun q => (g.ballMap_mem q).2.2

theorem injective_ballMap (g : GraphLens E) : Function.Injective g.ballMap := by
  intro p q he
  have hx := congrArg Prod.fst he
  change p.val.fst = q.val.fst at hx
  have hz := congrArg Prod.snd he
  change g.lower p.val.fst + ballFraction p * (g.upper p.val.fst-g.lower p.val.fst) =
    g.lower q.val.fst + ballFraction q * (g.upper q.val.fst-g.lower q.val.fst) at hz
  rw [hx] at hz
  have hy : p.val.snd = q.val.snd := by
    rcases lt_or_eq_of_le (ball_fst_norm_le q) with hi | hb
    · have hgap := g.interior_lt q.val.fst hi
      have hf : ballFraction p = ballFraction q := by nlinarith
      dsimp only [ballFraction] at hf
      rw [hx] at hf
      have hdiv : p.val.snd/ballHeight q.val.fst = q.val.snd/ballHeight q.val.fst := by
        linarith
      exact (div_left_inj' (ballHeight_pos q.val.fst hi).ne').mp hdiv
    · exact (ball_snd_eq_zero_of_fst_boundary p (hx ▸ hb)).trans
        (ball_snd_eq_zero_of_fst_boundary q hb).symm
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext hx hy

theorem range_ballMap (g : GraphLens E) : Set.range g.ballMap = g.closedLens := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact g.ballMap_mem p
  · rintro ⟨x,z⟩ ⟨hx,hlo,hup⟩
    rcases lt_or_eq_of_le hx with hi | hb
    · let θ := (z-g.lower x)/(g.upper x-g.lower x)
      have hgap : 0 < g.upper x-g.lower x := sub_pos.mpr (g.interior_lt x hi)
      have hθlo : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hgap.le
      have hθup : θ ≤ 1 := (div_le_one hgap).mpr (by linarith)
      let y := ballHeight x*(2*θ-1)
      have hh := ballHeight_nonneg x
      have hyl : -ballHeight x ≤ y := by dsimp only [y]; nlinarith
      have hyu : y ≤ ballHeight x := by dsimp only [y]; nlinarith
      have hysq : y^2 ≤ (ballHeight x)^2 := by nlinarith
      have hnorm : ‖WithLp.toLp 2 (x,y)‖ ≤ 1 := by
        have hn := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x,y))
        change ‖WithLp.toLp 2 (x,y)‖^2 = ‖x‖^2+‖y‖^2 at hn
        rw [Real.norm_eq_abs,sq_abs] at hn
        have hs := ballHeight_sq x hx
        nlinarith [norm_nonneg (WithLp.toLp 2 (x,y))]
      let p : UnitBall E := ⟨WithLp.toLp 2 (x,y),hnorm⟩
      refine ⟨p,Prod.ext rfl ?_⟩
      change g.lower x + ((1+y/ballHeight x)/2)*(g.upper x-g.lower x) = z
      have hfrac : (1+y/ballHeight x)/2 = θ := by
        dsimp only [y]
        field_simp [(ballHeight_pos x hi).ne']
        ring
      rw [hfrac]
      dsimp only [θ]
      rw [div_mul_cancel₀ _ hgap.ne']
      ring
    · have hz : z = g.lower x := by rw [← g.boundary_eq x hb] at hup; exact le_antisymm hup hlo
      have hn : ‖WithLp.toLp 2 (x,(0:ℝ))‖ ≤ 1 := by
        have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x,(0:ℝ)))
        change ‖WithLp.toLp 2 (x,(0:ℝ))‖^2 = ‖x‖^2+‖(0:ℝ)‖^2 at h
        rw [hb,norm_zero] at h
        nlinarith [norm_nonneg (WithLp.toLp 2 (x,(0:ℝ)))]
      let p : UnitBall E := ⟨WithLp.toLp 2 (x,0),hn⟩
      refine ⟨p,?_⟩
      rw [g.ballMap_boundary p hb]
      exact Prod.ext rfl hz.symm

end GraphLens

theorem isCompact_unitBall [ProperSpace E] :
    IsCompact {p : WithLp 2 (E × ℝ) | ‖p‖ ≤ 1} := by
  have hk : IsCompact ((WithLp.toLp 2) ''
      (Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : ℝ) 1)) :=
    ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : ℝ) 1)).image
      (WithLp.prod_continuous_toLp 2 E ℝ)
  apply hk.of_isClosed_subset (isClosed_le continuous_norm continuous_const)
  intro p hp
  refine ⟨WithLp.ofLp p, ⟨?_, ?_⟩, rfl⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right,WithLp.fst] using
      (WithLp.norm_fst_le E p).trans hp
  · simpa only [Metric.mem_closedBall,dist_zero_right,WithLp.snd] using
      (WithLp.norm_snd_le E p).trans hp

namespace GraphLens

theorem isEmbedding_ballMap [ProperSpace E] (g : GraphLens E) :
    Topology.IsEmbedding g.ballMap := by
  let : CompactSpace (UnitBall E) := isCompact_iff_compactSpace.mp (isCompact_unitBall (E := E))
  exact (g.continuous_ballMap.isClosedEmbedding g.injective_ballMap).isEmbedding

/-- A genuine homeomorphism from the closed unit ball onto the closed graph lens. -/
def closedBallHomeomorph [ProperSpace E] (g : GraphLens E) : UnitBall E ≃ₜ g.closedLens :=
  (g.isEmbedding_ballMap.toHomeomorph).trans (Homeomorph.setCongr g.range_ballMap)

@[simp] theorem closedBallHomeomorph_apply [ProperSpace E] (g : GraphLens E) (p : UnitBall E) :
    (g.closedBallHomeomorph p).val = g.ballMap p := rfl

/-- The explicit filling restricts to the previously constructed graph sphere. -/
theorem ballMap_sphere (g : GraphLens E) (p : UnitSphere E) :
    g.ballMap (sphereToBall p) = graphSphereMap g.lower g.upper p := by
  have hs := sphere_norm_sq p
  have hh := ballHeight_sq p.val.fst (sphere_fst_norm_le p)
  have hn := ballHeight_nonneg p.val.fst
  by_cases hy : p.val.snd = 0
  · have hx := (sphere_fst_norm_eq_one_iff p).mpr hy
    rw [g.ballMap_boundary (sphereToBall p) hx]
    exact (graphSphereMap_lower g.lower g.upper p (by change p.val.snd ≤ 0; exact hy.le)).symm
  · by_cases hyl : p.val.snd ≤ 0
    · have hh' : ballHeight p.val.fst = -p.val.snd := by nlinarith
      rw [graphSphereMap_lower g.lower g.upper p hyl]
      simp only [ballMap,ballFraction,sphereToBall,hh',div_neg,div_self hy,
        add_neg_cancel,zero_div,zero_mul,add_zero]
    · have hh' : ballHeight p.val.fst = p.val.snd := by
        have hpos := lt_of_not_ge hyl
        nlinarith
      rw [graphSphereMap_upper g.boundary_eq p (le_of_lt (lt_of_not_ge hyl))]
      simp only [ballMap,ballFraction,sphereToBall,hh',div_self hy]
      congr 1
      ring

theorem ballMap_image_lowerHemisphere (g : GraphLens E) :
    (g.ballMap ∘ sphereToBall) '' lowerHemisphere = g.lowerSheet := by
  have he : g.ballMap ∘ sphereToBall = graphSphereMap g.lower g.upper :=
    funext g.ballMap_sphere
  rw [he,image_lowerHemisphere]
  rfl

theorem ballMap_image_upperHemisphere (g : GraphLens E) :
    (g.ballMap ∘ sphereToBall) '' upperHemisphere = g.upperSheet := by
  have he : g.ballMap ∘ sphereToBall = graphSphereMap g.lower g.upper :=
    funext g.ballMap_sphere
  rw [he,image_upperHemisphere g.boundary_eq]
  rfl

/-- The strict ball maps exactly onto the strict lens. This identifies the
interior of the filling by inequalities, without a degree hypothesis. -/
theorem ballMap_mem_interior_iff (g : GraphLens E) (p : UnitBall E) :
    g.ballMap p ∈ g.interior ↔ ‖p.val‖ < 1 := by
  constructor
  · intro hi
    by_contra hn
    have he : ‖p.val‖ = 1 := le_antisymm p.property (le_of_not_gt hn)
    let s : UnitSphere E := ⟨p.val,he⟩
    have hsp : sphereToBall s = p := rfl
    rw [← hsp,g.ballMap_sphere] at hi
    change ‖s.val.fst‖ < 1 ∧
      g.lower s.val.fst < (if s.val.snd ≤ 0 then g.lower s.val.fst else g.upper s.val.fst) ∧
      (if s.val.snd ≤ 0 then g.lower s.val.fst else g.upper s.val.fst) < g.upper s.val.fst at hi
    split_ifs at hi with hs
    · exact (lt_irrefl _ hi.2.1)
    · exact (lt_irrefl _ hi.2.2)
  · intro hi
    have hx : ‖p.val.fst‖ < 1 := (WithLp.norm_fst_le E p.val).trans_lt hi
    have hh := ballHeight_pos p.val.fst hx
    have hn := WithLp.prod_norm_sq_eq_of_L2 p.val
    simp only [Real.norm_eq_abs,sq_abs] at hn
    have hs := ballHeight_sq p.val.fst hx.le
    have hb := ball_snd_bounds p
    have hyl : -ballHeight p.val.fst < p.val.snd := by
      nlinarith [norm_nonneg p.val]
    have hyu : p.val.snd < ballHeight p.val.fst := by
      nlinarith [norm_nonneg p.val]
    have hfl : 0 < ballFraction p := by
      have hd : -1 < p.val.snd/ballHeight p.val.fst :=
        (lt_div_iff₀ hh).mpr (by simpa only [neg_one_mul] using hyl)
      dsimp only [ballFraction]
      linarith
    have hfu : ballFraction p < 1 := by
      have hd : p.val.snd/ballHeight p.val.fst < 1 :=
        (div_lt_one hh).mpr hyu
      dsimp only [ballFraction]
      linarith
    have hgap := g.interior_lt p.val.fst hx
    exact ⟨hx,by dsimp only [ballMap]; nlinarith,
      by dsimp only [ballMap]; nlinarith⟩

theorem ballMap_image_strictBall (g : GraphLens E) :
    g.ballMap '' {p : UnitBall E | ‖p.val‖ < 1} = g.interior := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact (g.ballMap_mem_interior_iff p).mpr hp
  · intro z hz
    have hc : z ∈ g.closedLens := ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
    obtain ⟨p,rfl⟩ := g.range_ballMap.symm ▸ hc
    exact ⟨p,(g.ballMap_mem_interior_iff p).mp hz,rfl⟩

end GraphLens

namespace StandardNearIdentityRecipe

variable {F : Type*} [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a R : ℝ}

/-- The actual ball filling in the recipe's physical chart. -/
def ballMap (q : StandardNearIdentityRecipe E F a R) : UnitBall E → F :=
  q.chart ∘ q.lens.ballMap

theorem continuous_ballMap (q : StandardNearIdentityRecipe E F a R) :
    Continuous q.ballMap := q.chart.continuous.comp q.lens.continuous_ballMap

theorem isEmbedding_ballMap [ProperSpace E] (q : StandardNearIdentityRecipe E F a R) :
    Topology.IsEmbedding q.ballMap := q.chart.isEmbedding.comp q.lens.isEmbedding_ballMap

theorem range_ballMap (q : StandardNearIdentityRecipe E F a R) :
    Set.range q.ballMap = q.chart '' q.lens.closedLens := by
  rw [ballMap,Set.range_comp,q.lens.range_ballMap]

/-- The supplied nonlinear physical chart carries the entire closed ball
homeomorphically onto the closed lens, not merely its boundary. -/
def closedBallHomeomorph [ProperSpace E] (q : StandardNearIdentityRecipe E F a R) :
    UnitBall E ≃ₜ (q.chart '' q.lens.closedLens) :=
  q.lens.closedBallHomeomorph.trans (q.chart.isEmbedding.homeomorphImage q.lens.closedLens)

@[simp] theorem closedBallHomeomorph_apply [ProperSpace E]
    (q : StandardNearIdentityRecipe E F a R) (p : UnitBall E) :
    (q.closedBallHomeomorph p).val = q.ballMap p := rfl

theorem ballMap_sphere (q : StandardNearIdentityRecipe E F a R) (p : UnitSphere E) :
    q.ballMap (sphereToBall p) = q.sphereMap p := by
  change q.chart (q.lens.ballMap (sphereToBall p)) =
    q.chart (graphSphereMap q.lens.lower q.lens.upper p)
  rw [q.lens.ballMap_sphere]

theorem ballMap_image_lowerHemisphere (q : StandardNearIdentityRecipe E F a R) :
    (q.ballMap ∘ sphereToBall) '' lowerHemisphere = q.lowerSheet := by
  have he : q.ballMap ∘ sphereToBall = q.sphereMap := funext q.ballMap_sphere
  rw [he,q.image_lowerHemisphere]

theorem ballMap_image_upperHemisphere (q : StandardNearIdentityRecipe E F a R) :
    (q.ballMap ∘ sphereToBall) '' upperHemisphere = q.upperSheet := by
  have he : q.ballMap ∘ sphereToBall = q.sphereMap := funext q.ballMap_sphere
  rw [he,q.image_upperHemisphere]

theorem ballMap_image_strictBall (q : StandardNearIdentityRecipe E F a R) :
    q.ballMap '' {p : UnitBall E | ‖p.val‖ < 1} = q.interior := by
  rw [ballMap,Set.image_comp,q.lens.ballMap_image_strictBall]
  rfl

/-- The filling uses precisely the local variable-normal formula on the
closed ball, by the recipe's verified chart agreement on the lens. -/
theorem ballMap_eq_local (q : StandardNearIdentityRecipe E F a R) (p : UnitBall E) :
    q.ballMap p = q.localBase p.val.fst + (q.lens.ballMap p).2 • q.localNormal p.val.fst :=
  q.agrees (q.lens.ballMap_mem p)

end StandardNearIdentityRecipe
end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.continuous_ballMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.closedBallHomeomorph,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ballMap_sphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ballMap_image_strictBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.closedBallHomeomorph,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.isEmbedding_ballMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.ballMap_sphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.ballMap_image_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.ballMap_image_upperHemisphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.ballMap_image_strictBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.ballMap_eq_local] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
