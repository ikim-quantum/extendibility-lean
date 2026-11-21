import ExtendibilityPaper.SectionNine.CapTubeStability
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.FixedBoundaryNormalFamily

/-! Quantitative persistence of the collar scale of a tame embedded disk.

`CapTubeStability.exists_stable_radius` produces some stable radius. Here the
radius is explicit: if the central disk is tame at scale `κ`, then every
`R < κ` is a curvature radius and a closed normal-tube injectivity radius for
all nearby members of every jointly smooth family through the disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap
open ExtendibilityPaper.Geometry

private theorem eventually_injOn_compact
    {P X Y : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (p : P) (T : P → X → Y)
    (hT : Continuous (Function.uncurry T)) {K : Set X} (hK : IsCompact K)
    (hi : InjOn (T p) K)
    (hl : ∀ x∈K, ∃ V, IsOpen V ∧ x∈V ∧ ∀ᶠ q in 𝓝 p, InjOn (T q) V) :
    ∀ᶠ q in 𝓝 p, InjOn (T q) K := by
  let J (z : P × X) := (z.1,T z.1 z.2)
  have hJ : Continuous J := continuous_fst.prodMk hT
  have h₀ : InjOn J (({p} : Set P) ×ˢ K) := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩ ⟨v,y⟩ ⟨hv,hy⟩ he
    have h1 : u=p := hu
    have h2 : v=p := hv
    subst u
    subst v
    exact Prod.ext rfl (hi hx hy (congrArg Prod.snd he))
  obtain ⟨W,hW,hKW,hWi⟩ := h₀.exists_isOpen_superset (isCompact_singleton.prod hK)
    (fun _ _ => hJ.continuousAt) (by
      rintro ⟨u,x⟩ ⟨hu,hx⟩
      obtain rfl : u=p := hu
      obtain ⟨V,hV,hxV,hiV⟩ := hl x hx
      obtain ⟨U,hU',hU,hu⟩ := mem_nhds_iff.mp hiV
      refine ⟨U ×ˢ V,(hU.prod hV).mem_nhds ⟨hu,hxV⟩,?_⟩
      rintro ⟨t,a⟩ ⟨ht,ha⟩ ⟨s,b⟩ ⟨_,hb⟩ he
      obtain rfl : s=t := (congrArg Prod.fst he).symm
      exact Prod.ext rfl (hU' ht ha hb (congrArg Prod.snd he)))
  obtain ⟨U,V,hU,_,hp,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hW hKW
  filter_upwards [hU.mem_nhds (hp (mem_singleton p))] with q hq
  intro x hx y hy he
  exact congrArg Prod.snd (hWi (hUV (a:=(q,x)) ⟨hq,hV hx⟩)
    (hUV (a:=(q,y)) ⟨hq,hV hy⟩) (Prod.ext rfl he))

private theorem continuous_tube {P N E : Type*} [TopologicalSpace P] [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b n : P × N → E)
    (hb : Continuous b) (hn : Continuous n) :
    Continuous (fun z : P × (N × ℝ) => b (z.1,z.2.1) + z.2.2 • n (z.1,z.2.1)) := by
  have hl : Continuous (fun z : P × (N × ℝ) => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (hb.comp hl).add ((continuous_snd.comp continuous_snd).smul (hn.comp hl))

section Linear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection off a vector depends continuously, in operator norm, on
that vector. -/
private theorem continuous_horizontalProjection :
    Continuous (fun n : E => horizontalProjection n) := by
  change Continuous (fun n : E =>
    ContinuousLinearMap.id ℝ E - (innerSL ℝ n).smulRight n)
  exact continuous_const.sub
    (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_id)

/-- Projection off a unit vector does not increase length. -/
private theorem norm_horizontalProjection_le (n v : E) (hn : ‖n‖ = 1) :
    ‖horizontalProjection n v‖ ≤ ‖v‖ := by
  have h : ‖horizontalProjection n v‖^2 ≤ ‖v‖^2 := by
    rw [horizontalProjection_apply, norm_sub_sq_real, inner_smul_right, norm_smul, hn,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm n v]
    nlinarith [sq_nonneg (inner ℝ n v)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Linear

variable {d : ℕ} [NeZero d]

/-- Two unit normals of the same disk agree up to sign at every point. -/
private theorem normal_eq_or_neg (F : SmoothDiskEmbedding d)
    (μ ν : F.toImmersedRegion.UnitNormal) (x : RoundBall.Boundary d) :
    μ.map x = ν.map x ∨ μ.map x = -ν.map x :=
  ν.eq_or_eq_neg_of_orthogonal x (μ.map x) (μ.norm_one x) (μ.orthogonal x)

/-- The relative sign of two unit normals is locally constant, so their
derivatives have the same norm on every tangent vector. -/
private theorem derivative_norm_eq (F : SmoothDiskEmbedding d)
    (μ ν : F.toImmersedRegion.UnitNormal) (x : RoundBall.Boundary d)
    (v : TangentSpace (𝓡 (d-1)) x) :
    ‖μ.derivative x v‖ = ‖ν.derivative x v‖ := by
  have hne : ∀ y, ν.map y ≠ -ν.map y := by
    intro y hy
    have h0 : ν.map y = 0 := by
      have h2 : (2:ℝ) • ν.map y = 0 := by
        rw [two_smul]
        nth_rewrite 2 [hy]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 := ν.norm_one y
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  let U : Set (RoundBall.Boundary d) := {y | μ.map y = ν.map y}
  let V : Set (RoundBall.Boundary d) := {y | μ.map y = -ν.map y}
  have hU : IsClosed U := isClosed_eq μ.map.contMDiff.continuous ν.map.contMDiff.continuous
  have hV : IsClosed V :=
    isClosed_eq μ.map.contMDiff.continuous ν.map.contMDiff.continuous.neg
  have hUV : U = Vᶜ := by
    ext y
    constructor
    · intro hy hy'
      exact hne y ((hy : μ.map y = ν.map y).symm.trans hy')
    · intro hy
      exact (normal_eq_or_neg F μ ν y).resolve_right hy
  have hVU : V = Uᶜ := by rw [hUV, compl_compl]
  have hUo : IsOpen U := by rw [hUV]; exact hV.isOpen_compl
  have hVo : IsOpen V := by rw [hVU]; exact hU.isOpen_compl
  rcases normal_eq_or_neg F μ ν x with h | h
  · have he : (fun y => μ.map y) =ᶠ[𝓝 x] (fun y => ν.map y) :=
      Filter.eventually_of_mem (hUo.mem_nhds h) (fun y hy => hy)
    have hd : μ.derivative x = ν.derivative x :=
      he.mfderiv_eq (I := 𝓡 (d-1)) (I' := 𝓡 d)
    rw [hd]
  · have he : (fun y => μ.map y) =ᶠ[𝓝 x] (fun y => -ν.map y) :=
      Filter.eventually_of_mem (hVo.mem_nhds h) (fun y hy => hy)
    have hd : μ.derivative x = -ν.derivative x := by
      calc
        _ = mfderiv (𝓡 (d-1)) (𝓡 d) (fun y => -ν.map y) x :=
          he.mfderiv_eq (I := 𝓡 (d-1)) (I' := 𝓡 d)
        _ = _ := mfderiv_neg
    rw [hd]
    simp

/-- The curvature bound does not depend on the choice of unit normal. -/
private theorem curvatureBound_of_normal (F : SmoothDiskEmbedding d)
    (μ ν : F.toImmersedRegion.UnitNormal) {κ : ℝ}
    (h : F.toImmersedRegion.CurvatureBound ν κ) :
    F.toImmersedRegion.CurvatureBound μ κ := by
  intro x v
  rw [derivative_norm_eq F μ ν x v]
  exact h x v

/-- Injectivity of the symmetric open normal strip does not depend on the
choice of unit normal. -/
private theorem tube_injOn_of_normal (F : SmoothDiskEmbedding d)
    (μ ν : F.toImmersedRegion.UnitNormal) {κ : ℝ}
    (h : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-κ) κ)) :
    InjOn (WorkingCollar.normalTube F.toImmersedRegion μ) (univ ×ˢ Ioo (-κ) κ) := by
  classical
  let τ : RoundBall.Boundary d × ℝ → RoundBall.Boundary d × ℝ :=
    fun p => (p.1, if μ.map p.1 = ν.map p.1 then p.2 else -p.2)
  have hτ : ∀ p ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-κ) κ,
      τ p ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-κ) κ := by
    intro p hp
    refine ⟨mem_univ _,?_⟩
    dsimp [τ]
    split_ifs <;> constructor <;> linarith [hp.2.1,hp.2.2]
  have he : ∀ p, WorkingCollar.normalTube F.toImmersedRegion μ p =
      WorkingCollar.normalTube F.toImmersedRegion ν (τ p) := by
    intro p
    change F.toImmersedRegion.boundaryMap p.1 + p.2 • μ.map p.1 =
      F.toImmersedRegion.boundaryMap p.1 + (τ p).2 • ν.map p.1
    dsimp [τ]
    split_ifs with hh
    · rw [hh]
    · rw [(normal_eq_or_neg F μ ν p.1).resolve_left hh]
      simp
  intro p hp q hq hpq
  have hh := h (hτ p hp) (hτ q hq) ((he p).symm.trans (hpq.trans (he q)))
  have hfst : p.1 = q.1 := by simpa only [τ] using congrArg Prod.fst hh
  apply Prod.ext hfst
  have hsnd := congrArg Prod.snd hh
  dsimp [τ] at hsnd
  rw [hfst] at hsnd
  split_ifs at hsnd <;> simpa using hsnd

/-- Tameness at scale κ of the central disk persists, at every smaller scale,
along every jointly smooth family through it. -/
theorem stable_radius_of_tame {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) {κ R : ℝ}
    (hF : F.IsTameBoundary κ) (hR : 0 < R) (hRκ : R < κ) :
    ∀ G : ℝ → SmoothDiskEmbedding d, G 0 = F →
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun p : ℝ × RoundBall.Source d => (G p.1).map p.2) →
      ∀ᶠ t in 𝓝 (0:ℝ),
        (G t).toImmersedRegion.CurvatureBound (CapTubeStability.diskNormal (G t)) R ∧
        Set.InjOn (WorkingCollar.normalTube (G t).toImmersedRegion
            (CapTubeStability.diskNormal (G t)))
          (Set.univ ×ˢ Set.Icc (-R) R) := by
  obtain ⟨hκ, ν, hcν, hiν⟩ := hF
  have hcF : F.toImmersedRegion.CurvatureBound (CapTubeStability.diskNormal F) κ :=
    curvatureBound_of_normal F (CapTubeStability.diskNormal F) ν hcν
  have hiF : InjOn (WorkingCollar.normalTube F.toImmersedRegion
      (CapTubeStability.diskNormal F)) (univ ×ˢ Ioo (-κ) κ) :=
    tube_injOn_of_normal F (CapTubeStability.diskNormal F) ν hiν
  let u := RoundBall.collar d 0 1 zero_lt_one
  let shape (D : SmoothDiskEmbedding d) (x : RoundBall.Boundary d) :
      Ambient d →L[ℝ] Ambient d :=
    (u.ambientShape zero_lt_one D.toImmersedRegion (CapTubeStability.diskNormal D) x).comp
      (horizontalProjection ((CapTubeStability.diskNormal D).map x))
  -- The projected shape operator of the central disk is bounded by `κ⁻¹`.
  have hFs : ∀ x, ‖shape F x‖ ≤ κ⁻¹ := by
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hκ.le)
    intro v
    let n := (CapTubeStability.diskNormal F).map x
    let z := projectionToHyperplane n ((CapTubeStability.diskNormal F).norm_one x) v
    obtain ⟨w, hw⟩ := (F.toImmersedRegion.projectedBoundaryDerivative_bijective
      (CapTubeStability.diskNormal F) x x (by simp)).surjective z
    have hw' : F.toImmersedRegion.boundaryDerivative x w = horizontalProjection n v := by
      have he := congrArg Subtype.val hw
      dsimp only [ImmersedRegion.projectedBoundaryDerivative] at he
      rw [F.toImmersedRegion.projectedBoundary_mfderiv (CapTubeStability.diskNormal F) x x] at he
      have hzero : inner ℝ ((CapTubeStability.diskNormal F).map x)
          (F.toImmersedRegion.boundaryDerivative x w) = 0 := by
        rw [real_inner_comm]
        exact (CapTubeStability.diskNormal F).orthogonal x w
      simpa only [ContinuousLinearMap.comp_apply, coe_projectionToHyperplane,
        horizontalProjection_apply, hzero, zero_smul, sub_zero, z, n] using he
    change ‖u.ambientShape zero_lt_one F.toImmersedRegion (CapTubeStability.diskNormal F) x
      (horizontalProjection n v)‖ ≤ _
    rw [← hw', u.ambientShape_boundaryDerivative zero_lt_one F.toImmersedRegion
      (CapTubeStability.diskNormal F) rfl]
    have h1 := hcF x w
    rw [hw'] at h1
    have h2 := norm_horizontalProjection_le n v ((CapTubeStability.diskNormal F).norm_one x)
    rw [inv_mul_eq_div, le_div_iff₀ hκ]
    linarith [mul_comm κ ‖(CapTubeStability.diskNormal F).derivative x w‖]
  -- A strict bound `R⁻¹` on the projected shape operator is a curvature bound `R`.
  have cb (D : SmoothDiskEmbedding d) (hh : ∀ x, ‖shape D x‖ < R⁻¹) :
      D.toImmersedRegion.CurvatureBound (CapTubeStability.diskNormal D) R := by
    intro x v
    have hP : horizontalProjection ((CapTubeStability.diskNormal D).map x)
        (D.toImmersedRegion.boundaryDerivative x v) =
          D.toImmersedRegion.boundaryDerivative x v := by
      rw [horizontalProjection_apply, real_inner_comm,
        (CapTubeStability.diskNormal D).orthogonal x v, zero_smul, sub_zero]
    have he := (shape D x).le_opNorm (D.toImmersedRegion.boundaryDerivative x v)
    change ‖u.ambientShape zero_lt_one D.toImmersedRegion (CapTubeStability.diskNormal D) x
      (horizontalProjection ((CapTubeStability.diskNormal D).map x)
        (D.toImmersedRegion.boundaryDerivative x v))‖ ≤ _ at he
    rw [hP, u.ambientShape_boundaryDerivative zero_lt_one D.toImmersedRegion
      (CapTubeStability.diskNormal D) rfl] at he
    have he' := he.trans (mul_le_mul_of_nonneg_right (hh x).le (norm_nonneg _))
    calc
      R * _ ≤ R * (R⁻¹ * ‖D.toImmersedRegion.boundaryDerivative x v‖) :=
        mul_le_mul_of_nonneg_left he' hR.le
      _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  intro G h₀ hG
  let K := (univ : Set (RoundBall.Boundary d)) ×ˢ Icc (-R) R
  let T (t : ℝ) := WorkingCollar.normalTube (G t).toImmersedRegion
    (CapTubeStability.diskNormal (G t))
  have hN : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞
      (fun p : ℝ × RoundBall.Boundary d => (CapTubeStability.diskNormal (G p.1)).map p.2) :=
    u.contMDiff_inducedNormal_joint zero_lt_one (fun t => (G t).toImmersedRegion)
    (fun _ => rfl) hG
  have hBC : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞
      (fun p : ℝ × RoundBall.Boundary d => (G p.1).boundaryMap p.2) :=
    hG.comp (contMDiff_fst.prodMk
      ((RoundBall.boundary d).inclusion.contMDiff.comp contMDiff_snd))
  have hs : Continuous (fun p : ℝ × RoundBall.Boundary d => shape (G p.1) p.2) :=
    (u.continuous_ambientShape zero_lt_one (fun t => (G t).toImmersedRegion)
      (fun t => CapTubeStability.diskNormal (G t)) hG hN).clm_comp
      (continuous_horizontalProjection.comp hN.continuous)
  have hT : Continuous (Function.uncurry T) :=
    continuous_tube (fun p : ℝ × RoundBall.Boundary d => (G p.1).boundaryMap p.2)
      (fun p : ℝ × RoundBall.Boundary d => (CapTubeStability.diskNormal (G p.1)).map p.2)
      hBC.continuous hN.continuous
  have h₀i : InjOn (T 0) K := by
    dsimp only [T]; rw [h₀]
    apply hiF.mono
    rintro ⟨n,s⟩ ⟨hn,hs₁,hs₂⟩
    exact ⟨hn,(neg_lt_neg hRκ).trans_le hs₁,hs₂.trans_lt hRκ⟩
  have h₀c : (G 0).toImmersedRegion.CurvatureBound (CapTubeStability.diskNormal (G 0)) κ := by
    rw [h₀]; exact hcF
  have hti := eventually_injOn_compact 0 T hT (isCompact_univ.prod isCompact_Icc) h₀i (by
    rintro ⟨n,s⟩ ⟨_,hs⟩
    exact CapTubeStability.normalTube_eventually_injOn_at_depth
      (fun t => (G t).toImmersedRegion)
      (fun t => CapTubeStability.diskNormal (G t)) hBC hN 0 hκ h₀c n s
      ((abs_le.mpr hs).trans_lt hRκ))
  have hinv : κ⁻¹ < R⁻¹ := (inv_lt_inv₀ hκ hR).mpr hRκ
  let W := {p : ℝ × RoundBall.Boundary d | ‖shape (G p.1) p.2‖ < R⁻¹}
  have hW : IsOpen W := isOpen_lt hs.norm continuous_const
  have hKW : ({0} : Set ℝ) ×ˢ univ ⊆ W := by
    rintro ⟨t,n⟩ ⟨ht,_⟩
    obtain rfl : t=0 := ht
    change ‖shape (G 0) n‖ < R⁻¹
    rw [h₀]; exact (hFs n).trans_lt hinv
  obtain ⟨U,V,hU,_,hU₀,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hKW
  filter_upwards [hti,hU.mem_nhds (hU₀ (mem_singleton (0:ℝ)))] with t hi ht
  exact ⟨cb (G t) (fun x => hUV (a:=(t,x)) ⟨ht,hV (mem_univ x)⟩),hi⟩

end ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.stable_radius_of_tame do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
