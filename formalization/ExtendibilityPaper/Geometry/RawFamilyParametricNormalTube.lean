import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCoordinates
import ExtendibilityPaper.Geometry.RawFamilyCurvature
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalTransfer

/-! Uniform local injectivity of the actual normal-ray family near its
zero section. The parameter is retained; no global physical embedding of
the boundary, and no collars for the varying immersions, are assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff Manifold

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

namespace WorkingCollar

/-- The normal tube has one common injective neighborhood for every nearby
family member. The only curvature bound used is the proved bound at the
central family member. -/
theorem normalTube_eventually_injOn_open
    (f : P → ImmersedRegion d M N) (ν : ∀ p, (f p).UnitNormal)
    (hB : ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun p : P × N => (f p.1).boundaryMap p.2))
    (hN : ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun p : P × N => (ν p.1).map p.2))
    (p₀ : P) {κ : ℝ} (hκ : 0 < κ) (hc : (f p₀).CurvatureBound (ν p₀) κ) (n : N) :
    ∃ U, IsOpen U ∧ (n, (0 : ℝ)) ∈ U ∧ ∀ᶠ p in 𝓝 p₀,
      InjOn (normalTube (f p) (ν p)) U := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hκ n
  let S := ball ((f p₀).projectedBoundary (ν p₀) n n) (κ / 8)
  let T := S ×ˢ (univ : Set ℝ)
  let z : normalHyperplane ((ν p₀).map n) × ℝ :=
    ((f p₀).projectedBoundary (ν p₀) n n, 0)
  have hzS : z.1 ∈ S := mem_ball_self (by positivity)
  have hzT : z ∈ T := ⟨hzS, mem_univ _⟩
  have hTo : IsOpen T := isOpen_ball.prod isOpen_univ
  let G : P → (normalHyperplane ((ν p₀).map n) × ℝ) → Ambient d := fun p y =>
    (f p).boundaryMap (g.map y.1) + y.2 • (ν p).map (g.map y.1)
  have hproj : ContMDiff (IP.prod 𝓘(ℝ, normalHyperplane ((ν p₀).map n) × ℝ))
      𝓘(ℝ, normalHyperplane ((ν p₀).map n)) ∞
      (fun q : P × (normalHyperplane ((ν p₀).map n) × ℝ) => q.2.1) :=
    contDiff_fst.contMDiff.comp contMDiff_snd
  have htime : ContMDiff (IP.prod 𝓘(ℝ, normalHyperplane ((ν p₀).map n) × ℝ))
      𝓘(ℝ, ℝ) ∞ (fun q : P × (normalHyperplane ((ν p₀).map n) × ℝ) => q.2.2) :=
    contDiff_snd.contMDiff.comp contMDiff_snd
  have hgraph : ContMDiffOn (IP.prod 𝓘(ℝ, normalHyperplane ((ν p₀).map n) × ℝ))
      (𝓡 (d - 1)) ∞
      (fun q : P × (normalHyperplane ((ν p₀).map n) × ℝ) => g.map q.2.1)
      (univ ×ˢ T) := by
    apply g.smooth.comp hproj.contMDiffOn
    exact fun q hq => hq.2.1
  have hG : ContMDiffOn (IP.prod 𝓘(ℝ, normalHyperplane ((ν p₀).map n) × ℝ))
      (𝓡 d) ∞ (Function.uncurry G) (univ ×ˢ T) := by
    have hpair : ContMDiffOn (IP.prod 𝓘(ℝ, normalHyperplane ((ν p₀).map n) × ℝ))
        (IP.prod (𝓡 (d - 1))) ∞
        (fun q : P × (normalHyperplane ((ν p₀).map n) × ℝ) => (q.1, g.map q.2.1))
        (univ ×ˢ T) := contMDiffOn_fst.prodMk hgraph
    exact (hB.comp_contMDiffOn hpair).add (htime.contMDiffOn.smul (hN.comp_contMDiffOn hpair))
  let D : P × (normalHyperplane ((ν p₀).map n) × ℝ) →
      (normalHyperplane ((ν p₀).map n) × ℝ) →L[ℝ] Ambient d :=
    fun q => fderivWithin ℝ (G q.1) T q.2
  have hDc : ContinuousWithinAt D (univ ×ˢ T) (p₀, z) :=
    (contMDiffWithinAt_partialFDerivWithin (hG (p₀, z) ⟨mem_univ _, hzT⟩)
      hTo.uniqueDiffOn hzT).continuousWithinAt
  have hd : ∀ᶠ q in 𝓝[univ ×ˢ T] (p₀, z),
      HasFDerivWithinAt (G q.1) (D q) T q.2 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hs : ContMDiffWithinAt 𝓘(ℝ, normalHyperplane ((ν p₀).map n) × ℝ) (𝓡 d) ∞
        (G q.1) T q.2 :=
      ContMDiffWithinAt.comp (f := fun y => (q.1, y)) (g := Function.uncurry G)
        q.2 (hG q hq) (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id)
        (fun y hy => ⟨mem_univ _, hy⟩)
    exact (hs.contDiffWithinAt.differentiableWithinAt (by simp)).hasFDerivWithinAt
  let A := (f p₀).ambientGraphDerivative (ν p₀) n g.map S z.1
  let B := (f p₀).normalGraphDerivative (ν p₀) n g.map S z.1
  have hA : HasFDerivAt ((f p₀).boundaryMap ∘ g.map) A z.1 :=
    ((f p₀).ambientGraph_hasFDerivWithinAt (ν p₀) n g.smooth hzS).hasFDerivAt
      (isOpen_ball.mem_nhds hzS)
  have hBn : HasFDerivAt ((ν p₀).map ∘ g.map) B z.1 :=
    ((f p₀).normalGraph_hasFDerivWithinAt (ν p₀) n g.smooth hzS).hasFDerivAt
      (isOpen_ball.mem_nhds hzS)
  have hproj := (f p₀).ambientGraphDerivative_projection_eq_id (ν p₀) n
    isOpen_ball.uniqueDiffOn g.smooth g.projection hzS
  have hAi : Function.Injective A := by
    intro v w hvw
    have hh := congrArg (projectionToHyperplane ((ν p₀).map n) ((ν p₀).norm_one n)) hvw
    change ((projectionToHyperplane ((ν p₀).map n) ((ν p₀).norm_one n)).comp A) v =
      ((projectionToHyperplane ((ν p₀).map n) ((ν p₀).norm_one n)).comp A) w at hh
    rw [hproj] at hh
    exact hh
  have hAtan : ∀ v, inner ℝ ((ν p₀).map (g.map z.1)) (A v) = 0 :=
    (f p₀).ambientGraphDerivative_orthogonal (ν p₀) n g.map S z.1
  have hBtan : ∀ v, inner ℝ ((ν p₀).map (g.map z.1)) (B v) = 0 :=
    unit_derivative_orthogonal hBn (fun v => (ν p₀).norm_one (g.map v))
  have hDz : HasFDerivAt (G p₀)
      (jointNormalDerivative A B ((ν p₀).map (g.map z.1)) z.2) z :=
    hasFDerivAt_normalOffset hA hBn
  have hDi := joint_normalOffset_injective A B ((ν p₀).map (g.map z.1)) hAi
    ((ν p₀).norm_one _) hAtan hBtan (show |z.2| < κ by simpa only [z, abs_zero] using hκ)
    (fun v => hc (g.map z.1) _)
  let e := ((jointNormalDerivative A B ((ν p₀).map (g.map z.1)) z.2).toLinearMap.linearEquivOfInjective
    hDi (normalFrame ((ν p₀).map n) ((ν p₀).norm_one n)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hDe : D (p₀, z) = e.toContinuousLinearMap := by
    change fderivWithin ℝ (G p₀) T z = _
    exact hDz.hasFDerivWithinAt.fderivWithin (hTo.uniqueDiffWithinAt hzT)
  let c : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
  have hcpos : 0 < c := half_pos (inv_pos.mpr e.nnnorm_symm_pos)
  obtain ⟨r, hr, hrem⟩ := exists_uniform_lipschitz_remainder G D
    ((convex_ball _ _).prod convex_univ) hDc hd e.toContinuousLinearMap hDe c hcpos
  have hinj : ∀ᶠ p in 𝓝 p₀, InjOn (G p) (T ∩ ball z r) := by
    filter_upwards [hrem] with p hp
    exact hp.approximatesLinearOn.injOn
      (Or.inr (NNReal.half_lt_self (ne_of_gt (inv_pos.mpr e.nnnorm_symm_pos))))
  let v : S := ⟨z.1, hzS⟩
  let j : S × ℝ → normalHyperplane ((ν p₀).map n) × ℝ := fun y => (y.1.val, y.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hji : Function.Injective j := by
    intro y y' heq
    exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  have hloc : ∃ V, IsOpen V ∧ j (v, 0) ∈ V ∧ ∀ᶠ p in 𝓝 p₀, InjOn (G p) V :=
    ⟨T ∩ ball z r, hTo.inter isOpen_ball, ⟨hzT, mem_ball_self hr⟩, hinj⟩
  have hpre := eventually_injOn_open_preimage hj hji (x := (v, 0)) hloc
  let σ : S × ℝ → N × ℝ := fun y => (g.map y.1.val, y.2)
  have hσ : IsOpenEmbedding σ := g.open_embedding.prodMap IsOpenEmbedding.id
  have hout := eventually_injOn_open_image (F := fun p => normalTube (f p) (ν p)) hσ
    (x := (v, 0)) hpre
  simpa only [σ, v, z, g.basepoint] using hout

/-- The same common neighborhoods work for inward signed normal depth. -/
theorem signedNormalTube_eventually_injOn_open
    (f : P → ImmersedRegion d M N) (ν : ∀ p, (f p).UnitNormal)
    (hB : ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun p : P × N => (f p.1).boundaryMap p.2))
    (hN : ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun p : P × N => (ν p.1).map p.2))
    (p₀ : P) {κ : ℝ} (hκ : 0 < κ) (hc : (f p₀).CurvatureBound (ν p₀) κ) (n : N) :
    ∃ U, IsOpen U ∧ (n, (0 : ℝ)) ∈ U ∧ ∀ᶠ p in 𝓝 p₀,
      InjOn (fun z : N × ℝ => (f p).boundaryMap z.1 - z.2 • (ν p).map z.1) U := by
  let e : N × ℝ → N × ℝ := fun z => (z.1, -z.2)
  have he : Continuous e := continuous_fst.prodMk continuous_snd.neg
  have hei : Function.Injective e := by
    intro z w h
    exact Prod.ext (Prod.mk.inj h).1 (neg_injective (Prod.mk.inj h).2)
  have hh := eventually_injOn_open_preimage he hei (x := (n, 0))
    (by simpa only [e, neg_zero] using normalTube_eventually_injOn_open f ν hB hN p₀ hκ hc n)
  simpa only [normalTube, Function.comp_def, e, neg_smul, sub_eq_add_neg] using hh

end WorkingCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.normalTube_eventually_injOn_open,
      ``ExtendibilityPaper.Geometry.WorkingCollar.signedNormalTube_eventually_injOn_open] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
