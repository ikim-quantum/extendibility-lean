import ExtendibilityPaper.Geometry.WorkingCollarUniformLocal

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff NNReal
namespace ExtendibilityPaper.Geometry

/-- The two one-sided derivative estimates give one actual Lipschitz
remainder on a common convex neighborhood, with any positive error bound. -/
theorem exists_uniform_two_sided_remainder
    {P V E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : P → V → E) (Dm Dp : P × V → V →L[ℝ] E)
    (t : V → ℝ) (ht : Continuous t)
    {s : Set V} (hs : Convex ℝ s)
    (hsm : Convex ℝ (s ∩ {z | t z ≤ 0})) (hsp : Convex ℝ (s ∩ {z | 0 ≤ t z}))
    {p : P} {x : V}
    (hDm : ContinuousWithinAt Dm (univ ×ˢ (s ∩ {z | t z ≤ 0})) (p, x))
    (hDp : ContinuousWithinAt Dp (univ ×ˢ (s ∩ {z | 0 ≤ t z})) (p, x))
    (hderm : ∀ᶠ qy in 𝓝[univ ×ˢ (s ∩ {z | t z ≤ 0})] (p, x),
      HasFDerivWithinAt (G qy.1) (Dm qy) (s ∩ {z | t z ≤ 0}) qy.2)
    (hderp : ∀ᶠ qy in 𝓝[univ ×ˢ (s ∩ {z | 0 ≤ t z})] (p, x),
      HasFDerivWithinAt (G qy.1) (Dp qy) (s ∩ {z | 0 ≤ t z}) qy.2)
    (A : V →L[ℝ] E) (hem : Dm (p,x) = A) (hep : Dp (p,x) = A)
    (C : ℝ≥0) (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith C (fun z => G q z - A z) (s ∩ Metric.ball x r) := by
  obtain ⟨rm,hrm,hm⟩ := exists_uniform_lipschitz_remainder G Dm hsm hDm hderm A hem C hC
  obtain ⟨rp,hrp,hp⟩ := exists_uniform_lipschitz_remainder G Dp hsp hDp hderp A hep C hC
  refine ⟨min rm rp,lt_min hrm hrp,?_⟩
  filter_upwards [hm,hp] with q hqm hqp
  apply lipschitzOnWith_of_two_sides (hs.inter (convex_ball _ _)) t ht
  · exact hqm.mono (fun z hz =>
      ⟨⟨hz.1.1,hz.2⟩,(Metric.ball_subset_ball (min_le_left rm rp)) hz.1.2⟩)
  · exact hqp.mono (fun z hz =>
      ⟨⟨hz.1.1,hz.2⟩,(Metric.ball_subset_ball (min_le_right rm rp)) hz.1.2⟩)

/-- A uniform inverse estimate produces uniform coverage of a fixed target
ball. The source ball may be confined to any prescribed neighborhood. -/
theorem exists_uniform_surjOn_ball_of_remainder
    {P V E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : P → V → E) {p : P} {x : V} {s : Set V} (hs : s ∈ 𝓝 x)
    (e : V ≃L[ℝ] E) (hG : ContinuousAt (fun q => G q x) p)
    (hL : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith (‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2)
        (fun z => G q z - e z) (s ∩ Metric.ball x r)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ s ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ q in 𝓝 p, SurjOn (G q) (Metric.closedBall x r) (Metric.ball (G p x) ε) := by
  obtain ⟨r₀,hr₀,hLip⟩ := hL
  obtain ⟨r₁,hr₁,hr₁s⟩ := Metric.mem_nhds_iff.mp hs
  let r := min r₀ r₁ / 2
  have hr : 0 < r := half_pos (lt_min hr₀ hr₁)
  have hsub : Metric.closedBall x r ⊆ s ∩ Metric.ball x r₀ := by
    intro z hz
    have hz' : dist z x < min r₀ r₁ :=
      (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self (lt_min hr₀ hr₁))
    exact ⟨hr₁s (Metric.mem_ball.mpr (hz'.trans_le (min_le_right _ _))),
      Metric.mem_ball.mpr (hz'.trans_le (min_le_left _ _))⟩
  let C : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
  let ε := (‖e.symm.toContinuousLinearMap‖⁻¹ - (C : ℝ)) * r
  have hcoeff : 0 < ‖e.symm.toContinuousLinearMap‖⁻¹ - (C : ℝ) := by
    dsimp [C]
    have := inv_pos.mpr e.norm_symm_pos
    linarith
  have hε : 0 < ε := mul_pos hcoeff hr
  have hnear : ∀ᶠ q in 𝓝 p, dist (G q x) (G p x) < ε/2 :=
    hG (Metric.ball_mem_nhds _ (half_pos hε))
  refine ⟨r,hr,fun z hz => (hsub hz).1,ε/2,half_pos hε,?_⟩
  filter_upwards [hLip,hnear] with q hq hqx
  have hsurj := hq.approximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse
    e.toNonlinearRightInverse hr.le hsub
  apply hsurj.mono subset_rfl
  intro y hy
  apply Metric.mem_closedBall.mpr
  change dist y (G q x) ≤ ε
  calc
    dist y (G q x) ≤ dist y (G p x) + dist (G p x) (G q x) := dist_triangle _ _ _
    _ ≤ ε/2 + ε/2 := le_of_lt (add_lt_add (Metric.mem_ball.mp hy) (by simpa only [dist_comm] using hqx))
    _ = ε := add_halves ε

/-- Transfer uniform physical surjectivity from actual coordinates to
arbitrarily small neighborhoods in the source. -/
theorem uniform_local_surjOn_of_remainder
    {P X V E : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P → X → E) (σ : V → X) {p : P} {x : V} {s : Set V}
    (hs : s ∈ 𝓝 x) (hσ : ContinuousAt σ x)
    (e : V ≃L[ℝ] E) (hG : ContinuousAt (fun q => f q (σ x)) p)
    (hL : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith (‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2)
        (fun z => f q (σ z) - e z) (s ∩ Metric.ball x r)) :
    ∀ U ∈ 𝓝 (σ x), ∃ W ∈ 𝓝 (f p (σ x)), ∀ᶠ q in 𝓝 p, SurjOn (f q) U W := by
  intro U hU
  let s' := s ∩ σ ⁻¹' U
  have hs' : s' ∈ 𝓝 x := inter_mem hs (hσ.preimage_mem_nhds hU)
  have hL' : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith (‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2)
        (fun z => f q (σ z) - e z) (s' ∩ Metric.ball x r) := by
    obtain ⟨r,hr,hi⟩ := hL
    refine ⟨r,hr,hi.mono fun q hq => hq.mono ?_⟩
    exact fun z hz => ⟨hz.1.1,hz.2⟩
  obtain ⟨r,hr,hrs,ε,hε,hi⟩ := exists_uniform_surjOn_ball_of_remainder
    (fun q z => f q (σ z)) hs' e hG hL'
  refine ⟨Metric.ball (f p (σ x)) ε,Metric.ball_mem_nhds _ hε,?_⟩
  filter_upwards [hi] with q hq
  intro y hy
  obtain ⟨z,hz,hzy⟩ := hq hy
  exact ⟨σ z,(hrs hz).2,hzy⟩

end ExtendibilityPaper.Geometry
