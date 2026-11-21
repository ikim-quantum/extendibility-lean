import ExtendibilityPaper.Geometry.HalfSpaceLocalInverse
import ExtendibilityPaper.Geometry.ParametricInverseContinuity
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalSupport

/-! Parameter-dependent inward-ray inverses. Only source-variable linear
approximation is used; the parameter space need not be a manifold without
boundary. The auxiliary Lipschitz extensions are chosen separately, and
continuity of their actual source inverses is derived from uniqueness and
the common inverse estimate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff

namespace ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace P]

/-- A common source-variable linearization estimate constructs genuine,
jointly continuous inward-ray lifts for nearby parameters. No continuously
chosen extension or inverse is a hypothesis. -/
theorem exists_parametric_inward_ray_of_remainder
    (G : P → E → E) (ℓ : E →L[ℝ] ℝ) (x : E) (p₀ : P)
    (hG : ∀ z, Continuous (fun p => G p z))
    (hrem : ∀ c : ℝ≥0, 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 p₀,
      LipschitzOnWith c (fun z => G p z - z) (halfSpace ℓ x ∩ ball x r))
    (β B w : P → E) (hβ : ContinuousAt β p₀) (hβ₀ : β p₀ = x)
    (hdepth : ∀ᶠ p in 𝓝 p₀, ℓ (β p - x) = 0)
    (hB : Continuous B) (hw : Continuous w)
    (hboundary : ∀ᶠ p in 𝓝 p₀, G p (β p) = B p)
    (hwin : 0 < ℓ (w p₀)) (V : Set E) (hV : V ∈ 𝓝[halfSpace ℓ x] x) :
    ∃ (U : Set P) (ε r : ℝ) (J : P × ℝ → E),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧ 0 < r ∧
      ContinuousOn J (U ×ˢ Ico 0 ε) ∧
      (∀ p ∈ U, InjOn (G p) (halfSpace ℓ x ∩ ball x r)) ∧
      (∀ p ∈ U, J (p, 0) = β p) ∧
      ∀ p ∈ U, ∀ t ∈ Ico 0 ε,
        J (p, t) ∈ V ∩ (halfSpace ℓ x ∩ ball x r) ∧
        G p (J (p, t)) = B p + t • w p ∧
        (0 < t → 0 < ℓ (J (p, t) - x)) := by
  classical
  obtain ⟨c, hc, hchalf, hcv⟩ := exists_inward_error ℓ hwin
  let k : ℝ≥0 := min (c / lipschitzExtensionConstant E) (1 / 2)
  have hk : 0 < k := lt_min (div_pos hc (lipschitzExtensionConstant_pos E)) (by norm_num)
  have hkc : lipschitzExtensionConstant E * k ≤ c := by
    calc
      lipschitzExtensionConstant E * k ≤ lipschitzExtensionConstant E *
          (c / lipschitzExtensionConstant E) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = c := mul_div_cancel₀ c (ne_of_gt (lipschitzExtensionConstant_pos E))
  have hk1 : k < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hc1 : c < 1 := by exact_mod_cast hchalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r₀, hr₀, hLip⟩ := hrem k hk
  obtain ⟨a₀, ha₀, hballV⟩ := mem_nhdsWithin_iff.mp hV
  let a : ℝ := min r₀ a₀
  have ha : 0 < a := lt_min hr₀ ha₀
  let K : ℝ := ‖w p₀‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hcone : ∀ᶠ p in 𝓝 p₀, 2 * ‖ℓ‖ * (c : ℝ) * ‖w p‖ < ℓ (w p) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hcv
  have hwK : ∀ᶠ p in 𝓝 p₀, ‖w p‖ < K :=
    (isOpen_lt hw.norm continuous_const).mem_nhds (by dsimp [K]; linarith)
  have hbase : ∀ᶠ p in 𝓝 p₀, β p ∈ ball x (a / 3) := by
    apply hβ.eventually
    rw [hβ₀]
    exact ball_mem_nhds x (by positivity)
  let good : Set P := {p | LipschitzOnWith k (fun z => G p z - z)
      (halfSpace ℓ x ∩ ball x r₀) ∧ β p ∈ ball x (a / 3) ∧
      ℓ (β p - x) = 0 ∧ G p (β p) = B p ∧
      2 * ‖ℓ‖ * (c : ℝ) * ‖w p‖ < ℓ (w p) ∧ ‖w p‖ < K}
  have hgood : good ∈ 𝓝 p₀ :=
    hLip.and (hbase.and (hdepth.and (hboundary.and (hcone.and hwK))))
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hgood
  have hext : ∀ p ∈ U, ∃ H : E ≃ₜ E,
      EqOn (G p) H (halfSpace ℓ x ∩ ball x r₀) ∧
      ApproximatesLinearOn H (ContinuousLinearMap.id ℝ E) univ c := by
    intro p hp
    have happ : ApproximatesLinearOn (G p) (ContinuousLinearMap.id ℝ E)
        (halfSpace ℓ x ∩ ball x r₀) k := by
      simpa only [ContinuousLinearMap.id_apply] using (hUsub hp).1.approximatesLinearOn
    obtain ⟨H, heq, hH⟩ := exists_homeomorph_extension_with_error
      (ContinuousLinearEquiv.refl ℝ E) happ (Or.inr (by
        change lipschitzExtensionConstant E * k < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
        simpa only [ContinuousLinearMap.nnnorm_id, inv_one] using hkc.trans_lt hc1))
    exact ⟨H, heq, by simpa only [ContinuousLinearEquiv.coe_refl] using hH.mono_num hkc⟩
  choose H₀ hHeq hHapp using hext
  let H : P → E ≃ₜ E := fun p => if hp : p ∈ U then H₀ p hp else Homeomorph.refl E
  have hH (p : P) (hp : p ∈ U) :
      EqOn (G p) (H p) (halfSpace ℓ x ∩ ball x r₀) ∧
      ApproximatesLinearOn (H p) (ContinuousLinearMap.id ℝ E) univ c := by
    simpa only [H, dite_eq_left hp] using And.intro (hHeq p hp) (hHapp p hp)
  let ε : ℝ := a / (6 * K)
  have hε : 0 < ε := div_pos ha (by positivity)
  let J : P × ℝ → E := fun p => (H p.1).symm (B p.1 + p.2 • w p.1)
  have hbaseS (p : P) (hp : p ∈ U) : β p ∈ halfSpace ℓ x ∩ ball x r₀ := by
    have hg := hUsub hp
    exact ⟨hg.2.2.1.ge, (hg.2.1.trans (by linarith : a / 3 < a)).trans_le (min_le_left _ _)⟩
  have hzero (p : P) (hp : p ∈ U) : J (p, 0) = β p := by
    dsimp only [J]
    rw [zero_smul, add_zero, ← (hUsub hp).2.2.2.1, (hH p hp).1 (hbaseS p hp)]
    exact (H p).symm_apply_apply _
  have hlift (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ico 0 ε) :
      J (p, t) ∈ V ∩ (halfSpace ℓ x ∩ ball x r₀) ∧
      G p (J (p, t)) = B p + t • w p ∧
      (0 < t → 0 < ℓ (J (p, t) - x)) := by
    have hg := hUsub hp
    have hHp : H p (β p) = B p := ((hH p hp).1 (hbaseS p hp)).symm.trans hg.2.2.2.1
    have hnorm : ‖J (p, t) - β p‖ ≤ 2 * t * ‖w p‖ := by
      dsimp only [J]
      rw [← hHp]
      exact inverse_ray_norm_bound (H p) (hH p hp).2 hchalf (β p) (w p) ht.1
    have hsize : 2 * t * ‖w p‖ ≤ a / 3 := by
      have htbound : t * (6 * K) ≤ a :=
        (le_div_iff₀ (by positivity : 0 < 6 * K)).mp ht.2.le
      have hnbound := mul_le_mul_of_nonneg_left hg.2.2.2.2.2.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1)
      nlinarith
    have hsplit : ℓ (J (p, t) - x) = ℓ (J (p, t) - β p) + ℓ (β p - x) := by
      rw [← map_add]
      congr 1
      abel
    have hside : J (p, t) ∈ halfSpace ℓ x := by
      change 0 ≤ ℓ (J (p, t) - x)
      rw [hsplit, hg.2.2.1, add_zero]
      dsimp only [J]
      rw [← hHp]
      exact inverse_ray_depth_nonneg (H p) (hH p hp).2 hchalf ℓ (β p) (w p)
        hg.2.2.2.2.1 ht.1
    have hball : J (p, t) ∈ ball x a := by
      have hdist : dist (J (p, t)) (β p) ≤ a / 3 := by
        rw [dist_eq_norm]
        exact hnorm.trans hsize
      change dist (J (p, t)) x < a
      calc
        dist (J (p, t)) x ≤ dist (J (p, t)) (β p) + dist (β p) x := dist_triangle _ _ _
        _ ≤ a / 3 + dist (β p) x := by linarith
        _ < a / 3 + a / 3 := by
          have hb : dist (β p) x < a / 3 := hg.2.1
          linarith
        _ < a := by linarith
    have hsource : J (p, t) ∈ halfSpace ℓ x ∩ ball x r₀ :=
      ⟨hside, (ball_subset_ball (min_le_left _ _)) hball⟩
    refine ⟨⟨hballV ⟨(ball_subset_ball (min_le_right _ _)) hball, hside⟩, hsource⟩, ?_, ?_⟩
    · exact ((hH p hp).1 hsource).trans ((H p).apply_symm_apply _)
    · intro htpos
      rw [hsplit, hg.2.2.1, add_zero]
      dsimp only [J]
      rw [← hHp]
      exact inverse_ray_depth_pos (H p) (hH p hp).2 hchalf ℓ (β p) (w p)
        hg.2.2.2.2.1 htpos
  have hJcont : ContinuousOn J (U ×ˢ Ico 0 ε) := by
    intro q hq
    apply continuousWithinAt_inverse_of_approximatesLinearOn
      (fun z : P × ℝ => G z.1) J (fun z => B z.1 + z.2 • w z.1)
      (ContinuousLinearEquiv.refl ℝ E)
      (show Subsingleton E ∨ k < ‖(ContinuousLinearEquiv.refl ℝ E).symm.toContinuousLinearMap‖₊⁻¹ from
        Or.inr (by simpa using hk1))
      (hlift q.1 hq.1 q.2 hq.2).1.2 ?_ ?_ ?_ ?_ ?_ (hlift q.1 hq.1 q.2 hq.2).2.1
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hlift z.1 hz.1 z.2 hz.2).1.2
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply] using
        (hUsub hz.1).1.approximatesLinearOn
    · exact ((hG (J q)).comp continuous_fst).continuousWithinAt
    · exact ((hB.comp continuous_fst).add
        (continuous_snd.smul (hw.comp continuous_fst))).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hlift z.1 hz.1 z.2 hz.2).2.1
  refine ⟨U, ε, r₀, J, hUopen, hpU, hε, hr₀, hJcont, ?_, hzero, hlift⟩
  intro p hp
  have happ : ApproximatesLinearOn (G p) (ContinuousLinearMap.id ℝ E)
      (halfSpace ℓ x ∩ ball x r₀) k := by
    simpa only [ContinuousLinearMap.id_apply] using (hUsub hp).1.approximatesLinearOn
  exact happ.injOn (f' := ContinuousLinearEquiv.refl ℝ E)
    (Or.inr (by simpa using hk1))

/-- Joint continuity of source derivatives supplies the common remainder
estimate used by the actual inverse construction. Parameter derivatives
and parameter interior points are not required. -/
theorem exists_parametric_halfSpace_inward_inverse
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : P → E → F) (D : P × E → E →L[ℝ] F)
    (ℓ : E →L[ℝ] ℝ) (x : E) (p₀ : P)
    (hG : ∀ z, Continuous (fun p => G p z))
    (hD : ContinuousWithinAt D (univ ×ˢ halfSpace ℓ x) (p₀, x))
    (hder : ∀ᶠ q in 𝓝[univ ×ˢ halfSpace ℓ x] (p₀, x),
      HasFDerivWithinAt (G q.1) (D q) (halfSpace ℓ x) q.2)
    (A : E ≃L[ℝ] F) (hA : D (p₀, x) = A.toContinuousLinearMap)
    (β : P → E) (B w : P → F) (hβ : ContinuousAt β p₀) (hβ₀ : β p₀ = x)
    (hdepth : ∀ᶠ p in 𝓝 p₀, ℓ (β p - x) = 0)
    (hB : Continuous B) (hw : Continuous w)
    (hboundary : ∀ᶠ p in 𝓝 p₀, G p (β p) = B p)
    (hwin : 0 < ℓ (A.symm (w p₀))) (V : Set E) (hV : V ∈ 𝓝[halfSpace ℓ x] x) :
    ∃ (U : Set P) (ε r : ℝ) (J : P × ℝ → E),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧ 0 < r ∧
      ContinuousOn J (U ×ˢ Ico 0 ε) ∧
      (∀ p ∈ U, InjOn (G p) (halfSpace ℓ x ∩ ball x r)) ∧
      (∀ p ∈ U, J (p, 0) = β p) ∧
      ∀ p ∈ U, ∀ t ∈ Ico 0 ε,
        J (p, t) ∈ V ∩ (halfSpace ℓ x ∩ ball x r) ∧
        G p (J (p, t)) = B p + t • w p ∧
        (0 < t → 0 < ℓ (J (p, t) - x)) := by
  let G' : P → E → E := fun p z => A.symm (G p z)
  let D' : P × E → E →L[ℝ] E := fun q => A.symm.toContinuousLinearMap.comp (D q)
  have hD' : ContinuousWithinAt D' (univ ×ˢ halfSpace ℓ x) (p₀, x) :=
    continuousWithinAt_const.clm_comp hD
  have hder' : ∀ᶠ q in 𝓝[univ ×ˢ halfSpace ℓ x] (p₀, x),
      HasFDerivWithinAt (G' q.1) (D' q) (halfSpace ℓ x) q.2 := by
    filter_upwards [hder] with q hq
    exact A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt q.2 hq
  have hA' : D' (p₀, x) = ContinuousLinearMap.id ℝ E := by
    dsimp only [D']
    rw [hA]
    ext v
    simp
  have hrem : ∀ c : ℝ≥0, 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 p₀,
      LipschitzOnWith c (fun z => G' p z - z) (halfSpace ℓ x ∩ ball x r) := by
    intro c hc
    simpa only [ContinuousLinearMap.id_apply] using exists_uniform_lipschitz_remainder
      G' D' (convex_halfSpace ℓ x) hD' hder' (ContinuousLinearMap.id ℝ E) hA' c hc
  obtain ⟨U, ε, r, J, hU, hpU, hε, hr, hJ, hi, hzero, hlift⟩ :=
    exists_parametric_inward_ray_of_remainder G' ℓ x p₀
      (fun z => A.symm.continuous.comp (hG z)) hrem β
      (fun p => A.symm (B p)) (fun p => A.symm (w p)) hβ hβ₀ hdepth
      (A.symm.continuous.comp hB) (A.symm.continuous.comp hw)
      (hboundary.mono fun p hp => congrArg A.symm hp) hwin V hV
  refine ⟨U, ε, r, J, hU, hpU, hε, hr, hJ, ?_, hzero, ?_⟩
  · intro p hp z hz z' hz' hzz'
    exact hi p hp hz hz' (congrArg A.symm hzz')
  · intro p hp t ht
    obtain ⟨hmem, heq, hpos⟩ := hlift p hp t ht
    refine ⟨hmem, ?_, hpos⟩
    apply A.symm.injective
    simpa only [G', map_add, map_smul] using heq

end ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_parametric_inward_ray_of_remainder,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_parametric_halfSpace_inward_inverse] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
