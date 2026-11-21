import ExtendibilityPaper.Geometry.ConfinedDilationLevelGeometry
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelCurvature
import ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

/-! Quantitative geometry of a compact moving level after a genuine confined
ambient dilation. The initial radius and affine core precede the requested
final radius; no outer host radius enters their construction. -/
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel
open SmoothDiffeomorphTransportedLevel
variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Actual compact-family bounds, with the original sublevel strictly inside
one core, before any amplified radius or outer host is chosen. -/
theorem exists_base_geometry (H : P→E ≃ₘ[ℝ] E) (g : E→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : P×E => H p.1 p.2)) (hg : ContDiff ℝ ∞ g)
    {K : Set P} (hK : IsCompact K) (a : ℝ) (hsub : IsCompact {x | g x≤a})
    (hreg : ∀x, g x=a → 0<‖fderiv ℝ g x‖) (c : E) (B : ℝ) :
    ∃r A : ℝ, 0<r ∧ 0<A ∧ B<A ∧
      (∀t∈K, ∀z, function H g t z≤a → dist z c<A) ∧
      (∀t∈K, InjOn (NormalTube.normalMap Subtype.val
        (fun z : {z:E // function H g t z=a} => SmoothLevel.normal (function H g t) z.val))
        (univ ×ˢ Ioo (-r) r)) ∧
      (∀t∈K, ∀z, function H g t z=a → r*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖≤1) := by
  have hlevel : IsCompact {x | g x=a} := hsub.of_isClosed_subset
    (isClosed_eq hg.continuous continuous_const) (fun _ hx => hx.le)
  obtain ⟨r₀,hr₀,htube⟩ := SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap
    H g a hH hg hK hlevel hreg
  obtain ⟨r,hr,hrr,hcurv⟩ := exists_uniform_curvatureRadius_le H g hH hg hK hlevel hreg hr₀
  obtain ⟨A,hA,hBA,hcore⟩ := CompactFamilyDilationPlacement.exists_core_radius c hK hsub hH.continuous B
    (r:=0) le_rfl
  refine ⟨r,A,hr,hA,hBA,?_,?_,hcurv⟩
  · intro t ht z hz
    have hh := hcore t ht ((H t).symm z) hz 0 0 (by simp) (by simp)
    simpa only [Diffeomorph.apply_symm_apply,zero_smul,add_zero] using hh
  · intro t ht
    apply (htube t ht).mono
    intro z hz
    exact ⟨hz.1,lt_of_le_of_lt (neg_le_neg hrr) hz.2.1,hz.2.2.trans_le hrr⟩

/-- Every positive requested radius is achieved by the same actual confined
dilation for the whole compact family, with genuine normals and tubes. -/
theorem exists_amplification (H : P→E ≃ₘ[ℝ] E) (g : E→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : P×E => H p.1 p.2)) (hg : ContDiff ℝ ∞ g)
    {K : Set P} (hK : IsCompact K) (a : ℝ) (hsub : IsCompact {x | g x≤a})
    (hreg : ∀x, g x=a → 0<‖fderiv ℝ g x‖) (c : E) (B : ℝ) :
    ∃r A : ℝ, 0<r ∧ ∃hA : 0<A, B<A ∧
      (∀t∈K, ∀z, function H g t z≤a → dist z c<A) ∧
      ∀Q : ℝ, 0<Q → ∃s : ℝ, ∃hs : 1≤s, Q≤s*r ∧
        ∀t∈K,
          let q := ConfinedDilation.levelFunction c hA hs (function H g t)
          ContDiff ℝ ∞ q ∧
          (∀z, q z=a → 0<‖fderiv ℝ q z‖) ∧
          InjOn (NormalTube.normalMap Subtype.val
            (fun z : {z:E // q z=a} => SmoothLevel.normal q z.val)) (univ ×ˢ Ioo (-Q) Q) ∧
          (∀z, q z=a → Q*‖fderiv ℝ (SmoothLevel.normal q) z‖≤1) ∧
          {z | q z≤a} ⊆ ball c (s*A) := by
  obtain ⟨r,A,hr,hA,hBA,hcore,htube,hcurv⟩ := exists_base_geometry H g hH hg hK a hsub hreg c B
  refine ⟨r,A,hr,hA,hBA,hcore,?_⟩
  intro Q _hQ
  let s := max 1 (Q/r)
  have hs : 1≤s := le_max_left _ _
  have hs0 : 0<s := zero_lt_one.trans_le hs
  have hQs : Q≤s*r := (div_le_iff₀ hr).mp (le_max_right _ _)
  refine ⟨s,hs,hQs,?_⟩
  intro t ht
  let f := function H g t
  let D := ConfinedDilation.isotopy c hA hs 1
  let q := ConfinedDilation.levelFunction c hA hs f
  have hf : ContDiff ℝ ∞ f := contDiff_function H g hg t
  have hfreg : ∀z, f z=a → 0<‖fderiv ℝ f z‖ := regular_level H g hg hreg t
  have hfc : ∀z, f z=a → dist z c<A := fun z hz => hcore t ht z hz.le
  have hqtube := ConfinedDilation.level_normalMap_injOn c hA hs f
    (hf.differentiable (by simp)) a r hfc (htube t ht)
  refine ⟨ConfinedDilation.contDiff_levelFunction c hA hs f hf,?_,?_,?_,?_⟩
  · intro z hz
    have hz' : f (D.symm z)=a := hz
    have hh := ConfinedDilation.regular_levelFunction_apply c hA hs f
      (hf.differentiable (by simp)) (hfc _ hz') (hfreg _ hz')
    simpa only [show ConfinedDilation.isotopy c hA hs 1=D from rfl,D.apply_symm_apply] using hh
  · apply hqtube.mono
    intro z hz
    exact ⟨hz.1,lt_of_le_of_lt (neg_le_neg hQs) hz.2.1,hz.2.2.trans_le hQs⟩
  · intro z hz
    have hz' : f (D.symm z)=a := hz
    have hh := ConfinedDilation.norm_fderiv_normal_levelFunction_apply c hA hs f hf
      (hfc _ hz') (hfreg _ hz')
    simp only [show ConfinedDilation.isotopy c hA hs 1=D from rfl,D.apply_symm_apply] at hh
    rw [hh]
    have hb := hcurv t ht (D.symm z) hz'
    calc
      Q*(‖fderiv ℝ (SmoothLevel.normal f) (D.symm z)‖/s) ≤
          (s*r)*(‖fderiv ℝ (SmoothLevel.normal f) (D.symm z)‖/s) :=
        mul_le_mul_of_nonneg_right hQs (div_nonneg (norm_nonneg _) hs0.le)
      _ = r*‖fderiv ℝ (SmoothLevel.normal f) (D.symm z)‖ := by field_simp
      _ ≤ 1 := hb
  · intro z hz
    have hz' : f (D.symm z)≤a := hz
    have hc := hcore t ht (D.symm z) hz'
    have he := ConfinedDilation.isotopy_one_core c hA hs hc.le
    change D (D.symm z)=_ at he
    rw [D.apply_symm_apply] at he
    change dist z c<s*A
    rw [he,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs0.le]
    exact mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hc) hs0

end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel.exists_base_geometry,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel.exists_amplification] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
