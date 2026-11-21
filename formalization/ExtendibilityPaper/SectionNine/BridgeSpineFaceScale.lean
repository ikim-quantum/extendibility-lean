import ExtendibilityPaper.Geometry.RoundBallFixedScale
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube
import ExtendibilityPaper.Geometry.ImmersedSimilarityCollar
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCollar

/-! Restore a common prescribed radius along a smooth bridge and both its
moving fillings. The endpoint maps and endpoint fillings stay exactly in place. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame ImmersedRegion
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]

private theorem clocks {R e : ℝ} (he : 0<e) :
    ∃ s k : ℝ → ℝ, ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ k ∧ s 0=0 ∧ s 1=1 ∧ k 0=1 ∧ k 1=1 ∧
      ∀ t, s t ∈ Icc (0:ℝ) 1 ∧ 1≤k t ∧ (s t=0 ∨ s t=1 ∨ R≤k t*e) := by
  let K := max 1 (R/e)
  let S := Real.smoothTransition
  let s (t : ℝ) := S (3*t-1)
  let k (t : ℝ) := 1+(K-1)*S (3*t)*S (3-3*t)
  have hs : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hK : 1≤K := le_max_left ..
  refine ⟨s,k,by dsimp [s]; fun_prop,by dsimp [k]; fun_prop,?_,?_,?_,?_,?_⟩
  · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · exact Real.smoothTransition.one_of_one_le (by norm_num)
  · simp [k,S]
  · simp [k,S]
  · intro t
    have b : 1≤k t := by
      dsimp [k]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr hK) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _))
    refine ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,b,?_⟩
    by_cases early : 3*t≤1
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    by_cases late : 2≤3*t
    · exact Or.inr (Or.inl (Real.smoothTransition.one_of_one_le (by linarith)))
    have top : k t=K := by
      simp [k,S,Real.smoothTransition.one_of_one_le (le_of_not_ge early),Real.smoothTransition.one_of_one_le (show 1≤3-3*t by linarith)]
    exact Or.inr (Or.inr (top ▸ (div_le_iff₀ he).mp (le_max_right 1 (R/e))))

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
private theorem restrict_tame {g : ImmersedRegion d M N} {a b : ℝ} (h : g.IsTame b)
    (ha : 0<a) (hab : a≤b) : g.IsTame a := by
  obtain ⟨_,v,c,⟨u⟩⟩ := h
  exact ⟨ha,v,c.mono hab,⟨u.restrictScale hab⟩⟩

/-- The same smooth reparametrization and dilation work for the material
immersion and the boundaries of both filled balls. All dilations are at
least one, so every pointwise lower bound on their separation survives. -/
theorem smooth_restore_face_scale (G : ℝ → ImmersedRegion d M N) (F : Bool → ℝ → SmoothDiskEmbedding d)
    (bd : ∀ t, (G 0).boundary=(G t).boundary)
    (sg : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (G z.1).map z.2))
    (sf : ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × RoundBall.Source d => (F i z.1).map z.2))
    {R : ℝ} (edge : ∀ t, t=0 ∨ t=1 → (G t).IsTame R ∧ ∀ i, (F i t).IsTameBoundary R) :
    ∃ s k : ℝ → ℝ, ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ k ∧ s 0=0 ∧ s 1=1 ∧ k 0=1 ∧ k 1=1 ∧
      ∀ t, s t∈Icc (0:ℝ) 1 ∧ ∃ hk : 1≤k t,
        ((G (s t)).similarity 0 (k t) (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)).IsTame R ∧
        ∀ i, ((F i (s t)).similarity 0 (k t) (zero_lt_one.trans_le hk)
          (LinearIsometryEquiv.refl ℝ _)).IsTameBoundary R := by
  obtain ⟨hR,v,_,⟨u⟩⟩ := (edge 0 (Or.inl rfl)).1
  obtain ⟨a,ha,host⟩ := u.exists_uniform_isTame_of_compact_source (IP:=𝓡∂ 1) hR
    (fun t : unitInterval => G t.val) (fun t => bd t.val)
    (sg.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd))
  have bounds (i : Bool) := uniform_outer_tube (I:=𝓡∂ 1) (fun t : unitInterval => F i t.val)
    ((sf i).comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd))
  choose b hb tube using bounds
  let e := min a (min (b false) (b true))
  have he : 0<e := lt_min ha (lt_min (hb false) (hb true))
  have eb (i : Bool) : e≤b i := (min_le_right _ _).trans (by cases i <;> simp)
  obtain ⟨s,k,ss,sk,s0,s1,k0,k1,when⟩ := clocks (R:=R) he
  refine ⟨s,k,ss,sk,s0,s1,k0,k1,fun t => ?_⟩
  obtain ⟨st,hk,legs⟩ := when t
  refine ⟨st,hk,?_⟩
  let p : unitInterval := ⟨s t,st⟩
  let iso := LinearIsometryEquiv.refl ℝ (Ambient d)
  have kp := zero_lt_one.trans_le hk
  have lift {w : ℝ} (h : (G (s t)).IsTame w) (c : ∀ i, (F i (s t)).IsTameBoundary w)
      (fit : R≤k t*w) := And.intro (restrict_tame (h.similarity 0 _ kp iso) hR fit)
      (fun i => (SmoothDiskEmbedding.IsTameBoundary.similarity (F i (s t)) 0 _ kp iso (c i)).mono hR fit)
  rcases legs with early|late|large
  · exact lift (edge _ (Or.inl early)).1 (edge _ (Or.inl early)).2 (le_mul_of_one_le_left hR.le hk)
  · exact lift (edge _ (Or.inr late)).1 (edge _ (Or.inr late)).2 (le_mul_of_one_le_left hR.le hk)
  · exact lift (restrict_tame (host p) he (min_le_left _ _))
      (fun i => (tube i p).mono he (eb i)) large
end ExtendibilityPaper.SectionNine.BridgeSpine
