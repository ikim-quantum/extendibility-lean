import ExtendibilityPaper.SectionNine.BridgeSpineIndependentEndpoints
import ExtendibilityPaper.SectionNine.BridgeSpineFillingPlacement

/-! Ambient placement of a bridge and its two fillings at their original tame radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame ImmersedRegion TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}

/-- First dilate the endpoint, then perform the prescribed ambient placement in
the dilated coordinates. Either endpoint may use any common terminal factor
above its threshold, so independently placed round targets still coincide. -/
theorem tame_ambient_placement (p : Point b R) (F : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).IsTameBoundary R) (A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sm : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A z.1 z.2)) (start : ∀ x, A 0 x=x)
    {δ : ℝ} (gap : ∀ t∈Icc (0:ℝ) 1, ∀ x∈A t '' (F false).image, ∀ y∈A t '' (F true).image, δ≤dist x y) :
    ∃ K₀ : ℝ, 1≤K₀ ∧ ∀ K≥K₀, ∃ B : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => B z.1 z.2) ∧ (∀ x, B 0 x=x) ∧
      (∀ x, B 1 x=K • A 1 x) ∧ (∀ t, (p.f.postcompose (B t)).IsTame R) ∧
      (∀ i t, ((F i).postcompose (B t)).IsTameBoundary R) ∧
      ∀ t, ∀ x∈B t '' (F false).image, ∀ y∈B t '' (F true).image, δ≤dist x y := by
  let g (t : ℝ) := p.f.postcompose (A t)
  let D (i : Bool) (t : ℝ) := (F i).postcompose (A t)
  have id₀ : A 0 = Diffeomorph.refl (𝓡 d) (Ambient d) ∞ := DFunLike.ext _ _ start
  have g₀ : g 0=p.f := by dsimp only [g]; rw [id₀]; rfl
  have D₀ (i) : D i 0=F i := by dsimp only [D]; rw [id₀]; rfl
  have ss := p.f.contMDiff_postcompose_family A sm
  obtain ⟨a,ha,host⟩ := p.collar.exists_uniform_isTame_of_compact_source (IP:=𝓡∂ 1) p.positive
    (fun t : unitInterval => g t.val) (fun _ => rfl)
    (ss.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd))
  have disk (i : Bool) := uniform_outer_tube (I:=𝓡∂ 1) (fun t : unitInterval => D i t.val)
    ((sm.contMDiff.comp (contMDiff_fst.prodMk_space ((F i).map.contMDiff.comp contMDiff_snd))).comp
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd))
  choose c hc tube using disk
  let w := min a (min (c false) (c true))
  have hw : 0<w := lt_min ha (lt_min (hc false) (hc true))
  have wd (i : Bool) : w≤c i := (min_le_right _ _).trans (by cases i <;> simp)
  refine ⟨max 1 (R/w),le_max_left ..,?_⟩
  intro K hK
  have Kone : 1≤K := (le_max_left ..).trans hK
  have fit : R≤K*w := (div_le_iff₀ hw).mp ((le_max_right ..).trans hK)
  let s (t : ℝ) := Real.smoothTransition (2*t-1)
  let k (t : ℝ) := 1+(K-1)*Real.smoothTransition (2*t)
  have sk : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have st : ContDiff ℝ ∞ s := by dsimp [s]; fun_prop
  have hk (t : ℝ) : 1≤k t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr Kone) (Real.smoothTransition.nonneg _))
  let iso := LinearIsometryEquiv.refl ℝ (Ambient d)
  let B (t : ℝ) := (A (s t)).trans (ambientSimilarity 0 (k t) (zero_lt_one.trans_le (hk t)) iso)
  have act (t : ℝ) (x : Ambient d) : B t x=k t • A (s t) x := zero_add _
  have mono {f : ImmersedRegion d M N} {z : ℝ} (h : f.IsTame z) (le : R≤z) : f.IsTame R := by
    obtain ⟨_,n,curv,⟨collar⟩⟩ := h
    exact ⟨p.positive,n,curv.mono le,⟨collar.restrictScale le⟩⟩
  have tame (t : ℝ) : (p.f.postcompose (B t)).IsTame R ∧ ∀ i, ((F i).postcompose (B t)).IsTameBoundary R := by
    have hpos := zero_lt_one.trans_le (hk t)
    have scale {z : ℝ} (host : (g (s t)).IsTame z) (disk : ∀ i, (D i (s t)).IsTameBoundary z) (le : R≤k t*z) :
        (p.f.postcompose (B t)).IsTame R ∧ ∀ i, ((F i).postcompose (B t)).IsTameBoundary R :=
      ⟨mono (host.similarity 0 _ hpos iso) le,fun i =>
        (SmoothDiskEmbedding.IsTameBoundary.similarity (D i (s t)) 0 _ hpos iso (disk i)).mono p.positive le⟩
    by_cases early : 2*t≤1
    · have h : s t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      apply scale (z:=R)
      · simpa only [h,g₀] using p.isTame
      · simpa only [h,D₀] using ft
      · exact le_mul_of_one_le_left p.positive.le (hk t)
    · have h : k t=K := by simp [k,Real.smoothTransition.one_of_one_le (le_of_not_ge early)]
      let u : unitInterval := ⟨s t,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      obtain ⟨_,n,cu,⟨co⟩⟩ := host u
      exact scale (z:=w) ⟨hw,n,cu.mono (min_le_left ..),⟨co.restrictScale (min_le_left ..)⟩⟩
        (fun i => (tube i u).mono hw (wd i)) (h ▸ fit)
  refine ⟨B,?_,?_,?_,fun t => (tame t).1,fun i t => (tame t).2 i,?_⟩
  · simp only [act]
    exact (sk.comp contDiff_fst).smul (sm.comp ((st.comp contDiff_fst).prodMk contDiff_snd))
  · intro x
    rw [act,show s 0=0 from Real.smoothTransition.zero_of_nonpos (by norm_num),start]
    simp [k]
  · intro x
    rw [act,show s 1=1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    simp [k,Real.smoothTransition.one_of_one_le (show (1:ℝ)≤2 by norm_num)]
  · rintro t _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have raw := gap (s t) ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    rw [act,act,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hk t))]
    rw [dist_eq_norm] at raw
    exact raw.trans (le_mul_of_one_le_left (norm_nonneg _) (hk t))

end ExtendibilityPaper.SectionNine.BridgeSpine
