import ExtendibilityPaper.SectionNine.ShorteningCapFamily
import ExtendibilityPaper.SectionNine.CapTubeStability
import ExtendibilityPaper.SectionNine.ShorteningStep
import ExtendibilityPaper.Geometry.ImmersedSimilarity

/-! Choose the step divisor and physical scale so that the smooth capped disk
has the actual normal reach used by the Section 5 growth circuit. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.MicroRecipe Geometry.TameGrowth Hairpin Set Filter Metric
open scoped Topology Manifold

private theorem choose_width {good : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, good t)
    {W : ℝ} (hW : 0 < W) : ∃ t w : ℝ, W ≤ w ∧ inverseWidth t = 1/w ∧ good t := by
  have hcont : Continuous inverseWidth := by unfold inverseWidth; fun_prop (disch := intro z; positivity)
  have hzero : inverseWidth 0 < 1/W := by simpa [inverseWidth] using one_div_pos.mpr hW
  have hboth := h.and ((isOpen_lt hcont continuous_const).mem_nhds hzero)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hboth
  let t := ε/2
  have ht : 0<t := half_pos hε
  have htball : t ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact half_lt_self hε
  obtain ⟨hg,hsmall⟩ := hball htball
  have hpos : 0 < inverseWidth t := by unfold inverseWidth; positivity
  refine ⟨t,(inverseWidth t)⁻¹,?_,by simp,hg⟩
  exact (le_inv_comm₀ hW hpos).mpr (by simpa [one_div] using hsmall.le)

private theorem dilate_disk {d : ℕ} [NeZero d] (D : SmoothDiskEmbedding d)
    (ν : D.toImmersedRegion.UnitNormal) {R : ℝ} (c : Geometry.Ambient d) {s : ℝ} (hs : 0<s)
    (hc : D.toImmersedRegion.CurvatureBound ν R)
    (hi : InjOn (WorkingCollar.normalTube D.toImmersedRegion ν) (univ ×ˢ Icc (-R) R)) :
    ∃ (F : SmoothDiskEmbedding d) (n : F.toImmersedRegion.UnitNormal),
      F.image = (fun y => c+s • y) '' D.image ∧
      F.toImmersedRegion.CurvatureBound n (s*R) ∧
      InjOn (WorkingCollar.normalTube F.toImmersedRegion n) (univ ×ˢ Ioo (-(s*R)) (s*R)) := by
  let i := LinearIsometryEquiv.refl ℝ (Geometry.Ambient d)
  let f := D.toImmersedRegion.similarity c s hs i
  let F : SmoothDiskEmbedding d :=
    { map := f.map
      injective := (ambientSimilarity c s hs i).injective.comp D.injective
      differential_injective := f.differential_injective }
  refine ⟨F,D.toImmersedRegion.similarityNormal c s hs i ν,?_,
    D.toImmersedRegion.similarity_curvatureBound c s hs i hc,
    D.toImmersedRegion.similarity_normalTube_injOn c s hs i (hi.mono (prod_mono_right Ioo_subset_Icc_self))⟩
  exact range_comp (fun x : Geometry.Ambient d => c+s • x) D.map

/-- Dimension fixes the bend-to-width ratio and the integer step divisor.
For arbitrarily large widths, one actual cap agrees with the target at
every forward point and satisfies the quantitative normal and curvature
bounds for every pass of the shrinking circuit. -/
theorem exists_tame_forward_cap_above (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧
      ∀ W : ℝ, ∃ (w R : ℝ) (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal),
        W ≤ w ∧ 64*(p:ℝ) ≤ w ∧ 512 ≤ R ∧ 12*(w/p) ≤ R ∧
        F.toImmersedRegion.CurvatureBound ν R ∧
        InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R) ∧
        ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
          (x ∈ F.image ↔ x ∈ tube d (K*w) w p (advance d) (3*w+w/p)) := by
  obtain ⟨K,hlower,hK,D,hfam⟩ := exists_normalized_cap_family_above d lower
  obtain ⟨b,hb,hstable⟩ := CapTubeStability.exists_stable_radius D
  have hK' : 0<K := by linarith
  have hKb := mul_pos hK' hb
  let c := advance d
  have hc := advance_bounds d
  obtain ⟨p,hp⟩ := exists_nat_ge (max (256/c) (12/(K*b)))
  have hp₁ : 256 ≤ (p:ℝ)*c := (div_le_iff₀ hc.1).mp ((le_max_left _ _).trans hp)
  have hp₂ : 12 ≤ (p:ℝ)*(K*b) := (div_le_iff₀ hKb).mp ((le_max_right _ _).trans hp)
  have hp8 : (8:ℝ) ≤ p := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sub_nonneg.mpr hc.2)]
  have hp' : (0:ℝ)<p := by linarith
  obtain ⟨G,hG,hm,hread⟩ := hfam p c hp8 hc.1.le hc.2
  refine ⟨K,p,hlower,hK,hp₁,?_⟩
  intro W
  let B := max (max W (64*(p:ℝ))) (512/(K*b))
  have hW : W ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hwid : 64*(p:ℝ) ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨t,w,hw,he,hgood⟩ := choose_width (hstable G hG hm) (W:=B) (by linarith)
  have hw₁ := hwid.trans hw
  have hw16 : 16 ≤ w := by linarith
  have hkw : 0<K*w := mul_pos hK' (by linarith)
  let L := 3*w+w/(p:ℝ)
  obtain ⟨F,ν,himage,hcF,hiF⟩ :=
    dilate_disk (G t) _ (Hairpin.plane d L 0) hkw hgood.1 hgood.2
  refine ⟨w,(K*w)*b,F,ν,hW.trans hw,hw₁,?_,?_,hcF,hiF,?_⟩
  · have hh := (div_le_iff₀ hKb).mp ((le_max_right _ _ : 512/(K*b) ≤ B).trans hw)
    linarith only [hh]
  · rw [←mul_div_assoc]
    apply (div_le_iff₀ hp').mpr
    nlinarith [mul_nonneg (show 0 ≤ w by linarith) (sub_nonneg.mpr hp₂)]
  · intro x hx
    rw [himage]
    exact hread t w hw16 he x hx

theorem exists_tame_forward_cap (d : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧
      ∀ W : ℝ, ∃ (w R : ℝ) (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal),
        W ≤ w ∧ 64*(p:ℝ) ≤ w ∧ 512 ≤ R ∧ 12*(w/p) ≤ R ∧
        F.toImmersedRegion.CurvatureBound ν R ∧
        InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R) ∧
        ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
          (x ∈ F.image ↔ x ∈ tube d (K*w) w p (advance d) (3*w+w/p)) := by
  obtain ⟨K,p,_,hK,h⟩ := exists_tame_forward_cap_above d 2
  exact ⟨K,p,hK,h⟩

end ExtendibilityPaper.SectionNine.Retraction
