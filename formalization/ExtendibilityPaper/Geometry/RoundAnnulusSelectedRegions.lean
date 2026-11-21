import ExtendibilityPaper.Geometry.RoundAnnulusCompletion
import ExtendibilityPaper.Geometry.RoundAnnulusRegions
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut

/-! Literal selected regions of the round annulus.
The outer spherical boundary is fixed. Negative selected cuts erode only
the inner boundary, and its exterior witness has a strict radial cutoff. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus
open WorkingCollar

variable (d : ℕ) [NeZero d]

/-- Exactly the outer spherical boundary component. -/
def fixedOuter : Set (Boundary d) := range Sum.inl

omit [NeZero d] in
theorem fixedOuter_clopen : IsClopen (fixedOuter d) :=
  ⟨isClosed_range_inl,isOpen_range_inl⟩

omit [NeZero d] in
@[simp] theorem outer_mem_fixedOuter (n : RoundBall.Boundary d) : Sum.inl n ∈ fixedOuter d :=
  ⟨n,rfl⟩

omit [NeZero d] in
@[simp] theorem inner_not_mem_fixedOuter (n : RoundBall.Boundary d) : Sum.inr n ∉ fixedOuter d := by
  rintro ⟨m,h⟩
  cases h

/-- Only the inner shallow collar is deleted. This is an equality of actual
source regions, independent of physical injectivity of the completion. -/
theorem selectedDeepOriginal_eq (center : Ambient d) (L w κ k : ℝ)
    (hw : 0 < w) (hwL : w < L) (hκw : κ ≤ w/2) (hkκ : k ≤ κ) :
    selectedDeepOriginal (collar d center L w κ hw hwL hκw) (fixedOuter d) k =
      outerStrip d w (w-k) := by
  ext p
  constructor
  · intro hp
    by_contra hn
    have hdepth : w*(1-p.2.val) < k := by
      change ¬w*p.2.val ≤ w-k at hn
      linarith
    let t : EuclideanHalfSpace 1 := RadialCollar.half (w*(1-p.2.val))
      (mul_nonneg hw.le (sub_nonneg.mpr p.2.property.2))
    have ht : RadialCollar.depth d (Sum.inr p.1,t) < κ := hdepth.trans_le hkκ
    apply hp
    refine ⟨(Sum.inr p.1,t),⟨inner_not_mem_fixedOuter d p.1,hdepth⟩,?_⟩
    change RadialCollar.forward d w (Sum.inr p.1,t) = p
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rw [RadialCollar.forward_right_val d w κ hw hκw p.1 t ht]
      change 1-w*(1-p.2.val)/w = p.2.val
      rw [mul_div_cancel_left₀ _ hw.ne']
      ring
  · intro hp
    rintro ⟨⟨n,t⟩,⟨hn,ht⟩,he⟩
    cases n with
    | inl n => exact hn (outer_mem_fixedOuter d n)
    | inr n =>
      have htκ : RadialCollar.depth d (Sum.inr n,t) < κ := ht.trans_le hkκ
      have hv := RadialCollar.forward_right_val d w κ hw hκw n t htκ
      have hs := congrArg (fun q : Source d => q.2.val) he
      change (RadialCollar.forward d w (Sum.inr n,t)).2.val = p.2.val at hs
      rw [hv] at hs
      have hs' : w*p.2.val = w-t.val 0 := by
        rw [← hs]
        field_simp
      change w*p.2.val ≤ w-k at hp
      rw [hs'] at hp
      change t.val 0 < k at ht
      linarith

/-- Every genuine normal collar agrees with the explicit radial collar on
its actual source, since the original physical shell is globally embedded. -/
theorem collar_chart_eq (center : Ambient d) (L w κ : ℝ)
    (hw : 0 < w) (hwL : w < L) (hκw : κ ≤ w/2)
    (u : (immersion d center L w hw hwL).InnerNormalCollar
      (normal d center L w hw hwL) κ)
    (p : Boundary d × EuclideanHalfSpace 1) (hp : ImmersedRegion.collarParameter p < κ) :
    u.chart p = (collar d center L w κ hw hwL hκw).chart p := by
  apply physicalMap_injective d center L w hw hwL
  have hu : p ∈ u.chart.source := by rwa [u.source_eq]
  exact (u.normal_formula p hu).trans
    ((collar d center L w κ hw hwL hκw).normal_formula p hp).symm

theorem selectedDeepOriginal_eq_of_collar (center : Ambient d) (L w κ k : ℝ)
    (hw : 0 < w) (hwL : w < L) (hκw : κ ≤ w/2) (hkκ : k ≤ κ)
    (u : (immersion d center L w hw hwL).InnerNormalCollar
      (normal d center L w hw hwL) κ) :
    selectedDeepOriginal u (fixedOuter d) k = outerStrip d w (w-k) := by
  rw [← selectedDeepOriginal_eq d center L w κ k hw hwL hκw hkκ]
  apply congrArg compl
  ext x
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,(collar_chart_eq d center L w κ hw hwL hκw u p
      (hp.2.trans_le hkκ)).symm.trans he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,(collar_chart_eq d center L w κ hw hwL hκw u p
      (hp.2.trans_le hkκ)).trans he⟩

theorem selectedCut_neg_eq_original_outerStrip (center : Ambient d) (L w κ a k : ℝ)
    (hw : 0 < w) (hwL : w < L) (hκw : κ ≤ w/2)
    (ha : 0 ≤ a) (hk : 0 < k) (hka : k ≤ a) (haκ : a < κ) :
    selectedCut (collar d center L w κ hw hwL hκw) a a (fixedOuter d) (-k) =
      original (boundary d) a '' outerStrip d w (w-k) := by
  rw [selectedCut_neg_eq_original_image _ a a k ha hk hka haκ,
    selectedDeepOriginal_eq d center L w κ k hw hwL hκw (hka.trans haκ.le)]
  rfl

theorem completedPhysicalMap_image_visibleRegion (center : Ambient d) (L w a : ℝ)
    (hw : 0 < w) (hwL : w < L) :
    completedPhysicalMap d center L w hw hwL a '' visibleRegion (boundary d) a =
      shell d center L w := by
  ext x
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    rw [completedPhysicalMap_original]
    exact (physicalMap_range d center L w hw hwL) ▸ mem_range_self p
  · intro hx
    obtain ⟨p,hp⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hx
    refine ⟨original (boundary d) a p,⟨p,rfl⟩,?_⟩
    exact (completedPhysicalMap_original d center L w hw hwL a p).trans hp

theorem completedPhysicalMap_image_selectedCut_neg (center : Ambient d) (L w κ a k : ℝ)
    (hw : 0 < w) (hwL : w < L) (hκw : κ ≤ w/2)
    (ha : 0 ≤ a) (hk : 0 < k) (hka : k ≤ a) (haκ : a < κ) :
    completedPhysicalMap d center L w hw hwL a ''
      selectedCut (collar d center L w κ hw hwL hκw) a a (fixedOuter d) (-k) =
      shell d center L (w-k) := by
  have hs := selectedCut_neg_eq_original_outerStrip d center L w κ a k hw hwL hκw ha hk hka haκ
  have hp := physicalMap_image_outerStrip d center L w (w-k) hw hwL
    (by have := hka.trans haκ.le |>.trans hκw; linarith) (by linarith)
  ext x
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨p,hp',hpz⟩ := hs ▸ hz
    rw [← hpz,completedPhysicalMap_original] at he
    exact hp ▸ ⟨p,hp',he⟩
  · intro hx
    obtain ⟨p,hp',he⟩ := hp.symm ▸ hx
    refine ⟨original (boundary d) a p,hs.symm ▸ ⟨p,hp',rfl⟩,?_⟩
    exact (completedPhysicalMap_original d center L w hw hwL a p).trans he

/-- In particular the theorem applies to `point.collar`, without identifying
its chosen witness definitionally with the explicit collar implementation. -/
theorem completedPhysicalMap_image_selectedCut_neg_of_collar (center : Ambient d)
    (L w κ a k : ℝ) (hw : 0 < w) (hwL : w < L) (hκw : κ ≤ w/2)
    (ha : 0 ≤ a) (hk : 0 < k) (hka : k ≤ a) (haκ : a < κ)
    (u : (immersion d center L w hw hwL).InnerNormalCollar
      (normal d center L w hw hwL) κ) :
    completedPhysicalMap d center L w hw hwL a '' selectedCut u a a (fixedOuter d) (-k) =
      shell d center L (w-k) := by
  have he : selectedCut u a a (fixedOuter d) (-k) =
      selectedCut (collar d center L w κ hw hwL hκw) a a (fixedOuter d) (-k) := by
    rw [selectedCut_neg_eq_original_image u a a k ha hk hka haκ,
      selectedCut_neg_eq_original_image _ a a k ha hk hka haκ,
      selectedDeepOriginal_eq_of_collar d center L w κ k hw hwL hκw (hka.trans haκ.le) u,
      selectedDeepOriginal_eq d center L w κ k hw hwL hκw (hka.trans haκ.le)]
  rw [he]
  exact completedPhysicalMap_image_selectedCut_neg d center L w κ a k hw hwL hκw ha hk hka haκ

/-- The selected witness adds only the strict exterior collar of the inner
sphere. The outer boundary remains closed and receives no exterior factors. -/
theorem completedPhysicalMap_image_selectedWitnessRegion (center : Ambient d)
    (L w a t : ℝ) (hw : 0 < w) (hwL : w < L) (ht : 0 < t) (hta : t ≤ a)
    (haL : a < L-w) :
    completedPhysicalMap d center L w hw hwL a ''
      selectedWitnessRegion (boundary d) a (fixedOuter d) t =
        {x | L-w-t < dist x center ∧ dist x center ≤ L} := by
  have ha : 0 ≤ a := ht.le.trans hta
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases hz with hv | ⟨⟨n,s⟩,⟨hn,hs⟩,rfl⟩
    · have hh : completedPhysicalMap d center L w hw hwL a z ∈ shell d center L w :=
        completedPhysicalMap_image_visibleRegion d center L w a hw hwL ▸ ⟨z,hv,rfl⟩
      exact ⟨by have := hh.1; linarith,hh.2⟩
    · cases n with
      | inl n => exact (hn (outer_mem_fixedOuter d n)).elim
      | inr n =>
        rw [mem_ofPred_eq,completedPhysicalMap_dist d center L w hw hwL a ha haL,
          completionRadius_outer_inr]
        exact ⟨by linarith,by linarith [s.property.2]⟩
  · rintro ⟨hl,hu⟩
    by_cases hin : L-w ≤ dist x center
    · have hx : x ∈ shell d center L w := ⟨hin,hu⟩
      obtain ⟨z,hz,he⟩ :=
        (completedPhysicalMap_image_visibleRegion d center L w a hw hwL).symm ▸ hx
      exact ⟨z,Or.inl hz,he⟩
    · have hd : 0 < dist x center := by linarith
      have hx : x-center ≠ 0 := norm_ne_zero_iff.mp (by
        simpa only [dist_eq_norm] using hd.ne')
      let n : RoundBall.Boundary d :=
        ⟨‖x-center‖⁻¹ • (x-center),by
          rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
      let s : Icc (-a) 0 := ⟨dist x center-(L-w),by constructor <;> linarith⟩
      refine ⟨outer (boundary d) a (Sum.inr n,s),
        Or.inr ⟨(Sum.inr n,s),⟨inner_not_mem_fixedOuter d n,?_⟩,rfl⟩,?_⟩
      · change -t < dist x center-(L-w)
        linarith
      · rw [completedPhysicalMap_outer_inr]
        have hs : L-w+s.val = dist x center := by dsimp only [s]; ring
        rw [hs]
        change center + dist x center • (‖x-center‖⁻¹ • (x-center)) = x
        rw [dist_eq_norm,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
        abel

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.fixedOuter_clopen,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.selectedDeepOriginal_eq,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.selectedDeepOriginal_eq_of_collar,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_image_visibleRegion,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_image_selectedCut_neg,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_image_selectedCut_neg_of_collar,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_image_selectedWitnessRegion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
