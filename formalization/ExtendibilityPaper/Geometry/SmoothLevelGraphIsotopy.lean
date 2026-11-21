import ExtendibilityPaper.Geometry.SmoothLevelGraphMotion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The actual smooth isotopy of a compact regular-level normal graph

The graph height is multiplied by the fixed smooth transition in time.
Canonical normal coordinates give joint forward smoothness. The actual
inverse-family theorem then supplies joint inverse smoothness.
-/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {f:E→ℝ} {a r:ℝ} (hf:ContDiff ℝ ∞ f)
  (hK:IsCompact {x|f x=a}) (hreg:∀x,f x=a→0<‖fderiv ℝ f x‖) (hr:0<r)
  (hinj:InjOn (NormalTube.normalMap (Subtype.val:{x:E//f x=a}→E)
    (fun x=>normal f x.val)) (univ ×ˢ Ioo (-r) r))
  (h:{x:E//f x=a}→ℝ) (hh:Continuous h) (hbound:∀x,|h x|≤r/4)
  (hcurv:∀x,f x=a → r * ‖fderiv ℝ (normal f) x‖≤1)
  (hlocal:∀x:{x:E//f x=a},∃ψ:E→ℝ,ψ x.val=h x ∧ ContDiffAt ℝ ∞ ψ x.val ∧
    ∀ᶠy in 𝓝 x.val,∀hy:f y=a,h ⟨y,hy⟩=ψ y)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
include hbound in
private theorem transition_height_bound (u:ℝ) (x:{x:E//f x=a}) :
    |Real.smoothTransition u*h x|≤r/4 := by
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg u)]
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one u) (abs_nonneg _)).trans
    (by simpa only [one_mul] using hbound x)

omit [FiniteDimensional ℝ E] in
include hlocal in
private theorem transition_height_local (u:ℝ) (x:{x:E//f x=a}) :
    ∃ψ:E→ℝ,ψ x.val=Real.smoothTransition u*h x ∧ ContDiffAt ℝ ∞ ψ x.val ∧
      ∀ᶠy in 𝓝 x.val,∀hy:f y=a,Real.smoothTransition u*h ⟨y,hy⟩=ψ y := by
  obtain ⟨ψ,hψ,hψs,hψe⟩:=hlocal x
  refine ⟨fun y=>Real.smoothTransition u*ψ y,by dsimp only; rw [hψ],contDiffAt_const.mul hψs,?_⟩
  filter_upwards [hψe] with y hy
  intro hyf
  rw [hy hyf]

/-- The actual all-real-time family of ambient diffeomorphisms. -/
def graphIsotopy (u:ℝ) : E ≃ₘ[ℝ] E :=
  graphDiffeomorph hf hK hreg hr hinj (fun x=>Real.smoothTransition u*h x)
    (continuous_const.mul hh) (transition_height_bound h hbound u) hcurv
    (transition_height_local h hlocal u)

@[simp] theorem graphIsotopy_apply (u:ℝ) (z:E) :
    graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal u z=
      graphMotion hf hK hreg hr hinj (fun x=>Real.smoothTransition u*h x)
        (continuous_const.mul hh) (transition_height_bound h hbound u) z := rfl

/-- The full ambient space starts at the identity. -/
theorem graphIsotopy_zero (z:E) :
    graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal 0 z=z := by
  apply graphMotion_zero hf hK hreg hr hinj _ _ _ (fun x=>by simp)

/-- At time one the central level is carried to its literal graph. -/
theorem graphIsotopy_one_level (x:{x:E//f x=a}) :
    graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal 1 x.val=
      x.val+h x • normal f x.val := by
  rw [graphIsotopy_apply,graphMotion_apply_level]
  simp

/-- The same compact tubular support works for every real time. -/
theorem graphIsotopy_fixed (u:ℝ) {z:E} (hz:z∉cthickening (5*r/8) {x|f x=a}) :
    graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal u z=z :=
  graphMotion_fixed hf hK hreg hr hinj _ _ _ hz

/-- Joint forward smoothness is proved from the actual coordinate formula,
including time zero and the fixed exterior. -/
theorem contDiff_graphIsotopy :
    ContDiff ℝ ∞ (fun p:ℝ×E=>graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hz:p.2∈thickening r {x|f x=a}
  · let C:=nearestNormalCoordinates hK r
    have hs:=nearestNormalCoordinates_spec hf hK hreg hz
    have hc:ContDiffAt ℝ ∞ C p.2 :=
      (contDiffOn_nearestNormalCoordinates hf hK hreg hinj hcurv).contDiffAt
        (isOpen_thickening.mem_nhds hz)
    obtain ⟨ψ,hψx,hψ,hψe⟩:=hlocal ⟨(C p.2).1,hs.1⟩
    have hcc:ContDiffAt ℝ ∞ (fun q:ℝ×E=>C q.2) p := hc.comp p contDiffAt_snd
    have hn0:ContDiffAt ℝ ∞ (normal f) (C p.2).1 := contDiffAt_normal hf (hreg _ hs.1)
    have hn:ContDiffAt ℝ ∞ (fun q:ℝ×E=>normal f (C q.2).1) p := by
      simpa only [Function.comp_def] using (ContDiffAt.comp p hn0 hcc.fst)
    have hheight:ContDiffAt ℝ ∞ (fun q:ℝ×E=>Real.smoothTransition q.1*ψ (C q.2).1) p :=
      (Real.smoothTransition.contDiff.contDiffAt.comp p contDiffAt_fst).mul
        (hψ.comp p hcc.fst)
    have hformula:ContDiffAt ℝ ∞ (fun q:ℝ×E=>
        (C q.2).1+SmoothNormalReparametrization.reparametrize (half_pos hr)
          (Real.smoothTransition q.1*ψ (C q.2).1) (C q.2).2 • normal f (C q.2).1) p :=
      hcc.fst.add (((SmoothNormalReparametrization.contDiff_reparametrize (half_pos hr)).contDiffAt.comp p
        (hheight.prodMk hcc.snd)).smul hn)
    apply hformula.congr_of_eventuallyEq
    have he:=hcc.fst.continuousAt.eventually hψe
    have ht:=continuousAt_snd.eventually (isOpen_thickening.mem_nhds hz)
    filter_upwards [he,ht] with q hq hqt
    rw [graphIsotopy_apply,graphMotion_formula hf hK hreg hr hinj _ _ _ hqt]
    dsimp only
    rw [hq (nearestNormalCoordinates_spec hf hK hreg hqt).1]
  · have hzK:p.2∉cthickening (5*r/8) {x|f x=a} :=
      fun h=>hz (cthickening_subset_thickening' hr (by linarith : 5*r/8<r) _ h)
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (isClosed_cthickening.isOpen_compl.mem_nhds hzK)] with q hq
    exact graphIsotopy_fixed hf hK hreg hr hinj h hh hbound hcurv hlocal q.1 hq

/-- The inverse family is jointly smooth without an extra inverse hypothesis. -/
theorem contDiff_graphIsotopy_symm :
    ContDiff ℝ ∞ (fun p:ℝ×E=>(graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal p.1).symm p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family _
    (contDiff_graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal)

/-- Exact image of the whole actual reference level at the final time. -/
theorem graphIsotopy_one_image_level :
    graphIsotopy hf hK hreg hr hinj h hh hbound hcurv hlocal 1 '' {x:E|f x=a}=
      Set.range (fun x:{x:E//f x=a}=>x.val+h x • normal f x.val) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(graphIsotopy_one_level hf hK hreg hr hinj h hh hbound hcurv hlocal ⟨x,hx⟩).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,graphIsotopy_one_level hf hK hreg hr hinj h hh hbound hcurv hlocal x⟩

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphIsotopy_apply,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphIsotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphIsotopy_one_level,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphIsotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiff_graphIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiff_graphIsotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphIsotopy_one_image_level] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
