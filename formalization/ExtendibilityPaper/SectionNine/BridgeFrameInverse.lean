import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A regular injective compact material chart has a smooth ambient inverse
representative on its physical image. It may have arbitrary further sheets
away from the designated compact set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A selected compact sheet of a smooth immersion with invertible
differential in equal dimensions has an actual smooth left inverse there. -/
theorem compact_sheet_inverse {g : X → E} (hg : ContDiff ℝ ∞ g) {K : Set X}
    (hK : IsCompact K) (hi : InjOn g K)
    (hr : ∀ x∈K, (fderiv ℝ g x).IsInvertible) :
    ∃ j : E → X, ContDiff ℝ ∞ j ∧ ∀ x∈K, j (g x)=x := by
  let S := {x | (fderiv ℝ g x).IsInvertible}
  have hS : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hg.continuous_fderiv (by simp))
  have hchart (x : X) (hx : x∈S) : ∃ e : OpenPartialHomeomorph X E, x∈e.source ∧
      (e : X → E)=g ∧ ContDiffAt ℝ ∞ e.symm (g x) := by
    obtain ⟨B,hB⟩ := hx
    have hd : HasFDerivAt g B.toContinuousLinearMap x := hB ▸ (hg.differentiable (by simp) x).hasFDerivAt
    let e := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
    exact ⟨e,hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),rfl,
      hg.contDiffAt.to_localInverse hd (by simp)⟩
  obtain ⟨U,hU,hKU,hUi⟩ := hi.exists_isOpen_superset hK (fun _ _ => hg.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨e,he,heq,_⟩ := hchart x (hr x hx)
      exact ⟨e.source,e.open_source.mem_nhds he,heq ▸ e.injOn⟩)
  let V := g '' (U∩S)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,⟨hx,hs⟩,rfl⟩
    obtain ⟨e,he,heq,_⟩ := hchart x hs
    change g '' (U∩S)∈𝓝 (g x)
    rw [←heq]
    exact e.image_mem_nhds he ((hU.inter hS).mem_nhds ⟨hx,hs⟩)
  let j := invFunOn g U
  have hj (y : E) (hy : y∈V) : ContDiffAt ℝ ∞ j y := by
    obtain ⟨x,⟨hx,hs⟩,rfl⟩ := hy
    obtain ⟨e,he,heq,hsmooth⟩ := hchart x hs
    apply hsmooth.congr_of_eventuallyEq
    have hn := e.image_mem_nhds he ((hU.inter e.open_source).mem_nhds ⟨hx,he⟩)
    rw [heq] at hn
    filter_upwards [hn] with y hy
    obtain ⟨z,⟨hz,hz'⟩,rfl⟩ := hy
    exact (hUi.leftInvOn_invFunOn hz).trans (by simpa [heq] using (e.left_inv hz').symm)
  have hk : IsCompact (g '' K) := hK.image hg.continuous
  obtain ⟨r,hr',hsub⟩ := hk.exists_cthickening_subset_open hV
    (image_mono (show K⊆U∩S from fun x hx => ⟨hKU hx,hr x hx⟩))
  let B := cthickening r (g '' K)
  have hB : g '' K ⊆ interior B := (self_subset_thickening hr' _).trans
    (interior_maximal (thickening_subset_cthickening r _) isOpen_thickening)
  obtain ⟨χ,hχ,hout,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E)
    (n := ⊤) hk.isClosed hB
  refine ⟨fun y => χ y • j y,contDiff_iff_contDiffAt.mpr (fun y => ?_),?_⟩
  · by_cases hy : y∈V
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hj y hy)
    · apply (contDiffAt_const (c := (0:X))).congr_of_eventuallyEq
      have hn : Bᶜ∈𝓝 y := isClosed_cthickening.isOpen_compl.mem_nhds (fun hb => hy (hsub hb))
      filter_upwards [hn] with z hz
      simp [hout z hz]
  · intro x hx
    change χ (g x) • j (g x)=x
    rw [hχ.self_of_nhdsSet _ (mem_image_of_mem _ hx),one_smul]
    exact hUi.leftInvOn_invFunOn (hKU hx)

end ExtendibilityPaper.SectionNine.BridgeFrame
