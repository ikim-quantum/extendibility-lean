import ExtendibilityPaper.SectionNine.BridgeFrameRawHandle

/-! Rebuild a full-width labelled attaching sheet after any regular tube
motion which agrees with one ambient diffeomorphism near that end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g h : ℝ × V → Ambient d} {F Cap : Set (Ambient d)}

def LabelledPortSheet.restrictMove (P : LabelledPortSheet g F Cap) (hg : ContDiff ℝ ∞ g)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) {K U : Set ℝ} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K⊆U) (heq : ∀ z : ℝ × V, z.1∈U → h z=A (g z)) :
    LabelledPortSheet h (A '' F) (A '' Cap) where
  sheet := P.sheet∩Prod.fst ⁻¹' K
  compact := P.compact.inter_right (hK.preimage continuous_fst)
  embedded := by
    intro x hx y hy eq
    rw [heq x (hKU hx.2),heq y (hKU hy.2)] at eq
    exact P.embedded hx.1 hy.1 (A.injective eq)
  regular := by
    intro x hx
    have he : h=ᶠ[𝓝 x] A ∘ g := by
      filter_upwards [continuous_fst.continuousAt (hU.mem_nhds (hKU hx.2))] with z hz using heq z hz
    rw [he.fderiv_eq,fderiv_comp _ (A.contDiff.differentiable (by simp) _) (hg.differentiable (by simp) _)]
    obtain ⟨B,hB⟩ := P.regular x hx.1
    let C := A.mfderivToContinuousLinearEquiv (by simp) (g x)
    have hC : C.toContinuousLinearMap=fderiv ℝ A (g x) := by
      change mfderiv (𝓡 d) (𝓡 d) A (g x)=_; rw [mfderiv_eq_fderiv]; rfl
    exact ⟨B.trans C,by rw [←hC,←hB]; rfl⟩
  fiberwise := fun k hk x hx => ⟨P.fiberwise _ hk hx.1,hx.2⟩
  inside := by
    rintro _ ⟨x,hx,rfl⟩
    rw [heq x (hKU hx.2)]
    change A (g x)∈interior (A.toHomeomorph '' F)
    rw [←A.toHomeomorph.image_interior]
    exact mem_image_of_mem _ (P.inside (mem_image_of_mem _ hx.1))
  heights := P.heights
  model := P.model∩Prod.fst ⁻¹' U
  open_model := P.open_model.inter (hU.preimage continuous_fst)
  sheet_in_model := fun x hx => ⟨P.sheet_in_model hx.1,hKU hx.2⟩
  side := fun z hz => by rw [heq z hz.2]; exact (show Injective (A : Ambient d → Ambient d) from A.injective).mem_set_image.trans (P.side _ hz.1)

end ExtendibilityPaper.SectionNine.BridgeFrame
