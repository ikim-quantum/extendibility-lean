import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FunProp

/-!
# A genuine open graph from radial path lifts

For a local homeomorphism from a Hausdorff source, individual continuous radial
path lifts through one source point assemble continuously in the radial
endpoint. Their endpoints give an open embedded section over the whole ball.
No globally chosen graph or jointly continuous family of lifts is assumed.
-/

noncomputable section
open Topology unitInterval

namespace ExtendibilityPaper.Geometry

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial contraction, continuous jointly in time and the endpoint. -/
def radialHomotopy (center : E) (r : ℝ) : C(I × Metric.ball center r, E) where
  toFun z := center + (z.1 : ℝ) • ((z.2 : E) - center)
  continuous_toFun := by fun_prop

@[simp]
theorem radialHomotopy_apply (center : E) (r : ℝ) (t : I) (v : Metric.ball center r) :
    radialHomotopy center r (t,v) = center + (t : ℝ) • ((v : E) - center) := rfl

/-- The endpoints of individual radial lifts form a continuous open embedded
section, preserving every property required of the chosen endpoints. -/
theorem exists_radial_section_with_property (p : X → E) (hp : IsLocalHomeomorph p)
    (x₀ : X) (P : X → Prop)
    {r : ℝ} (hr : 0 < r)
    (hlift : ∀ v : Metric.ball (p x₀) r, ∃ Γ : C(I, X),
      Γ 0 = x₀ ∧ (∀ t : I, p (Γ t) = p x₀ + (t : ℝ) • ((v : E) - p x₀)) ∧
      P (Γ 1)) :
    ∃ F : C(Metric.ball (p x₀) r, X),
      (∀ v, p (F v) = (v : E)) ∧
      F ⟨p x₀, by simpa using hr⟩ = x₀ ∧ IsOpenEmbedding F ∧ ∀ v, P (F v) := by
  classical
  choose Γ hΓ₀ hΓlift hΓP using hlift
  let G : I × Metric.ball (p x₀) r → X := fun z => Γ z.2 z.1
  have hGlift : p ∘ G = radialHomotopy (p x₀) r := by
    funext z
    exact hΓlift z.2 z.1
  have hG₀ : Continuous (fun v : Metric.ball (p x₀) r => G (0,v)) := by
    have hzero : (fun v : Metric.ball (p x₀) r => G (0,v)) = fun _ => x₀ :=
      funext hΓ₀
    rw [hzero]
    exact continuous_const
  have hG : Continuous G := hp.continuous_lift (T2Space.isSeparatedMap p)
    (radialHomotopy (p x₀) r) hGlift hG₀ (fun v => (Γ v).continuous)
  let F : C(Metric.ball (p x₀) r, X) :=
    ⟨fun v => Γ v 1, hG.comp (continuous_const.prodMk continuous_id)⟩
  have hsection : ∀ v : Metric.ball (p x₀) r, p (F v) = (v : E) := by
    intro v
    simpa [F] using hΓlift v 1
  have hcenter : F ⟨p x₀, by simpa using hr⟩ = x₀ := by
    let center : Metric.ball (p x₀) r := ⟨p x₀, by simpa using hr⟩
    have hconstant : Γ center 1 = Γ center 0 :=
      (T2Space.isSeparatedMap p).const_of_comp hp.isLocallyInjective (Γ center).continuous
        (by intro t t'; simp only [hΓlift, center, sub_self, smul_zero, add_zero]) 1 0
    exact hconstant.trans (hΓ₀ center)
  refine ⟨F, hsection, hcenter, ?_, hΓP⟩
  apply hp.isOpenEmbedding_of_comp _ F.continuous
  have heq : p ∘ F = (Subtype.val : Metric.ball (p x₀) r → E) := funext hsection
  rw [heq]
  exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal

/-- The endpoints of individual radial lifts form a continuous open embedded
section over the ball, carrying its center to the prescribed source point. -/
theorem exists_radial_section (p : X → E) (hp : IsLocalHomeomorph p) (x₀ : X)
    {r : ℝ} (hr : 0 < r)
    (hlift : ∀ v : Metric.ball (p x₀) r, ∃ Γ : C(I, X),
      Γ 0 = x₀ ∧ ∀ t : I, p (Γ t) = p x₀ + (t : ℝ) • ((v : E) - p x₀)) :
    ∃ F : C(Metric.ball (p x₀) r, X),
      (∀ v, p (F v) = (v : E)) ∧
      F ⟨p x₀, by simpa using hr⟩ = x₀ ∧ IsOpenEmbedding F := by
  obtain ⟨F, hsection, hcenter, hopen, _⟩ :=
    exists_radial_section_with_property p hp x₀ (fun _ => True) hr (by
      intro v
      obtain ⟨Γ, hΓ₀, hΓlift⟩ := hlift v
      exact ⟨Γ, hΓ₀, hΓlift, trivial⟩)
  exact ⟨F, hsection, hcenter, hopen⟩

end ExtendibilityPaper.Geometry
