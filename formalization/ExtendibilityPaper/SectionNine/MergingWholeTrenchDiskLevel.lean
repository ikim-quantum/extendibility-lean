import ExtendibilityPaper.SectionNine.BridgeFrameOneSidedLevel
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global defining functions and chains of diffeomorphic bodies

* A closed set with compact frontier which is, on an open set containing the
  frontier, the sublevel of a `C∞` function whose zero set is that frontier,
  has a globally `C∞` defining function: nonpositive exactly on the set, zero
  exactly on the frontier, and equal to the given function near the frontier.
* A family of sets over a compact interval in which every parameter has a
  neighborhood of parameters with diffeomorphic members has diffeomorphic end
  members. The diffeomorphisms are composed along the interval; none is assumed
  beyond the local ones.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging

section Defining
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T Ω : Set E} {Φ : E → ℝ}

/-- A globally `C∞` defining function with exact sublevel and exact zero set. -/
theorem exists_global_defining (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hT : IsClosed T)
    (hfrc : IsCompact (frontier T)) (hmem : ∀ x ∈ Ω, (x ∈ T ↔ Φ x ≤ 0))
    (hfr : frontier T = {x | x ∈ Ω ∧ Φ x = 0}) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, G x ≤ 0 ↔ x ∈ T) ∧ (∀ x, G x = 0 ↔ x ∈ frontier T) ∧
      G =ᶠ[𝓝ˢ (frontier T)] Φ := by
  classical
  have hsubΩ : frontier T ⊆ Ω := fun x hx => by rw [hfr] at hx; exact hx.1
  have hzeroΦ : ∀ x ∈ frontier T, Φ x = 0 := fun x hx => by rw [hfr] at hx; exact hx.2
  obtain ⟨G₀,hG₀s,hG₀⟩ := BridgeFrame.compact_extension_on_open hΩ hfrc hsubΩ hΦ
  obtain ⟨U,hUopen,hUsub,hUeq⟩ := mem_nhdsSet_iff_exists.mp hG₀
  obtain ⟨e,he,hBV⟩ := hfrc.exists_cthickening_subset_open (hUopen.inter hΩ)
    (subset_inter hUsub hsubΩ)
  have inside : frontier T ⊆ interior (cthickening e (frontier T)) :=
    (self_subset_thickening he _).trans
      (interior_maximal (thickening_subset_cthickening e _) isOpen_thickening)
  obtain ⟨χ,one,out,range⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E) (n := ⊤)
    hfrc.isClosed inside
  let σ : E → ℝ := fun x => if x ∈ T then -1 else 1
  have hχ1 : ∀ x ∈ frontier T, χ x = 1 := fun x hx => one.self_of_nhdsSet x hx
  have key : ∀ x, (χ x * G₀ x + (1 - χ x) * σ x ≤ 0 ↔ x ∈ T) ∧
      (χ x * G₀ x + (1 - χ x) * σ x = 0 ↔ x ∈ frontier T) := by
    intro x
    obtain ⟨h0,h1⟩ := range x
    by_cases hxB : x ∈ cthickening e (frontier T)
    · have hxV := hBV hxB
      have hG : G₀ x = Φ x := hUeq hxV.1
      by_cases hxT : x ∈ T
      · have hΦ0 : Φ x ≤ 0 := (hmem x hxV.2).mp hxT
        have hσ : σ x = -1 := by simp [σ,hxT]
        rw [hG,hσ]
        have hprod : χ x * Φ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hΦ0
        refine ⟨iff_of_true (by linarith) hxT,?_,?_⟩
        · intro hz
          have hχ : χ x = 1 := by linarith
          rw [hχ] at hz
          rw [hfr]
          exact ⟨hxV.2,by linarith⟩
        · intro hx
          rw [hχ1 x hx,hzeroΦ x hx]
          ring
      · have hΦ0 : 0 < Φ x := not_le.mp fun h => hxT ((hmem x hxV.2).mpr h)
        have hσ : σ x = 1 := by simp [σ,hxT]
        rw [hG,hσ]
        have hpos : 0 < χ x * Φ x + (1 - χ x) * 1 := by
          rcases le_total (χ x) (1/2) with small | large
          · nlinarith [mul_nonneg h0 hΦ0.le]
          · nlinarith [mul_pos (show 0 < χ x by linarith) hΦ0]
        exact ⟨iff_of_false (not_le.mpr hpos) hxT,
          iff_of_false hpos.ne' fun hx => hxT (hT.frontier_subset hx)⟩
    · have hχ0 : χ x = 0 := out x hxB
      have hxf : x ∉ frontier T := fun hx => hxB (interior_subset (inside hx))
      rw [hχ0]
      by_cases hxT : x ∈ T
      · have hσ : σ x = -1 := by simp [σ,hxT]
        rw [hσ]
        exact ⟨iff_of_true (by norm_num) hxT,iff_of_false (by norm_num) hxf⟩
      · have hσ : σ x = 1 := by simp [σ,hxT]
        rw [hσ]
        exact ⟨iff_of_false (by norm_num) hxT,iff_of_false (by norm_num) hxf⟩
  refine ⟨fun x => χ x * G₀ x + (1 - χ x) * σ x,?_,fun x => (key x).1,fun x => (key x).2,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ frontier T
    · have heq : (fun x => χ x * G₀ x + (1 - χ x) * σ x) =ᶠ[𝓝 x] G₀ := by
        filter_upwards [one.filter_mono (nhds_le_nhdsSet hx)] with z hz
        simp only [hz,one_mul,sub_self,zero_mul,add_zero]
      exact hG₀s.contDiffAt.congr_of_eventuallyEq heq
    · have hσ : ∃ v : ℝ, σ =ᶠ[𝓝 x] fun _ => v := by
        by_cases hxT : x ∈ T
        · have hint : x ∈ interior T := by
            by_contra hni
            exact hx ⟨subset_closure hxT,hni⟩
          refine ⟨-1,?_⟩
          filter_upwards [mem_interior_iff_mem_nhds.mp hint] with z hz
          simp [σ,hz]
        · refine ⟨1,?_⟩
          filter_upwards [hT.isOpen_compl.mem_nhds hxT] with z hz
          simp [σ,show z ∉ T from hz]
      obtain ⟨v,hv⟩ := hσ
      have hχs : ContDiffAt ℝ ∞ (fun x => χ x) x := χ.contMDiff.contDiff.contDiffAt
      exact (hχs.mul hG₀s.contDiffAt).add ((contDiffAt_const.sub hχs).mul
        (contDiffAt_const.congr_of_eventuallyEq hv))
  · filter_upwards [one,hG₀] with z hz₁ hz₂
    simp only [hz₁,hz₂,one_mul,sub_self,zero_mul,add_zero]

end Defining

section Chain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If every parameter of a compact interval has a neighborhood of parameters
whose members are diffeomorphic images of its own member, by diffeomorphisms
fixing a given set pointwise, then the two end members are diffeomorphic
images of each other by a diffeomorphism fixing that set pointwise. -/
theorem exists_diffeomorph_of_local_steps {𝒯 : ℝ → Set E} (R : Set E) {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ τ ∈ Icc a b, ∃ δ > 0, ∀ τ' ∈ Icc a b, |τ' - τ| < δ →
      ∃ Ψ : E ≃ₘ[ℝ] E, Ψ '' 𝒯 τ = 𝒯 τ' ∧ ∀ z ∈ R, Ψ z = z) :
    ∃ Ψ : E ≃ₘ[ℝ] E, Ψ '' 𝒯 a = 𝒯 b ∧ ∀ z ∈ R, Ψ z = z := by
  have trans {x y z : ℝ} {Ψ₁ Ψ₂ : E ≃ₘ[ℝ] E}
      (h₁ : Ψ₁ '' 𝒯 x = 𝒯 y ∧ ∀ w ∈ R, Ψ₁ w = w) (h₂ : Ψ₂ '' 𝒯 y = 𝒯 z ∧ ∀ w ∈ R, Ψ₂ w = w) :
      (Ψ₁.trans Ψ₂) '' 𝒯 x = 𝒯 z ∧ ∀ w ∈ R, (Ψ₁.trans Ψ₂) w = w := by
    refine ⟨by rw [Diffeomorph.coe_trans,image_comp,h₁.1,h₂.1],fun w hw => ?_⟩
    rw [Diffeomorph.coe_trans,Function.comp_apply,h₁.2 w hw,h₂.2 w hw]
  have symm {x y : ℝ} {Ψ : E ≃ₘ[ℝ] E} (h : Ψ '' 𝒯 x = 𝒯 y ∧ ∀ w ∈ R, Ψ w = w) :
      Ψ.symm '' 𝒯 y = 𝒯 x ∧ ∀ w ∈ R, Ψ.symm w = w := by
    refine ⟨by rw [← h.1,Ψ.symm_image_image],fun w hw => ?_⟩
    exact Ψ.injective ((Ψ.apply_symm_apply w).trans (h.2 w hw).symm)
  let S : Set ℝ := {τ | ∃ Ψ : E ≃ₘ[ℝ] E, Ψ '' 𝒯 a = 𝒯 τ ∧ ∀ z ∈ R, Ψ z = z}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxI : x ∈ Icc a b := closure_minimal inter_subset_right isClosed_Icc hx
    obtain ⟨δ,hδ,hstep⟩ := hloc x hxI
    obtain ⟨y,⟨⟨Ψy,hΨy⟩,hyI⟩,hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
    obtain ⟨Ψ,hΨ⟩ := hstep y hyI (by rwa [Real.dist_eq,abs_sub_comm] at hxy)
    exact ⟨⟨Ψy.trans Ψ.symm,trans hΨy (symm hΨ)⟩,hxI⟩
  have ha : a ∈ S := ⟨Diffeomorph.refl 𝓘(ℝ,E) E ∞,by simp,fun _ _ => rfl⟩
  have hgt : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    rintro x ⟨⟨Ψx,hΨx⟩,hxI⟩
    obtain ⟨δ,hδ,hstep⟩ := hloc x ⟨hxI.1,hxI.2.le⟩
    apply mem_of_superset (Ioo_mem_nhdsGT (lt_min (by linarith : x < x+δ) hxI.2))
    intro y hy
    obtain ⟨Ψ,hΨ⟩ := hstep y ⟨hxI.1.trans hy.1.le,(hy.2.trans_le (min_le_right _ _)).le⟩ (by
      rw [abs_lt]
      constructor <;> linarith [hy.1,hy.2.trans_le (min_le_left (x+δ) b)])
    exact ⟨Ψx.trans Ψ,trans hΨx hΨ⟩
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin ha hgt (right_mem_Icc.mpr hab)

end Chain

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.exists_global_defining,
      ``ExtendibilityPaper.SectionNine.StandardMerging.exists_diffeomorph_of_local_steps] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
