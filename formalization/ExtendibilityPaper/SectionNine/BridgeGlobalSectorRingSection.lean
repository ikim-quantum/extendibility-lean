import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Lean.Util.CollectAxioms

/-! Local sections of a locally injective map assemble continuously. Each
point of a parameter space carries a base point of the total space and a
continuous section over a closed ball around its position, through that
base point. If the base point varies continuously, evaluating the sections
at a continuously varying position inside the open balls is continuous:
nearby sections agree, by uniqueness of lifts on the convex overlap. -/
noncomputable section
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.GlobalSeed
variable {E Q Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [T2Space Q]
  [TopologicalSpace Z]

omit [NormedSpace ℝ E] [T2Space Q] in
/-- A section through `q₀` is a local inverse on a neighborhood of `q₀`. -/
theorem section_eq_self_nhds (π : Q → E) (hπ : Continuous π) (loc : IsLocallyInjective π)
    {x₀ : E} {ρ : ℝ} (q₀ : Q) (hq₀ : π q₀=x₀) (hρ : 0<ρ)
    (τ : C(closedBall x₀ ρ,Q)) (sec : ∀ y, π (τ y)=y.val)
    (base : τ ⟨x₀,mem_closedBall_self hρ.le⟩=q₀) :
    ∀ᶠ q in 𝓝 q₀, ∃ h : π q∈closedBall x₀ ρ, τ ⟨π q,h⟩=q := by
  obtain ⟨U,hU,hqU,inj⟩ := loc q₀
  let O : Set Q := π ⁻¹' ball x₀ ρ
  have hO : IsOpen O := isOpen_ball.preimage hπ
  let g : O → Q := fun q => τ ⟨π q.val,ball_subset_closedBall q.property⟩
  have hg : Continuous g := τ.continuous.comp ((hπ.comp continuous_subtype_val).subtype_mk _)
  have mem₀ : q₀∈O := by
    change π q₀∈ball x₀ ρ
    rw [hq₀]
    exact mem_ball_self hρ
  have g₀ : g ⟨q₀,mem₀⟩=q₀ := by
    refine (congrArg τ (Subtype.ext ?_)).trans base
    exact hq₀
  have open₁ : IsOpen (Subtype.val '' (g ⁻¹' U)) := hO.isOpenMap_subtype_val _ (hU.preimage hg)
  have mem₁ : q₀∈Subtype.val '' (g ⁻¹' U) := ⟨⟨q₀,mem₀⟩,by change g _∈U; rw [g₀]; exact hqU,rfl⟩
  filter_upwards [open₁.mem_nhds mem₁,hU.mem_nhds hqU] with q hq hqU'
  obtain ⟨⟨q',hq'⟩,hgU,rfl⟩ := hq
  exact ⟨ball_subset_closedBall hq',inj hgU hqU' (sec _)⟩

open Classical in
/-- Continuity of the assembled lift. The centers `m z` need not vary
continuously; only the base points `β z` and the positions `c z` do. -/
theorem continuous_assembled_section (π : Q → E) (hπ : Continuous π) (loc : IsLocallyInjective π)
    {ρ : ℝ} (c : Z → E) (hc : Continuous c) (β : Z → Q) (hβ : Continuous β)
    (m : Z → E) (hm : ∀ z, π (β z)=m z) (near : ∀ z, dist (c z) (m z)<ρ)
    (τ : ∀ z, C(closedBall (m z) ρ,Q)) (sec : ∀ z y, π (τ z y)=y.val)
    (base : ∀ z (h : m z∈closedBall (m z) ρ), τ z ⟨m z,h⟩=β z) :
    Continuous (fun z => τ z ⟨c z,mem_closedBall.mpr (near z).le⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  have hρ : 0<ρ := lt_of_le_of_lt dist_nonneg (near z₀)
  have local₀ := section_eq_self_nhds π hπ loc (β z₀) (hm z₀) hρ (τ z₀) (sec z₀) (base z₀ _)
  let O : Set Z := c ⁻¹' ball (m z₀) ρ
  have hO : IsOpen O := isOpen_ball.preimage hc
  have hz₀ : z₀∈O := mem_ball.mpr (near z₀)
  let G : Z → Q := fun z => if h : c z∈closedBall (m z₀) ρ then τ z₀ ⟨c z,h⟩ else β z₀
  have contG : ContinuousAt G z₀ := by
    have on : ContinuousOn G O := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have eq : O.domRestrict G=fun z : O => τ z₀ ⟨c z.val,ball_subset_closedBall z.property⟩ := by
        funext z
        have h : c z.val∈closedBall (m z₀) ρ := ball_subset_closedBall z.property
        simp only [Set.domRestrict,G,h,↓reduceDIte]
      rw [eq]
      exact (τ z₀).continuous.comp ((hc.comp continuous_subtype_val).subtype_mk _)
    exact on.continuousAt (hO.mem_nhds hz₀)
  apply contG.congr
  filter_upwards [hβ.continuousAt.eventually local₀,hO.mem_nhds hz₀] with z hz hzO
  obtain ⟨hin,same⟩ := hz
  have hcz : c z∈closedBall (m z₀) ρ := ball_subset_closedBall hzO
  change G z=τ z ⟨c z,_⟩
  simp only [G,hcz,↓reduceDIte]
  let C : Set E := closedBall (m z) ρ ∩ closedBall (m z₀) ρ
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp
    ((convex_closedBall (m z) ρ).inter (convex_closedBall (m z₀) ρ)).isPreconnected
  let g₁ : C → Q := fun y => τ z₀ ⟨y.val,y.property.2⟩
  let g₂ : C → Q := fun y => τ z ⟨y.val,y.property.1⟩
  have h₁ : Continuous g₁ := (τ z₀).continuous.comp (continuous_subtype_val.subtype_mk _)
  have h₂ : Continuous g₂ := (τ z).continuous.comp (continuous_subtype_val.subtype_mk _)
  have center : m z∈C := ⟨mem_closedBall_self hρ.le,by rw [←hm z]; exact hin⟩
  have eq : g₁=g₂ := by
    apply (T2Space.isSeparatedMap π).eq_of_comp_eq loc h₁ h₂ _ ⟨m z,center⟩
    · change τ z₀ ⟨m z,_⟩=τ z ⟨m z,_⟩
      rw [base z]
      refine (congrArg (τ z₀) (Subtype.ext ?_)).trans same
      exact (hm z).symm
    · funext y
      change π (τ z₀ _)=π (τ z _)
      rw [sec,sec]
  exact congrFun eq ⟨c z,mem_closedBall.mpr (near z).le,hcz⟩

end ExtendibilityPaper.SectionNine.GlobalSeed

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for decl in #[`ExtendibilityPaper.SectionNine.GlobalSeed.section_eq_self_nhds,
      `ExtendibilityPaper.SectionNine.GlobalSeed.continuous_assembled_section] do
    unless env.contains decl do throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
