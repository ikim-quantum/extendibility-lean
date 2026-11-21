import ExtendibilityPaper.SectionNine.RoundShellStraighteningNested
import ExtendibilityPaper.SectionNine.RoundShellStraighteningConfinement

/-! A jointly smooth confined regular isotopy of the entire material
annulus. Its slices are restrictions of actual ambient diffeomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

/-- The whole filled pair, hence every marked material annulus between the
two balls, is transported by one jointly smooth ambient isotopy. -/
theorem exists_confined_annulus_motion (F G : SmoothDiskEmbedding d)
    (hGF : G.image ⊆ interior F.image) :
    ∃ (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (c : Ambient d) (r : ℝ), 0 < r ∧
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t, H t '' F.image ⊆ F.image) ∧
      H 1 '' F.image = closedBall c r ∧ H 1 '' G.image = closedBall c (r/2) ∧
      H 1 '' (F.image \ interior G.image) = closedBall c r \ ball c (r/2) := by
  obtain ⟨J,hJ,hJ₀,hF,hG⟩ := exists_nested_disk_motion F G hGF
  obtain ⟨H,c,r,hr,hH,hH₀,hfix,hS,hT⟩ := confine_nested_motion J hJ hJ₀ hF hG
  refine ⟨H,c,r,hr,hH,SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH,hH₀,hfix,hS,hT,?_⟩
  have hi : Function.Injective (H 1 : Ambient d → Ambient d) := (H 1).injective
  rw [image_sdiff hi,hS]
  have ho : H 1 '' interior G.image = ball c (r/2) := by
    change (H 1).toHomeomorph '' interior G.image = _
    rw [(H 1).toHomeomorph.image_interior G.image]
    change interior (H 1 '' G.image) = _
    rw [hT,interior_closedBall _ (half_pos hr).ne']
  rw [ho]

variable {E Y M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] (Iₘ : ModelWithCorners ℝ E Y) [TopologicalSpace M] [ChartedSpace Y M]

omit [NeZero d] in
/-- Restriction to any material annulus or marked attachment patch preserves
regularity of the full differential. The same ambient family acts on all
markings, including a patch and its inclusion into the annulus. -/
theorem regular_material_track (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2))
    (a : M → Ambient d) (ha : ContMDiff Iₘ (𝓡 d) ∞ a) (he : IsEmbedding a)
    (hd : ∀ x, Function.Injective (mfderiv Iₘ (𝓡 d) a x)) :
    ContMDiff (𝓘(ℝ,ℝ).prod Iₘ) (𝓡 d) ∞ (fun p : ℝ × M => H p.1 (a p.2)) ∧
      ∀ t, IsEmbedding (H t ∘ a) ∧ ∀ x, Function.Injective (mfderiv Iₘ (𝓡 d) (H t ∘ a) x) := by
  refine ⟨hH.contMDiff.comp (contMDiff_fst.prodMk_space (ha.comp contMDiff_snd)),?_⟩
  intro t
  refine ⟨(H t).toHomeomorph.isEmbedding.comp he,?_⟩
  intro x
  rw [mfderiv_comp x ((H t).contMDiff.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))]
  exact ((H t).mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hd x)

end ExtendibilityPaper.SectionNine.RoundShellStraightening

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_nested_disk_motion,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.confine_nested_motion,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_confined_annulus_motion,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.regular_material_track] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
