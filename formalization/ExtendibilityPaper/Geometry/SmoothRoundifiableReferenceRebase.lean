import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath
import ExtendibilityPaper.Geometry.TameRelativeReferenceRebase

/-! # Prescribed round paths at a literal inclusion reference

The same ambient motion and path immersions work for any specified reference
whose base is the original inclusion. Full closed collars agree by uniqueness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundIsotopy
open TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]

/-- Replace the existential inclusion reference by a caller's literal
reference, while retaining the chosen ambient motion, the entire closed
collar, and the exterior-fixing and outer-radius estimates. -/
theorem HasPrescribedRelativePaths.for_inclusion_reference
    {g : Ambient d → ℝ} {hg : ContDiff ℝ ∞ g} {a Q : ℝ} {c : Ambient d}
    {hreg : ∀ z, g z = a → 0 < ‖fderiv ℝ g z‖}
    (hpaths : HasPrescribedRelativePaths g hg a Q c hreg) :
    ∃ H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      H 1 '' {z | g z ≤ a} = closedBall c Q ∧ H 1 '' {z | g z < a} = ball c Q ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ ball c L → H t x = x) ∧ 4*Q < L ∧
        ∀ (hL : 0 < L) (hholeL : {z | g z ≤ a} ⊆ ball c L),
          let reg₀ := fun z : {z : Ambient d | g z = a} => hreg z.val z.property
          let := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
          let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
          let := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
          let := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
          ∀ ref : Reference (SmoothHoledBall.immersedRegion hg hL hholeL reg₀).boundary Q
              (SmoothHoledBall.outerBoundary g a c L),
            (∀ x, ref.base.f.map x = x.val) →
            ref.base.f.map '' ref.collar.region =
              {x : Ambient d | L-Q ≤ dist x c ∧ dist x c ≤ L} ∧
            ∃ q₁ : Region ref, ∃ γ : Path (Region.basePoint ref) q₁,
              (∀ x, q₁.val.f.map x = H 1 x.val) ∧
              (∀ u x, L-Q ≤ dist x.val c → (γ u).val.f.map x = x.val) := by
  obtain ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,hall⟩ := hpaths
  refine ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,?_⟩
  intro L hLL
  obtain ⟨hL,hfix,hQL,hholeL,ref,hbase,hcollar,q,γ,hend,hγ⟩ := hall L hLL
  refine ⟨hfix,hQL,?_⟩
  intro hL' hholeL'
  let reg₀ := fun z : {z : Ambient d | g z = a} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL' hholeL' reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL' hholeL' reg₀
  let := SmoothHoledBall.source_isManifold hg hL' hholeL' reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL' hholeL' reg₀
  dsimp only
  intro ref' hbase'
  have he : ref = ref' := Reference.eq_of_base_map_eq ref ref'
    (fun x => (hbase x).trans (hbase' x).symm)
  cases he
  exact ⟨hcollar,q,γ,hend,hγ⟩

end ExtendibilityPaper.Geometry.SmoothRoundIsotopy
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.HasPrescribedRelativePaths.for_inclusion_reference
  unless (← getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
