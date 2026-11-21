import ExtendibilityPaper.Geometry.SmoothRoundIsotopyContainment
import ExtendibilityPaper.Geometry.ConfinedRoundTerminalEnlargement
import ExtendibilityPaper.Geometry.SmoothDiffeomorphRoundTerminalRelativePath

/-! An actual supported roundification gives a relative path at the original
prescribed tame scale. The terminal hole has exactly that radius. All choices
of motion precede the outer radius, and every sufficiently large outer sphere
works. This is the embedded-annulus step of `lem:standard-unit-witness`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundIsotopy
open TameParameterSpace TameRelative SmoothDiffeomorphTransportedLevel
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Convert exact qualitative roundification into an exact radius-Q motion.
The original closed body is contained in the same constructed support ball. -/
theorem Roundifiable.exists_prescribed_radius {S O : Set (Ambient d)} {c : Ambient d}
    (hround : Roundifiable S O c) {Q : ℝ} (hQ : 0<Q) :
    ∃ B : ℝ, 0<B ∧ S⊆ball c B ∧ ∃ H : ℝ→Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
      (∀x, H 0 x=x) ∧
      (∀t∈Icc (0:ℝ) 1, ∀x, x∉ball c B → H t x=x) ∧
      H 1 '' S=closedBall c Q ∧ H 1 '' O=ball c Q := by
  obtain ⟨B,hB,hcover,hsmall⟩ := hround.exists_support_cover
  obtain ⟨r,hr,hrQ,H,hH,hHi,hzero,hS,hO,hfix⟩ := hsmall Q hQ
  obtain ⟨K,hK,hKi,hKzero,hKfix,hKS,hKO⟩ :=
    ConfinedDilation.exists_prescribed_round_terminal c H hr hrQ.le hH hHi hzero
      (fun t _ x hx => hfix t x hx) hS hO
  exact ⟨max B (2*Q),hB.trans_le (le_max_left _ _),
    fun x hx => ball_subset_ball (le_max_left _ _) (hcover hx),
    K,hK,hKi,hKzero,hKfix,hKS,hKO⟩

/-- Actual fixed-scale round paths, with one chosen motion and a threshold
before all outer radii. This proposition records the constructed paths. -/
def HasPrescribedRelativePaths (g : Ambient d→ℝ) (hg : ContDiff ℝ ∞ g)
    (a Q : ℝ) (c : Ambient d) (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖) : Prop :=
    ∃ H : ℝ→Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
      (∀x, H 0 x=x) ∧
      H 1 '' {z | g z≤a}=closedBall c Q ∧ H 1 '' {z | g z<a}=ball c Q ∧
      ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L : ℝ, L₀≤L → ∃hL : 0<L,
        (∀t∈Icc (0:ℝ) 1, ∀x, x∉ball c L → H t x=x) ∧ 4*Q<L ∧
        ∃hholeL : {z | g z≤a}⊆ball c L,
          let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
          letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
          letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
          ∃ref : Reference (SmoothHoledBall.immersedRegion hg hL hholeL reg₀).boundary Q
              (SmoothHoledBall.outerBoundary g a c L),
            (∀x, ref.base.f.map x=x.val) ∧
            ref.base.f.map '' ref.collar.region={x:Ambient d | L-Q≤dist x c ∧ dist x c≤L} ∧
            ∃q₁ : Region ref, ∃γ : Path (Region.basePoint ref) q₁,
              (∀x, q₁.val.f.map x=H 1 x.val) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).val.f.map x=x.val)

/-- Both original endpoints retain scale Q. The relative reference includes
the entire closed Q collar, fixed throughout the constructed path. -/
theorem exists_prescribed_relative_path_all_outer
    (g : Ambient d→ℝ) (hg : ContDiff ℝ ∞ g) {a Q : ℝ} {c : Ambient d}
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖) (hQ : 0<Q)
    (htube : InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z:Ambient d // g z=a} => SmoothLevel.normal g z.val))
      (univ ×ˢ Ioo (-Q) Q))
    (hshape : ∀z:Ambient d, g z=a → ∀v:Ambient d,
      fderiv ℝ g z v=0 → Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖)
    (hround : Roundifiable {z | g z≤a} {z | g z<a} c) :
    HasPrescribedRelativePaths g hg a Q c hreg := by
  obtain ⟨B,hB,hcover,H,hH,hHi,hzero,hfix,hclosed,hopen⟩ :=
    hround.exists_prescribed_radius hQ
  have hterminal : {z | function H g 1 z≤a}=closedBall c Q :=
    (sublevel_eq_image H g 1 a).trans hclosed
  obtain ⟨A,hA,hBA,s,hs,L₀,hL₀,hall⟩ :=
    SmoothDiffeomorphAmplifiedHoledBall.exists_round_terminal_relative_path_all_outer
      H g hH hg hB hcover hreg hfix hzero hQ htube hshape hQ le_rfl hterminal
  refine ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,?_⟩
  intro L hL
  obtain ⟨hlarge,hLpos,hholeL,href⟩ := hall L hL
  have hAs : A≤s*A := by nlinarith [mul_le_mul_of_nonneg_right hs hA.le]
  have hBL : B≤L := by linarith
  refine ⟨hLpos,?_,by linarith,hholeL,href⟩
  intro t ht x hx
  exact hfix t ht x (fun hxB => hx (ball_subset_ball hBL hxB))

end ExtendibilityPaper.Geometry.SmoothRoundIsotopy
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable.exists_prescribed_radius,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer] do
    unless (←getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
