import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoleRelativeShrink
import ExtendibilityPaper.MainRelativeFamilyGuard

/-! # Finite guards for actual compatible-hole shrinking paths

The actual upper and lower compatible holes admit constructed relative tame
shrinking paths with finite guards. The width threshold and outer ball precede
the hole width and final target size. Each guard is chosen from the resulting
geometry before microscopic scales, spin systems, or states. Neither a round
terminal hole nor nonempty information-convex fibers is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry
open RoundBall TameRelative TameRelativeFiniteSource
namespace SmoothHoledBall

/-- An actual shrinking path for the original scalar-defined holed source.
The initial reference has the entire closed outer collar; the terminal
physical immersion is an ambient diffeomorphism applied to the original
inclusion. The regularity, path, and finite guard are all constructed before any
microscopic scales or quantum data. -/
def HasGuardedRelativeShrink {d : ℕ} [NeZero d] (g : Ambient d → ℝ) (w : ℝ)
    (c : Ambient d) (L : ℝ) (hL : 0<L) (pole : Ambient d) : Prop :=
  ∃ hg : ContDiff ℝ ∞ g, ∃ hreg : ∀ z, g z=w → 0<‖fderiv ℝ g z‖,
    ∃ hhole : {z | g z≤w} ⊆ ball c L,
      let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
      letI := sourceChartedSpace hg hL hhole reg₀
      letI := boundaryChartedSpace hg hL hhole reg₀
      letI := source_isManifold hg hL hhole reg₀
      letI := boundary_isManifold hg hL hhole reg₀
      letI : CompactSpace (Source g w c L) :=
        isCompact_iff_compactSpace.mp (isCompact_source hg hL hhole)
      ∀ ε : ℝ, 0<ε →
      ∃ e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
        e '' {z | g z≤w} ⊆ ball pole ε ∧
        ∃ r : ℝ, 0<r ∧ r<L ∧
          ∃ ref : Reference (immersedRegion hg hL hhole reg₀).boundary r
              (outerBoundary g w c L),
            ref.base.f=immersedRegion hg hL hhole reg₀ ∧
            (fun x : Source g w c L => x.val) '' ref.collar.region =
              {x : Ambient d | L-r≤dist x c ∧ dist x c≤L} ∧
            ∃ q₁ : Region ref, (∀ x, q₁.val.f.map x=e x.val) ∧
              ∃ γ : Path (Region.basePoint ref) q₁,
                Nonempty (UniformFamilyGuard ref γ (closedBall c L))


/-- Compactness of the actual original source and parameter interval provides
one finite guard for the already constructed path. No extra geometric or
quantum hypotheses are needed. -/
theorem HasRelativeShrink.guarded {d : ℕ} [NeZero d]
    {g : Ambient d → ℝ} {w : ℝ} {c : Ambient d} {L : ℝ} {hL : 0<L}
    {pole : Ambient d} (h : HasRelativeShrink g w c L hL pole) :
    HasGuardedRelativeShrink g w c L hL pole := by
  obtain ⟨hg,hreg,hhole,hpath⟩ := h
  refine ⟨hg,hreg,hhole,?_⟩
  let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
  let := sourceChartedSpace hg hL hhole reg₀
  let := boundaryChartedSpace hg hL hhole reg₀
  let := source_isManifold hg hL hhole reg₀
  let := boundary_isManifold hg hL hhole reg₀
  let : CompactSpace (Source g w c L) :=
    isCompact_iff_compactSpace.mp (isCompact_source hg hL hhole)
  dsimp only
  intro ε hε
  obtain ⟨e,he,r,hr,hrL,ref,href,hcollar,q₁,hq₁,⟨γ⟩⟩ := hpath ε hε
  exact ⟨e,he,r,hr,hrL,ref,href,hcollar,q₁,hq₁,γ,
    nonempty_uniformFamilyGuard ref γ γ.continuous (closedBall c L)
      (isBounded_closedBall (x:=c) (r:=L))⟩

end SmoothHoledBall
namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

include htame hΓ in
/-- Upper compatible holes have actual shrinking paths and finite guards,
with a width threshold and fixed outer ball chosen in advance. -/
theorem exists_regularCompatibleUpperHole_guarded_relative_shrink (c : Ambient d) :
    ∃ w₀ : ℝ, 0<w₀ ∧ w₀≤R/8 ∧ ∃ L : ℝ, ∃ hL : 0<L,
      ∀ (w : ℝ) (hw : 0<w), w≤w₀ →
        SmoothHoledBall.HasGuardedRelativeShrink (F.regularCompatibleUpperFunction i w hw)
          w c L hL (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨w₀,hw₀,hw₀R,L,hL,hshrink⟩ :=
    F.exists_regularCompatibleUpperHole_relative_shrink i htame hΓ c
  exact ⟨w₀,hw₀,hw₀R,L,hL,fun w hw hww₀ => (hshrink w hw hww₀).guarded⟩

include htame hΓ in
/-- Lower compatible holes have the corresponding constructed paths and
finite guards, without a supplied path or quantum witness. -/
theorem exists_regularCompatibleLowerHole_guarded_relative_shrink (c : Ambient d) :
    ∃ w₀ : ℝ, 0<w₀ ∧ w₀≤R/8 ∧ ∃ L : ℝ, ∃ hL : 0<L,
      ∀ (w : ℝ) (hw : 0<w), w≤w₀ →
        SmoothHoledBall.HasGuardedRelativeShrink (F.regularCompatibleLowerFunction i w hw)
          w c L hL (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨w₀,hw₀,hw₀R,L,hL,hshrink⟩ :=
    F.exists_regularCompatibleLowerHole_relative_shrink i htame hΓ c
  exact ⟨w₀,hw₀,hw₀R,L,hL,fun w hw hww₀ => (hshrink w hw hww₀).guarded⟩

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.HasGuardedRelativeShrink,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.HasRelativeShrink.guarded,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUpperHole_guarded_relative_shrink,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleLowerHole_guarded_relative_shrink] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
