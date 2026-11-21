import ExtendibilityPaper.SectionNine.ReverseEquatorialMarkedRecipe

/-! # The smooth equatorial cut for the standard configurations of Theorem 9.13

The existence statements for the smooth replacement of an actual standard
recipe and for the separated configuration are repeated for the same disk
with the smooth cut. In the separated configuration the part of the cut in
the core C is a smoothly embedded closed disk, the image of the closed unit
disk under the chart of the cut composed with a collar compression. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open SmoothedRoundedLens NormalizedSmoothReplacement
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
variable {d : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)

/-- The smooth replacement of an actual recipe together with its smooth cut. -/
theorem exists_smoothReplacement_smoothEquatorialCut [NeZero d] (haScale : a≤p.scale) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*smoothedReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*smoothedReplacementConstant d*a) ∧
      Nonempty (SmoothEquatorialCut F (cutWidth d a) (a/16)) ∧
      ∀ b, 0<b → b≤smoothedReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨F,htame,hreach,⟨E⟩,cfg⟩ := p.exists_smoothReplacement_markedEquatorialCut haScale
  exact ⟨F,htame,hreach,⟨E.toSmoothEquatorialCut⟩,cfg⟩

/-- The same statement on the whole thickness window of the recipe. -/
theorem exists_smoothReplacement_all_thicknesses_smoothEquatorialCut [NeZero d] :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*rawRecipeReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*rawRecipeReplacementConstant d*a) ∧
      Nonempty (SmoothEquatorialCut F (cutWidth d (a/3)) (a/48)) ∧
      ∀b, 0<b → b≤rawRecipeReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨F,htame,hreach,⟨E⟩,cfg⟩ := p.exists_smoothReplacement_all_thicknesses_markedEquatorialCut
  exact ⟨F,htame,hreach,⟨E.toSmoothEquatorialCut⟩,cfg⟩

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
variable {d : ℕ} {a R r A S : ℝ}

/-- The scale reduction of an actual recipe together with the smooth cut of
the same disk. The width and clearance of the cut are proportional to the
thickness of the original recipe. -/
theorem exists_smooth_scale_reduction_smoothEquatorialCut [NeZero d]
    (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)
    (hA : 0<A) (hS : 0<S) (hr : 0<r)
    (hlarge : rawRecipeSmoothThreshold d A S*r≤a) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (S*(A*r)) ∧ HasReach (F.equator (Fin.last d)) (S*(A*r)) ∧
      Nonempty (SmoothEquatorialCut F (cutWidth d (a/3)) (a/48)) ∧
      Configuration.Stronger (F.configuration (Fin.last d) (A*r)) p.configuration ∧
      Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) (A*r)).C) ∧
      Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) (A*r)).support) := by
  obtain ⟨F,htame,hreach,⟨E⟩,cfg⟩ := p.exists_smooth_scale_reduction_markedEquatorialCut hA hS hr hlarge
  exact ⟨F,htame,hreach,⟨E.toSmoothEquatorialCut⟩,cfg⟩

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe


namespace ExtendibilityPaper.SectionNine
open Geometry Geometry.MicroRecipe ReverseEquatorialCut ReverseEquatorialSmooth
open scoped ContDiff

/-- The separated configuration of Theorem 9.13 together with the smooth
cross section of its tube. One smooth disk carries the stronger
configuration and a smooth equatorial cut, the image of the closed unit
disk under an injective immersion, with boundary the marked equator. The
cut keeps all properties of the accepted topological cut. In addition the
part of the cut in the core C is a smoothly embedded closed disk, and the
two capped pieces are the two sides of a smooth submersion inside the
smooth body, with independent differentials along the equator. -/
theorem exists_separated_scale_reduction_smoothEquatorialCut {n : ℕ} [NeZero n] {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F : SmoothDiskEmbedding (n+1)) (E : SmoothEquatorialCut F a (b/48)),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧ 4*a ≤ b/48 ∧
      ∃ q : Configuration (Ambient (n+1)), Configuration.Stronger q p.configuration ∧
        q.C = (F.configuration j a).C ∧ q.support = (F.configuration j a).support ∧
        (∀ x ∈ q.B, ∀ y ∈ q.D, a/4 < dist x y) ∧
        (∀ x ∈ E.cut, a ≤ infDist x (range F.boundaryMap) → x ∈ q.C) ∧
        (∀ x ∈ E.cut, infDist x (range F.boundaryMap) < a → x ∈ q.E ∧
          ∃ γ ∈ F.equator j, dist x γ = infDist x (range F.boundaryMap)) ∧
        Disjoint E.cut q.B ∧ Disjoint E.cut q.D ∧
        ∃ (O : Set (Ambient n)) (K : Ambient n → Ambient n), IsOpen O ∧
          closedBall 0 1 ⊆ O ∧ ContDiffOn ℝ ∞ K O ∧ InjOn K O ∧
          (∀ x ∈ O, Function.Injective (fderiv ℝ K x)) ∧
          K '' closedBall 0 1 ⊆ closedBall 0 1 ∧
          (fun x => E.chart (K x)) '' closedBall 0 1 = E.cut ∩ q.C := by
  obtain ⟨F,E,remaining⟩ := exists_separated_scale_reduction_markedEquatorialCut hm hr p hlarge
  exact ⟨F,E.toSmoothEquatorialCut,remaining⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_smoothEquatorialCut,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_all_thicknesses_smoothEquatorialCut,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smooth_scale_reduction_smoothEquatorialCut,
      ``ExtendibilityPaper.SectionNine.exists_separated_scale_reduction_smoothEquatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
