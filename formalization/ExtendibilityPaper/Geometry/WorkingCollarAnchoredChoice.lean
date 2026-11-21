import ExtendibilityPaper.Geometry.WorkingCollarAnchoredTransition
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoherenceProduct

/-!
# Independence of jointly continuous choices of nearby source transitions

The canonical anchored transition agrees with any other jointly continuous
physical lift with the same diagonal inclusion, on one common neighborhood
of both parameters. The fixed reference physical map is only locally
injective; the embeddings into its source retain the physical sheet.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {P : Type*} [TopologicalSpace P]

/-- A jointly continuous alternative to the anchored transition has the
same germ uniformly on the entire compact completed source and on a square
of parameters. No global injectivity of a physical immersion is assumed. -/
theorem exists_open_eq_anchoredTransition
    (p : TameParameterSpace.Point b R) (Q : P → TameParameterSpace.Point b R)
    (E : P → Completion b (4*r) → Completion b (8*r))
    (hr : 0 < r) (hR : 8*r < R)
    (hcover : ∀ q, range (inclusion (b := b) (show 7*r/2 ≤ 8*r by linarith)) ⊆
      range (E q))
    (hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4)
    (hE : Continuous (fun qx : P × Completion b (4*r) => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q))
    (hphysical : ∀ q x,
      p.completedMap (8*r) (E q x) = (Q q).completedMap (4*r) x)
    (D : P → P → Completion b (3*r) → Completion b (4*r))
    (hD : Continuous (fun qsx : (P × P) × Completion b (3*r) =>
      D qsx.1.1 qsx.1.2 qsx.2))
    (hDphysical : ∀ q s x,
      (Q q).completedMap (4*r) (D q s x) = (Q s).completedMap (3*r) x)
    (q₀ : P)
    (hDbase : ∀ x, D q₀ q₀ x = inclusion (by linarith : 3*r ≤ 4*r) x) :
    ∃ V : Set P, IsOpen V ∧ q₀ ∈ V ∧
      ∀ q ∈ V, ∀ s ∈ V, D q s = anchoredTransition E hr hcover hheight q s := by
  have hT := continuous_anchoredTransition E hr hcover hheight hE hinj
  have hg : Continuous (fun qsx : (P × P) × Completion b (3*r) =>
      E qsx.1.1 (D qsx.1.1 qsx.1.2 qsx.2)) :=
    hE.comp ((continuous_fst.comp continuous_fst).prodMk hD)
  have hh : Continuous (fun qsx : (P × P) × Completion b (3*r) =>
      E qsx.1.1 (anchoredTransition E hr hcover hheight qsx.1.1 qsx.1.2 qsx.2)) :=
    hE.comp ((continuous_fst.comp continuous_fst).prodMk hT)
  obtain ⟨V,hV,hq₀,heq⟩ := exists_open_square_eq_of_compact_lifts
    (p.completedMap (8*r)) (p.completedMap_isLocallyInjective (8*r) (by positivity) hR)
    (fun q s x => E q (D q s x))
    (fun q s x => E q (anchoredTransition E hr hcover hheight q s x))
    hg hh q₀
    (fun x => by rw [hDbase,anchoredTransition_diagonal E hr hcover hheight hinj])
    (fun q s x => by
      rw [hphysical,hDphysical,hphysical,
        anchoredTransition_physical E hr hcover hheight p Q hphysical])
  refine ⟨V,hV,hq₀,?_⟩
  intro q hq s hs
  funext x
  exact hinj q (heq q hq s hs x)

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_open_eq_anchoredTransition do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in anchored-transition choice independence"
