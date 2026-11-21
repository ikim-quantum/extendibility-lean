import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallPath
import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReferenceExistence
import ExtendibilityPaper.Geometry.TameFamilyAmplification

/-! # Actual relative tame paths for confined motions of a smooth hole

An ambient motion starting at the identity determines a continuous family on
the original source in one genuine relative parameter space. The positive
radius and the reference, including the full closed outer collar, are
constructed from the smooth hole and motion. The radius may depend on both.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall
open TameParameterSpace TameRelative

private theorem immersion_eq_of_boundary_map
    {d : ℕ} [NeZero d]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
    (f g : ImmersedRegion d M N) (hb : f.boundary = g.boundary)
    (hm : ∀ x, f.map x = g.map x) : f = g := by
  have hm' : f.map = g.map := ContMDiffMap.ext hm
  cases f
  cases g
  cases hb
  cases hm'
  rfl

variable {d : ℕ} [NeZero d]
variable (H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
variable (g : Ambient d → ℝ)
variable (hH : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2))
variable (hg : ContDiff ℝ ∞ g) {w L : ℝ} {c : Ambient d} (hL : 0 < L)
variable (hhole : {z | g z ≤ w} ⊆ ball c L)
variable (hreg : ∀ z, g z = w → 0 < ‖fderiv ℝ g z‖)
variable (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, z ∉ ball c L → H t z = z)
variable (hzero : ∀ z, H 0 z = z)

include hH hfix hzero in
/-- A genuine relative family with the original immersion as reference and
an embedded full closed outer collar, all at one derived positive radius. -/
theorem exists_continuous_relative_family :
    let reg₀ := fun z : {z : Ambient d | g z = w} => hreg z.val z.property
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
    ∃ r : ℝ, 0 < r ∧ r < L ∧
      ∃ ref : Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary r
          (SmoothHoledBall.outerBoundary g w c L),
        ref.base.f = SmoothHoledBall.immersedRegion hg hL hhole reg₀ ∧
        (fun x : SmoothHoledBall.Source g w c L => x.val) '' ref.collar.region =
          {x : Ambient d | L-r ≤ dist x c ∧ dist x c ≤ L} ∧
        ∃ q : ℝ → Region ref, Continuous q ∧ q 0 = Region.basePoint ref ∧
          ∀ u x, (q u).val.f.map x = H (Real.smoothTransition u) x.val := by
  let reg₀ := fun z : {z : Ambient d | g z = w} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  let f₀ := SmoothHoledBall.immersedRegion hg hL hhole reg₀
  obtain ⟨R, hR, _, p, hp, hmap⟩ :=
    exists_continuous_fixedSource_family H g hH hg hL hhole hreg hfix
  obtain ⟨r, hr, hrmin, ref, href, hval, hcollar⟩ :=
    SmoothHoledBall.exists_relativeReference_lt hg hL hhole reg₀ hR
  have hrR : r ≤ R := (hrmin.trans_le (min_le_left _ _)).le
  have hrL : r < L := hrmin.trans_le (min_le_right _ _)
  let p' : ℝ → Point f₀.boundary r := fun u => (p u).restrictScale hr hrR
  have hp' : Continuous p' := (Point.continuous_restrictScale hr hrR).comp hp
  have hmap' : ∀ u x, (p' u).f.map x = H (Real.smoothTransition u) x.val := hmap
  have hbase : p' 0 = ref.base := by
    apply Point.eq_of_immersion_eq
    apply immersion_eq_of_boundary_map
    · exact (p' 0).boundary_eq.trans ref.base.boundary_eq.symm
    · intro x
      rw [hmap', Real.smoothTransition.zero, hzero, hval]
  have hfixed : ∀ u n, n ∈ SmoothHoledBall.outerBoundary g w c L →
      (p' u).f.map (f₀.boundary.inclusion n) =
        ref.base.f.map (f₀.boundary.inclusion n) := by
    intro u n hn
    rw [hmap', hval]
    change H (Real.smoothTransition u) n.val = n.val
    apply hfix _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hn' : dist n.val c = L := hn
    exact fun hz => (ne_of_lt hz) hn'
  obtain ⟨q, hq, heq⟩ := ref.covers_fixed_boundary_family p' hp' 0 hbase hfixed
  refine ⟨r, hr, hrL, ref, href, hcollar, q, hq, ?_, ?_⟩
  · apply Subtype.ext
    exact (heq 0).trans hbase
  · intro u x
    rw [heq]
    exact hmap' u x

include hH hfix hzero in
/-- Restriction to the unit interval gives an actual relative tame path
from the original source to its time-one image, retaining the physical map
at every time and the literal full closed outer collar. -/
theorem exists_relative_tame_path :
    let reg₀ := fun z : {z : Ambient d | g z = w} => hreg z.val z.property
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
    ∃ r : ℝ, 0 < r ∧ r < L ∧
      ∃ ref : Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary r
          (SmoothHoledBall.outerBoundary g w c L),
        ref.base.f = SmoothHoledBall.immersedRegion hg hL hhole reg₀ ∧
        (fun x : SmoothHoledBall.Source g w c L => x.val) '' ref.collar.region =
          {x : Ambient d | L-r ≤ dist x c ∧ dist x c ≤ L} ∧
        ∃ q₁ : Region ref, (∀ x, q₁.val.f.map x = H 1 x.val) ∧
          ∃ γ : Path (Region.basePoint ref) q₁,
            ∀ u x, (γ u).val.f.map x = H (Real.smoothTransition u.val) x.val := by
  let reg₀ := fun z : {z : Ambient d | g z = w} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  obtain ⟨r, hr, hrL, ref, href, hcollar, q, hq, hq0, hmap⟩ :=
    exists_continuous_relative_family H g hH hg hL hhole hreg hfix hzero
  let γ : Path (Region.basePoint ref) (q 1) := {
    toFun := fun u => q u.val
    continuous_toFun := hq.comp continuous_subtype_val
    source' := hq0
    target' := rfl }
  refine ⟨r, hr, hrL, ref, href, hcollar, q 1, ?_, γ, ?_⟩
  · intro x
    simpa only [Real.smoothTransition.one] using hmap 1 x
  · exact fun u x => hmap u.val x

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_continuous_relative_family,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_relative_tame_path] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
