import ExtendibilityPaper.MainRelativeFamilyGuard
import ExtendibilityPaper.Geometry.RoundAnnulusRelativeReference

/-!
# One finite guard for the three good-triple paths

The paths are supplied as geometric relative deformations. Their compact
images determine one guard containing the original physical ball, before
microscopic radii, spin systems, data domains or states are chosen. Every
later domain containing this guard admits the complete working sources of
all three paths. Constructing the paths themselves remains separate.
-/

noncomputable section
open Set Topology Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundGoodTripleGuard
open Geometry Geometry.RoundAnnulus Geometry.TameRelative TameRelativeFiniteSource
variable {d : ℕ} [NeZero d]
variable (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4*R ≤ L)

/-- Three actual relative deformations, indexed as host, left and right.
This package has no microscopic radius, buffer or quantum parameter. -/
structure Paths where
  point : Fin 3 → Region (terminalReference d center L R hR hL)
  path : ∀ i, Path (point i) (Region.basePoint (terminalReference d center L R hR hL))

namespace Paths
variable {center L R hR hL}
variable (P : Paths center L R hR hL)

/-- The compact union of the three path images. -/
def family (z : Fin 3 × unitInterval) : Region (terminalReference d center L R hR hL) :=
  P.path z.1 z.2

theorem continuous_family : Continuous P.family := by
  exact ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun i => (P.path i).toContinuousMap,continuous_of_discreteTopology⟩

private theorem exists_guard :
    ∃ G : UniformFamilyGuard (terminalReference d center L R hR hL)
      P.family (closedBall center L),
      G.ceiling = (MainScales.constants d).macroscopic*R := by
  obtain ⟨G,hG,hbuffer⟩ := exists_uniform_family_guard
    (terminalReference d center L R hR hL) P.family P.continuous_family
    (R/2) (by positivity)
  obtain ⟨B,hB,hbound⟩ := (isBounded_closedBall (x := center) (r := L)).exists_pos_norm_le
  refine ⟨{
    radius := max G B
    ceiling := (MainScales.constants d).macroscopic*R
    radius_pos := hG.trans_le (le_max_left _ _)
    ceiling_pos := mul_pos (MainScales.constants d).macroscopic_pos hR
    support_subset := ?_
    scale_bound := le_rfl
    buffer := ?_ },rfl⟩
  · intro x hx
    simpa only [mem_closedBall,dist_zero_right] using
      (hbound x hx).trans (le_max_right G B)
  · intro r hr hscale z
    have h512 := MainScales.reconstruction_bound hr (MainScales.constants_transport_bound hr hscale)
    exact (hbuffer (8*r) (by linarith) z).mono
      (closedBall_subset_closedBall (le_max_left G B))

/-- The original ball and every complete path source fit in one guard.
Its scale ceiling is exactly the common main scale, without a further
shape-dependent restriction on the microscopic radii. -/
def guard : UniformFamilyGuard (terminalReference d center L R hR hL)
    P.family (closedBall center L) := Classical.choose P.exists_guard

theorem guard_ceiling : P.guard.ceiling = (MainScales.constants d).macroscopic*R :=
  Classical.choose_spec P.exists_guard

theorem le_guard_ceiling {r : ℝ} (hscale : r ≤ (MainScales.constants d).macroscopic*R) :
    r ≤ P.guard.ceiling := by
  rw [P.guard_ceiling]
  exact hscale

variable {r : ℝ} (hr : 0 < r) (hceiling : r ≤ P.guard.ceiling)
variable {U : Set (Ambient d)} (hguard : closedBall 0 P.guard.radius ⊆ U)

include hceiling in
theorem scale_bound : r ≤ (MainScales.constants d).macroscopic*R :=
  hceiling.trans P.guard.scale_bound

include hguard in
theorem window_subset : closedBall center L ⊆ U :=
  P.guard.support_subset.trans hguard

include hr hceiling hguard in
/-- Every original relative endpoint has the full prescribed buffer. -/
theorem point_buffer (i : Fin 3) : (P.point i).val.HasDataBuffer U (8*r) := by
  have h := (P.guard.buffer hr hceiling (i,0)).mono hguard
  simpa only [family,Path.source] using h

include P hr hceiling hguard in
/-- The shared terminal has the same full buffer. -/
theorem terminal_buffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r) := by
  have h := (P.guard.buffer hr hceiling (0,1)).mono hguard
  change ((P.path 0) 1).val.HasDataBuffer U (8*r) at h
  rw [(P.path 0).target] at h
  exact h

/-- A buffered endpoint retains its original immersion and fixed collar. -/
def bufferedPoint (i : Fin 3) :
    BufferedRegion (terminalReference d center L R hR hL) (8*r) U :=
  ⟨P.point i,P.point_buffer hr hceiling hguard i⟩

/-- The entire original deformation, with its complete data admission. -/
def bufferedPath (i : Fin 3) : Path (P.bufferedPoint hr hceiling hguard i)
    ⟨Region.basePoint (terminalReference d center L R hR hL),
      P.terminal_buffer hr hceiling hguard⟩ where
  toFun t := ⟨P.path i t,(P.guard.buffer hr hceiling (i,t)).mono hguard⟩
  continuous_toFun := (P.path i).continuous.subtype_mk _
  source' := Subtype.ext (P.path i).source
  target' := Subtype.ext (P.path i).target

@[simp] theorem bufferedPoint_val (i : Fin 3) :
    (P.bufferedPoint hr hceiling hguard i).val = P.point i := rfl

@[simp] theorem bufferedPath_val (i : Fin 3) (t : unitInterval) :
    (P.bufferedPath hr hceiling hguard i t).val = P.path i t := rfl

end Paths
end ExtendibilityPaper.RoundGoodTripleGuard

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundGoodTripleGuard.Paths.family,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.continuous_family,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.guard,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.guard_ceiling,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.le_guard_ceiling,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.scale_bound,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.window_subset,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.point_buffer,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.terminal_buffer,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPoint,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPath,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPoint_val,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPath_val] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
