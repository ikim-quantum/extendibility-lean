import ExtendibilityPaper.MainRelativeFiniteSource

/-! # Finite-source guards chosen before the microscopic radii

For a supplied compact continuous geometric family and a bounded physical
support, one guard and one positive scale ceiling suffice for all smaller
reference radii and all finite quantum sources. These are constructed from
geometry alone. Constructing the annular families required by large-smooth
recovery remains a separate geometric theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativeFiniteSource
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open Transport
universe u v w uA uP
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {P : Type uP} [TopologicalSpace P]

/-- Pure geometric bounds, with no spin system, state, or microscopic radius
among the parameters. Existence is proved below, including empty families. -/
structure UniformFamilyGuard (F : Reference b R fixed) (f : P → Region F)
    (support : Set (Ambient d)) where
  radius : ℝ
  ceiling : ℝ
  radius_pos : 0 < radius
  ceiling_pos : 0 < ceiling
  support_subset : support ⊆ Metric.closedBall 0 radius
  scale_bound : ceiling ≤ (MainScales.constants d).macroscopic*R
  buffer : ∀ {r : ℝ}, 0 < r → r ≤ ceiling → ∀ x,
    (f x).val.HasDataBuffer (Metric.closedBall 0 radius) (8*r)

/-- The support and all completed sources fit in a single finite guard.
The scale ceiling is positive even for an empty family or support. -/
theorem nonempty_uniformFamilyGuard [CompactSpace P]
    (F : Reference b R fixed) (f : P → Region F) (hf : Continuous f)
    (support : Set (Ambient d)) (hsupport : Bornology.IsBounded support) :
    Nonempty (UniformFamilyGuard F f support) := by
  have hR : 0 < R := F.base.positive
  obtain ⟨G,hG,hbuffer⟩ := exists_uniform_family_guard F f hf (R/2) (by positivity)
  obtain ⟨L,hL,hLbound⟩ := hsupport.exists_pos_norm_le
  refine ⟨{
    radius := max G L
    ceiling := min (R/16) ((MainScales.constants d).macroscopic*R)
    radius_pos := lt_of_lt_of_le hG (le_max_left _ _)
    ceiling_pos := lt_min (by positivity) (mul_pos (MainScales.constants d).macroscopic_pos hR)
    support_subset := ?_
    scale_bound := min_le_right _ _
    buffer := ?_ }⟩
  · intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (hLbound x hx).trans (le_max_right G L)
  · intro r hr hceiling x
    have hrwidth : r ≤ R/16 := hceiling.trans (min_le_left _ _)
    exact (hbuffer (8*r) (by linarith) x).mono
      (Metric.closedBall_subset_closedBall (le_max_left G L))

/-- A named guard chosen before all microscopic scales and quantum data. -/
def uniformFamilyGuard [CompactSpace P]
    (F : Reference b R fixed) (f : P → Region F) (hf : Continuous f)
    (support : Set (Ambient d)) (hsupport : Bornology.IsBounded support) :
    UniformFamilyGuard F f support :=
  Classical.choice (nonempty_uniformFamilyGuard F f hf support hsupport)

/-- Finite catalogs have a common positive radius and scale ceiling, also
when the catalog is empty. The construction has no quantum input. -/
theorem exists_common_guard_bounds {ι : Type*} [Fintype ι]
    (radius ceiling : ι → ℝ) (hceiling : ∀ i, 0 < ceiling i) :
    ∃ G ε : ℝ, 0 < G ∧ 0 < ε ∧ ∀ i, radius i ≤ G ∧ ε ≤ ceiling i := by
  classical
  let ε : ℝ := ∏ i, min (ceiling i) 1
  refine ⟨1 + ∑ i, |radius i|,ε,?_,?_,?_⟩
  · positivity
  · exact Finset.prod_pos (fun i _ => lt_min (hceiling i) zero_lt_one)
  · intro i
    constructor
    · have hi := Finset.single_le_sum (fun j _ => abs_nonneg (radius j)) (Finset.mem_univ i)
      exact (le_abs_self _).trans (hi.trans (by linarith))
    · have hp := Finset.prod_le_prod_of_subset_of_le_one₀
        (s:={i}) (t:=Finset.univ) (f:=fun j => min (ceiling j) (1:ℝ))
        (Finset.subset_univ _) (fun j _ => (lt_min (hceiling j) zero_lt_one).le)
        (fun j _ _ => min_le_right _ _)
      exact (by simpa only [Finset.prod_singleton,ε] using hp : ε ≤ min (ceiling i) 1).trans
        (min_le_left _ _)

namespace UniformFamilyGuard
variable {F : Reference b R fixed} {f : P → Region F} {support : Set (Ambient d)}
variable (G : UniformFamilyGuard F f support)

/-- Enlarging a geometric guard and decreasing its positive ceiling keeps
every admission. This combines independently constructed catalog guards. -/
def enlarge (radius ceiling : ℝ) (hRadius : G.radius ≤ radius)
    (hCeiling : ceiling ≤ G.ceiling) (hpos : 0 < ceiling) :
    UniformFamilyGuard F f support where
  radius := radius
  ceiling := ceiling
  radius_pos := G.radius_pos.trans_le hRadius
  ceiling_pos := hpos
  support_subset := G.support_subset.trans (Metric.closedBall_subset_closedBall hRadius)
  scale_bound := hCeiling.trans G.scale_bound
  buffer hr h x := (G.buffer hr (h.trans hCeiling) x).mono
    (Metric.closedBall_subset_closedBall hRadius)

variable {r : ℝ} (hr : 0 < r) (hceiling : r ≤ G.ceiling)
variable {V : Set (Ambient d)} (hguard : Metric.closedBall 0 G.radius ⊆ V)

/-- The entire working completion is admitted in any supplied domain
containing the guard; the domain need not be open. -/
def bufferedFamily : P → BufferedRegion F (8*r) V :=
  fun x => ⟨f x,(G.buffer hr hceiling x).mono hguard⟩

omit [CompactSpace M] [T2Space M] in
theorem continuous_bufferedFamily (hf : Continuous f) :
    Continuous (G.bufferedFamily hr hceiling hguard) := hf.subtype_mk _

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] [TopologicalSpace P] in
@[simp] theorem bufferedFamily_val (x : P) :
    (G.bufferedFamily hr hceiling hguard x).val = f x := rfl

variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable {micro : ℝ} (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))

/-- Every later finite source and admissible pair of microscopic scales
inherits the original physical transport on this fixed geometric family.
The prescribed density is the complete joint spectator/reference state. -/
def finiteFamilyTransport (hf : Continuous f)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    PhysicalQuantumHomotopyTransport A
      (fun x => TameRelativeStateFamily.stateSetWithAncilla F
        (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) (8*r) (by linarith only [hr])
        (MainScales.constants_working_width_lt hr (hceiling.trans G.scale_bound)) hr
        (MainScales.constants_reference_le_data hr (hceiling.trans G.scale_bound))
        (by linarith only [hr]) A τ (f x))
      (fun x => (TameRelativeStateFamily.readout H F (f x)).ancilla A) :=
  (bufferedRelativeTransport F hV σ hr hmicro hsmall
    (hceiling.trans G.scale_bound) hσ A τ).pullback
      (G.bufferedFamily hr hceiling hguard)
      (G.continuous_bufferedFamily hr hceiling hguard hf)

/-- No new physical path representative is chosen after restricting to the
guarded family. This identifies the whole CPTP channel on all operators. -/
theorem finiteFamilyTransport_forward (hf : Continuous f)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {x y : P} (γ : Path x y) :
    ((G.finiteFamilyTransport hr hceiling hguard hV σ hmicro hsmall hσ hf A τ).transport.comparison γ).forward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA}
        (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) F.base fixed hr hmicro hsmall
        (hceiling.trans G.scale_bound) F.fixed_clopen (hσ.ofFiniteState R)).comparison
        ((γ.map (G.continuous_bufferedFamily hr hceiling hguard hf)).map
          (TameRelativePointBridge.bufferedHomeomorph F (8*r) V).continuous)).forward.ancilla A :=
  bufferedRelativeTransport_forward F hV σ hr hmicro hsmall
    (hceiling.trans G.scale_bound) hσ A τ _

include hguard hmicro hsmall hσ in
/-- Physical relative homotopy transport for every finite density supplied
after the guard and scale ceiling were fixed. Empty relative fibers are allowed. -/
theorem hasPhysicalQuantumHomotopyTransport (hf : Continuous f)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun x => TameRelativeStateFamily.stateSetWithAncilla F
        (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) (8*r) (by linarith only [hr])
        (MainScales.constants_working_width_lt hr (hceiling.trans G.scale_bound)) hr
        (MainScales.constants_reference_le_data hr (hceiling.trans G.scale_bound))
        (by linarith only [hr]) A τ (f x))
      (fun x => (TameRelativeStateFamily.readout H F (f x)).ancilla A) :=
  ⟨G.finiteFamilyTransport hr hceiling hguard hV σ hmicro hsmall hσ hf A τ⟩

end UniformFamilyGuard
end ExtendibilityPaper.TameRelativeFiniteSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeFiniteSource.nonempty_uniformFamilyGuard,
      ``ExtendibilityPaper.TameRelativeFiniteSource.uniformFamilyGuard,
      ``ExtendibilityPaper.TameRelativeFiniteSource.exists_common_guard_bounds,
      ``ExtendibilityPaper.TameRelativeFiniteSource.UniformFamilyGuard.enlarge,
      ``ExtendibilityPaper.TameRelativeFiniteSource.UniformFamilyGuard.finiteFamilyTransport,
      ``ExtendibilityPaper.TameRelativeFiniteSource.UniformFamilyGuard.finiteFamilyTransport_forward,
      ``ExtendibilityPaper.TameRelativeFiniteSource.UniformFamilyGuard.hasPhysicalQuantumHomotopyTransport] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
