import ExtendibilityPaper.MainRelativeTransportGlobal

/-! Relative transport for raw jointly smooth tame immersion families.
Boundary position stationarity is the only stationarity hypothesis. The
relative lift, its outward normals, and its full closed-radius collars are
derived from the geometry before any quantum data or spectator is chosen. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativeTransport
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe Transport

universe u v w uA uX uE uH
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {X : Type uX} [TopologicalSpace X] [PreconnectedSpace X]
variable {EP : Type uE} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type uH} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable [ChartedSpace HP X] [IsManifold IP ∞ X]

section Family
variable (F : Reference b R fixed) (f : X → ImmersedRegion d M N)
variable (hb : ∀ x, (f x).boundary = b) (ht : ∀ x, (f x).IsTame R)
variable (hf : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
  (fun z : X × M => (f z.1).map z.2))
variable (x₀ : X) (hbase : f x₀ = F.base.f)
variable (hfixed : ∀ x n, n ∈ fixed →
  (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n))

/-- A named relative lift of the raw family, constructed before any state
or channel. Neither stationary normals nor a smooth collar family is assumed. -/
def smoothFamily : X → Region F :=
  Classical.choose (F.covers_jointly_smooth_fixed_boundary_family f hb ht hf x₀ hbase hfixed)

theorem continuous_smoothFamily : Continuous (smoothFamily F f hb ht hf x₀ hbase hfixed) :=
  (Classical.choose_spec
    (F.covers_jointly_smooth_fixed_boundary_family f hb ht hf x₀ hbase hfixed)).1

/-- The constructed parameter represents exactly the supplied immersion. -/
@[simp] theorem smoothFamily_immersion (x : X) :
    (smoothFamily F f hb ht hf x₀ hbase hfixed x).val.f = f x :=
  (Classical.choose_spec
    (F.covers_jointly_smooth_fixed_boundary_family f hb ht hf x₀ hbase hfixed)).2 x

/-- The raw starting immersion identifies the actual reference parameter. -/
@[simp] theorem smoothFamily_base :
    smoothFamily F f hb ht hf x₀ hbase hfixed x₀ = Region.basePoint F := by
  apply Subtype.ext
  apply Point.eq_of_immersion_eq
  exact (smoothFamily_immersion F f hb ht hf x₀ hbase hfixed x₀).trans hbase

end Family

variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {r micro : ℝ}
variable (F : Reference b R fixed) (data : BallData H R)
variable (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable (f : X → ImmersedRegion d M N)
variable (hb : ∀ x, (f x).boundary = b) (ht : ∀ x, (f x).IsTame R)
variable (hf : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
  (fun z : X × M => (f z.1).map z.2))
variable (x₀ : X) (hbase : f x₀ = F.base.f)
variable (hfixed : ∀ x n, n ∈ fixed →
  (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n))
variable (A : Type uA) [Fintype A] [DecidableEq A]
variable (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))

/-- The raw jointly smooth family inherits the retained physical relative
transport on its image paths, for every joint spectator/collar density. -/
def smoothFamilyTransport : PhysicalQuantumHomotopyTransport A
    (fun x : X => TameRelativeStateFamily.stateSetWithAncilla F data (8*r)
      (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
      (smoothFamily F f hb ht hf x₀ hbase hfixed x))
    (fun x => (TameRelativeStateFamily.readout H F
      (smoothFamily F f hb ht hf x₀ hbase hfixed x)).ancilla A) :=
  (relativeTransport F data hr hmicro hsmall hscale hdata A τ).pullback
    (smoothFamily F f hb ht hf x₀ hbase hfixed)
    (continuous_smoothFamily F f hb ht hf x₀ hbase hfixed)

/-- Pullback retains the complete existing physical comparison. -/
@[simp] theorem smoothFamilyTransport_comparison {x y : X} (γ : Path x y) :
    (smoothFamilyTransport F data hr hmicro hsmall hscale hdata
      f hb ht hf x₀ hbase hfixed A τ).transport.comparison γ =
    (relativeTransport F data hr hmicro hsmall hscale hdata A τ).transport.comparison
      (γ.map (continuous_smoothFamily F f hb ht hf x₀ hbase hfixed)) := rfl

/-- The untensored forward representative was selected before both A and τ.
This equality holds as complete channels, on every input operator. -/
theorem smoothFamilyTransport_forward {x y : X} (γ : Path x y) :
    ((smoothFamilyTransport F data hr hmicro hsmall hscale hdata
      f hb ht hf x₀ hbase hfixed A τ).transport.comparison γ).forward =
    ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
      ((γ.map (continuous_smoothFamily F f hb ht hf x₀ hbase hfixed)).map
        (TameRelativePointBridge.continuous_global F (8*r)))).forward.ancilla A :=
  relativeTransport_forward F data hr hmicro hsmall hscale hdata A τ
    (γ.map (continuous_smoothFamily F f hb ht hf x₀ hbase hfixed))

/-- The inverse retains the same physical representative and is uniform in
the spectator and prescribed joint collar density. -/
theorem smoothFamilyTransport_backward {x y : X} (γ : Path x y) :
    ((smoothFamilyTransport F data hr hmicro hsmall hscale hdata
      f hb ht hf x₀ hbase hfixed A τ).transport.comparison γ).backward =
    ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
      ((γ.map (continuous_smoothFamily F f hb ht hf x₀ hbase hfixed)).map
        (TameRelativePointBridge.continuous_global F (8*r)))).backward.ancilla A :=
  relativeTransport_backward F data hr hmicro hsmall hscale hdata A τ
    (γ.map (continuous_smoothFamily F f hb ht hf x₀ hbase hfixed))

include hmicro hsmall hdata in
/-- Fixed-boundary homotopy transport for raw jointly smooth tame families.
Only boundary positions are held fixed, and an incompatible τ may give an
empty relative fiber. All continuity and source-collar data are derived. -/
theorem hasPhysicalQuantumHomotopyTransport_smoothFamily :
    HasPhysicalQuantumHomotopyTransport A
      (fun x : X => TameRelativeStateFamily.stateSetWithAncilla F data (8*r)
        (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) hr
        (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
        (smoothFamily F f hb ht hf x₀ hbase hfixed x))
      (fun x => (TameRelativeStateFamily.readout H F
        (smoothFamily F f hb ht hf x₀ hbase hfixed x)).ancilla A) :=
  ⟨smoothFamilyTransport F data hr hmicro hsmall hscale hdata
    f hb ht hf x₀ hbase hfixed A τ⟩

end ExtendibilityPaper.TameRelativeTransport

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamily,
      ``ExtendibilityPaper.TameRelativeTransport.continuous_smoothFamily,
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamily_immersion,
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamily_base,
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamilyTransport,
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamilyTransport_comparison,
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamilyTransport_forward,
      ``ExtendibilityPaper.TameRelativeTransport.smoothFamilyTransport_backward,
      ``ExtendibilityPaper.TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_smoothFamily] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
