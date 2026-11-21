import ExtendibilityPaper.MainTransport
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift

/-!
# Physical transport for continuous and jointly smooth tame families

The continuous-family specialization is the literal pullback of the main tame
transport. For a raw jointly smooth family, continuity in the tame parameter
space is proved from the actual immersion derivatives and the derived normal
family; it is not an additional assumption.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameTransport
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional Transport

universe u v w uA uP uE uH
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hscale : r≤(MainScales.constants d).macroscopic*R)
variable (D : BallData H R)
variable (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
variable {P : Type uP} [TopologicalSpace P]

/-- Every continuous family inherits exactly the existing physical comparison
channels on its image paths. -/
def familyTransport (F : P → Point b R) (hF : Continuous F) :
    QuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F q)) :=
  (transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).pullback F hF

@[simp] theorem familyTransport_comparison (F : P → Point b R) (hF : Continuous F)
    {x y : P} (γ : Path x y) :
    (familyTransport.{u,v,w,uA} hr hmicro hsmall hscale D hD F hF).comparison γ =
      (transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison (γ.map hF) := rfl

/-- There is no re-selection of the physical forward channel. -/
@[simp] theorem familyTransport_forward (F : P → Point b R) (hF : Continuous F)
    {x y : P} (γ : Path x y) :
    ((familyTransport.{u,v,w,uA} hr hmicro hsmall hscale D hD F hF).comparison γ).forward =
      ((transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison (γ.map hF)).forward := rfl

@[simp] theorem familyTransport_backward (F : P → Point b R) (hF : Continuous F)
    {x y : P} (γ : Path x y) :
    ((familyTransport.{u,v,w,uA} hr hmicro hsmall hscale D hD F hF).comparison γ).backward =
      ((transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison (γ.map hF)).backward := rfl

include hmicro hsmall hD in
theorem hasQuantumHomotopyTransport_family (F : P → Point b R) (hF : Continuous F) :
    HasQuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F q)) :=
  (hasQuantumHomotopyTransport hr hmicro hsmall hscale D hD).pullback F hF

variable {EP : Type uE} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type uH} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- A raw jointly smooth tame immersion family inherits physical transport.
Normal continuity and normal-derivative continuity follow from genuine tame
geometry and joint smoothness, through `continuous_ofTame_family`. -/
def smoothFamilyTransport (f : P → ImmersedRegion d M N)
    (hb : ∀ q, (f q).boundary = b) (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (f q.1).map q.2)) :
    QuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale)
        (Point.ofTame (f q) (hb q) (ht q))) :=
  familyTransport.{u,v,w,uA} hr hmicro hsmall hscale D hD
    (fun q => Point.ofTame (f q) (hb q) (ht q))
    (Point.continuous_ofTame_family f hb ht hF)

@[simp] theorem smoothFamilyTransport_comparison (f : P → ImmersedRegion d M N)
    (hb : ∀ q, (f q).boundary = b) (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (f q.1).map q.2)) {x y : P} (γ : Path x y) :
    (smoothFamilyTransport.{u,v,w,uA} hr hmicro hsmall hscale D hD f hb ht hF).comparison γ =
      (transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison
        (γ.map (Point.continuous_ofTame_family f hb ht hF)) := rfl

include hmicro hsmall hD in
/-- The jointly smooth specialization of the main homotopy-isomorphism theorem. -/
theorem hasQuantumHomotopyTransport_smoothFamily (f : P → ImmersedRegion d M N)
    (hb : ∀ q, (f q).boundary = b) (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (f q.1).map q.2)) :
    HasQuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale)
        (Point.ofTame (f q) (hb q) (ht q))) :=
  hasQuantumHomotopyTransport_family hr hmicro hsmall hscale D hD
    (fun q => Point.ofTame (f q) (hb q) (ht q))
    (Point.continuous_ofTame_family f hb ht hF)

end ExtendibilityPaper.TameTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameTransport.familyTransport,
      ``ExtendibilityPaper.TameTransport.familyTransport_comparison,
      ``ExtendibilityPaper.TameTransport.familyTransport_forward,
      ``ExtendibilityPaper.TameTransport.familyTransport_backward,
      ``ExtendibilityPaper.TameTransport.hasQuantumHomotopyTransport_family,
      ``ExtendibilityPaper.TameTransport.smoothFamilyTransport,
      ``ExtendibilityPaper.TameTransport.smoothFamilyTransport_comparison,
      ``ExtendibilityPaper.TameTransport.hasQuantumHomotopyTransport_smoothFamily] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
