import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCut

/-! Both the transported annular reference and the weak-link marginal of the same finite-length seed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Geometry.MicroRecipe WorkingCollar Hairpin FiniteSystem GeometricCircuitRecovery MovingAnnuli
open TameStateFamily TameSelectedQuantumChart TameSelectedTransportReadoutPath TameParameterSpace
universe u
variable {d m k : ℕ} {W r R a B : ℝ}
variable (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (hW : 0<W)
variable (F : Tracks d r hW (show 0≤((m:ℝ)+2)*W by positivity) R)
variable {ha : 0<a} {hw : 8*a<R} {guard : ∀ t, (F.jointHost t).HasDataBuffer (closedBall 0 B) (8*a)}
variable (S : Readouts F ha hw (reflectedSystem H) B guard)

variable (hsep : 9*W<r) (hk : k≤m)
variable (obs : ℕ → Finset H.Site)
variable (behind : ∀ j x,x∈obs j → H.position x 0 ≤ firstCenter W j-W/2)
local notation "src" => workingSource (reflectedSystem H) (F.jointHost 1) (8*a) (by positivity) hw
local notation "cut" => retainedCut H hW F S k

private theorem cast_global {Ω : Type*} [DecidableEq Ω] {D : Ω → Type*}
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] (g : GlobalState D) {U V : Finset Ω} (e : U=V) :
    (QChannel.reindex (DoubledReadoutRecovery.basisCast e)).mapState (g.state U)=g.state V := by
  subst V; rfl

/-- In the constructed endpoint coordinates, cutting the terminal joint arm
reference produces precisely the marginal of the independently constructed
elongated weak-link chain. -/
theorem cutToChain_reference (g : GlobalState H.siteBasis) :
    (cutToChain H hW F S hsep hk obs behind).mapState
      ((FiniteEmbeddedWitness.toSource src (S.arms.visibleImage_embedded 1) isBounded_closedBall
        (S.arms.visibleImage_enclosed 1)).mapState
        (g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall))) =
      MarkovTensor.marginalAB (physicalElongated (H:=H) (W:=W) (r:=r) g hW.le obs behind m k) := by
  let sub := retainedCut_subset H hW F S (k:=k)
  let inside := (image_mono sub).trans (S.arms.visibleImage_enclosed 1)
  let σ : (reflectedSystem H).RegionState (closedBall 0 B) isBounded_closedBall := g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall)
  let e := DoubledReadoutRecovery.basisCast (H:=H.siteBasis) (retainedCut_sites H hW F S hsep hk)
  let c := retainedArmCoordinates (S:=H) (W:=W) (r:=r) hW.le obs behind m k
  let emb := S.arms.visibleImage_embedded 1
  let enclosed := S.arms.visibleImage_enclosed 1
  let phys := FiniteEmbeddedWitness.toPhysical src (emb.mono sub) (isBounded_closedBall.subset inside)
  have h₁ := FiniteEmbeddedWitness.restriction_toSource src emb isBounded_closedBall enclosed sub σ
  have h₂ := FiniteEmbeddedWitness.toPhysical_toSource src (emb.mono sub) isBounded_closedBall inside σ
  have h₃ := g.consistent ((reflectedSystem H).regionSites_mono
    (isBounded_closedBall.subset inside) isBounded_closedBall inside)
  have h₄ := (congrArg phys.mapState h₁).trans (h₂.trans h₃)
  have h₅ := (congrArg (QChannel.reindex e).mapState h₄).trans
    (cast_global g (retainedCut_sites H hW F S hsep hk))
  exact (congrArg (QChannel.reindex c).mapState h₅).trans
    (physicalElongated_marginal (S:=H) (r:=r) hW.le obs behind g m k).symm

/-- A single admissible state on the actual terminal immersed annuli has
the stationary joint annulus marginal and, after cap truncation, precisely
the required endpoint and preceding-link marginal. -/
theorem exists_terminal_chain_readout (g : GlobalState H.siteBasis) {micro : ℝ}
    (hmicro : 0<micro) (hsmall : micro≤(MainScales.constants (d+2)).microscopic*a)
    (hscale : a≤(MainScales.constants (d+2)).macroscopic*R)
    (hg : MicroExtendible H g micro a) :
    let σ : (reflectedSystem H).RegionState (closedBall 0 B) isBounded_closedBall := g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall)
    ∃ ρ : QState (OriginalBasis (H:=reflectedSystem H) (F.jointHost 1)),
      ρ∈TameSelectedNearbyChannel.states (BallDataOn.ofFiniteState (H:=reflectedSystem H) (V:=closedBall 0 B) (R:=R) isBounded_closedBall σ)
        ∅ ha hw (MainScales.constants_reference_le_data ha hscale)
        ((materialHost F.jointHost 0 guard) 1).val ∧
      let τ := (fromOriginal (H:=reflectedSystem H) (8*a) (by positivity) hw (F.jointHost 1)).mapState ρ
      ((src).restriction (S.rings.large_visible 1)).mapState τ =
        (FiniteEmbeddedWitness.toSource src (S.rings.visibleImage_embedded 1) isBounded_closedBall
          (S.rings.visibleImage_enclosed 1)).mapState σ ∧
      (cutToChain H hW F S hsep hk obs behind).mapState (((src).restriction (S.arms.large_visible 1)).mapState τ) =
        MarkovTensor.marginalAB (physicalElongated (H:=H) (W:=W) (r:=r) g hW.le obs behind m k) := by
  dsimp only
  have href : MicroExtendible (reflectedSystem H) g micro a := microExtendible_reframe H _ g hg
  have hdata := (href.finiteSource (isBounded_closedBall (x:=(0:Hairpin.Ambient d)) (r:= B))).ofFiniteState (R:=R)
  obtain ⟨ρ,hρ,hr,ha'⟩ := Readouts.terminal_joint_references F ha (reflectedSystem H) B guard hscale S
    (g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall)) hmicro hsmall hdata
  refine ⟨ρ,hρ,hr,?_⟩
  exact (congrArg (cutToChain H hW F S hsep hk obs behind).mapState ha').trans
    (cutToChain_reference H hW F S hsep hk obs behind g)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.retainedCut_sites,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.cutToChain_reference,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_terminal_chain_readout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
