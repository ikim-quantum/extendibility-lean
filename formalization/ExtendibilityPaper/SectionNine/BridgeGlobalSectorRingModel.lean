import ExtendibilityPaper.SectionNine.BridgeGlobalSectorRingPlacement

/-! The model seed from the concrete fixed bridge. One shape and one buffer
width are fixed first. At every sufficiently large scale, every arm length
and every spin system, a smooth bridge related to the window of the shape
by a `WindowPlacement` has a state in its global joint sector. The only
quantum input is `PhysicalModel.joined_vacuum`. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin HairpinJoin SectionEight MovingAnnuli
open TameParameterSpace WorkingCollar ImmersedConstraints GeometricCollar GlobalSeed
universe u v w
variable {d n : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n) {S : BridgeShape d}
variable {X : Type v} {N : Type w} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
  [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X]
  {b : SmoothBoundary (d+2) X N} {R : ℝ} {p : Point b R} {a : ℝ} {ends : Bool → Set N}

/-- The seed for a bridge placed on the window of the fixed shape, for a
given realization of the material in `fixedSource F`. -/
theorem PhysicalModel.window_joint_seed {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    (B : FixedRealization (H:=H) F S) {η : ℝ} (hη : 0<η)
    (hbuf : ∀ m∈S.window, ∃ σ : C(closedBall (S.shapeMap m) η,S.Material),
      (∀ y, S.shapeMap (σ y)=y.val) ∧ σ ⟨S.shapeMap m,mem_closedBall_self hη.le⟩=m)
    (scale : 2*1≤(4*M.W)*η) (P : WindowPlacement S p a (4*M.W) ends)
    (ha : 0≤a) (haR : a<R) (hrR : 1≤R) :
    GlobalJointSectorNonempty (H:=reflectedSystem H) g p ha haR one_pos hrR ends := by
  obtain ⟨place⟩ := window_seedGeometry B hη hbuf scale P
  exact M.global_joint_seed H g F hg hμ hseed hstep D dim place ha haR hrR

/-- **Model seed on the fixed standard bridge.** The shape is chosen before
the scale. For every lower bound on the width there is one physical model
of that shape such that every bridge placed on the window, for every spin
system and global state satisfying the microscopic hypothesis, has a state
in its global joint sector in the reflected system. The arm length of the
joined source is internal; the shortest chain of the model is used. -/
theorem exists_fixed_bridge_model_seed (d : ℕ) :
    ∃ S : BridgeShape d, ∀ Wmin : ℝ, ∃ M : PhysicalModel.{u} d, Wmin≤M.W ∧ M.K=S.K ∧ M.rad=(4*M.W)*S.q ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis) {micro : ℝ},
        MicroExtendible H g micro 1 → 0 < micro → micro≤(MainScales.constants (d+2)).microscopic →
        micro≤1/(294912*((2*depth d : ℕ):ℝ)^2) →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ {X : Type v} {N : Type w} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
          [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
          [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X]
          {b : SmoothBoundary (d+2) X N} {R : ℝ} (p : Point b R) {a : ℝ} (ends : Bool → Set N),
          WindowPlacement S p a (4*M.W) ends → ∀ (ha : 0≤a) (haR : a<R) (hrR : 1≤R),
            GlobalJointSectorNonempty (H:=reflectedSystem H) g p ha haR one_pos hrR ends := by
  obtain ⟨S,η,hη,hbuf,physical⟩ := exists_fixed_buffered_bridge_material.{u} d
  refine ⟨S,fun Wmin => ?_⟩
  obtain ⟨M,hW,hρ,hK,hq,real⟩ := physical 2 Wmin
  refine ⟨M,hW,hK,hq,?_⟩
  intro H g micro hg hμ hseed hstep D dim X N _ _ _ _ _ _ _ _ b R p a ends P ha haR hrR
  obtain ⟨F,-⟩ := M.paths 0
  obtain ⟨B⟩ := real (len:=(((0:ℕ):ℝ)+2)*M.W) (by have := M.positive; positivity) F (reflectedSystem H)
  exact M.window_joint_seed H g F hg hμ hseed hstep D dim B hη hbuf (by linarith) P ha haR hrR

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for decl in #[`ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.window_joint_seed,
      `ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_fixed_bridge_model_seed] do
    unless env.contains decl do throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
