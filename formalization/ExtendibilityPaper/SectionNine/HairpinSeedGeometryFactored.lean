import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCutFactors
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryProximalPair

/-! The actual unjoined seed with all outside occurrences retained. The
shared and prefix registers are split by physical site labels on the
jointly embedded marked arm cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin FiniteSystem GeometricCircuitRecovery MovingAnnuli
open TameStateFamily TameSelectedQuantumChart TameSelectedTransportReadoutPath TameParameterSpace
open WorkingCollar DoubledReadoutRecovery ImmersedConstraints
universe u
namespace Seed
variable {d m k : ℕ} {W r R ε K a B : ℝ}
variable (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (hW : 0<W) (hK : 1≤K)
variable (F : ChainFinger d R ε hW hK m)
private theorem scalePos {w : ℝ} (h : 0<w) : 0<4*w := by positivity
local notation "hst" => F.pairHost (scalePos hW) K r
variable {ha : 0<a} {hw : 8*a<(4*W)*R} {guard : ∀ t, (F.pairHost (scalePos hW) K r t).HasDataBuffer (closedBall 0 B) (8*a)}
variable (S : UniformReadouts F (scalePos hW) K r ha hw (reflectedSystem H) B guard)
variable (hr : W<r) (hk : k ≤ m)
private theorem readoutPos {v : ℝ} (h : 0<v) : 0≤8*v := by positivity
local notation "src" => workingSource (reflectedSystem H) (hst 1) (8*a) (readoutPos ha) hw
local notation "cut" => retainedCut H hW hK F S k
local notation "orig" => visibleRegion (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (8*a)
local notation "O" => outputSites H W r m k
local notation "L" => prefixSites ∅ (linkSites H W r m) k
local notation "bend" => bendSites H hW hr
local notation "behind" => bendSites_behind (H:=H) hW hr
local notation "ord" => bareCoordinates (H:=H.siteBasis) (bend m) (linkSites H W r m) (linkPrefix_disjoint hW.le bend behind m) k

private theorem bare_sub {I : Type*} [DecidableEq I] (J : Finset I) (blocks : ℕ→Finset I) (k : ℕ) :
    prefixSites ∅ blocks k ⊆ prefixSites J blocks k := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih => exact Finset.union_subset_union ih (Finset.Subset.refl _)

include hW hr in
private theorem disjoint : Disjoint L O :=
  ((physical_prefix_disjoint_host (r:=r) hW.le (passes d W m) (bend m) (behind m) k).mono_right
    (sites_subset _ (place d (centerAt W m k) (elongatedPair d W (remaining W m k) r)))).mono_left (bare_sub _ _ _)

local notation "hi" => ((S.arms.visibleImage_embedded 1).mono (retainedCut_subset H hW hK F S (k:=k)))
local notation "hb" => isBounded_closedBall.subset ((image_mono (retainedCut_subset H hW hK F S (k:=k))).trans (S.arms.visibleImage_enclosed 1))

def factors := CutFactors.factors src hi hb (retainedCut_sites H hW hK F S hk)
  (disjoint H hW hr) ord ((src).regionSites orig)

theorem right_sites : (factors H hW hK F S hr hk).rightSites=(src).regionSites cut :=
  CutFactors.rightSites _ _ _ _ _ _ _

theorem support : (factors H hW hK F S hr hk).support ⊆ (src).regionSites orig :=
  CutFactors.support _ _ _ _ _ _ _ ((src).regionSites_mono ((retainedCut_subset H hW hK F S).trans (S.arms.large_visible 1)))

/-- Every visible occurrence below the geometric cut belongs to the
protected factor, including separate material occurrences over one site. -/
theorem proximal_occurrence {i : (src).Occurrence}
    (hv : i∈(src).regionSites orig) (hp : (-H.position i.val.1) 0≤5*W/4) :
    i∈(factors H hW hK F S hr hk).leftSites := by
  apply CutFactors.leftSites _ _ _ _ _ _ _ hv
  exact fun _ h => hp.not_gt (prefix_is_distal H hW hr hk i.val.1 (bare_sub _ _ _ h))

/-- All labelled spins of the fixed compact proximal model occur in the
protected subsystem of this terminal host, uniformly in the link. -/
theorem fixed_proximal (hbound : ∀ x, ‖(template d).map x‖≤K) (i : (src).Occurrence)
    (hlabel : ∃ y : PairProx d hW hK m,i.val.2=original _ (8*a) (pairProxLabel hW hK y)) :
    i∈(factors H hW hK F S hr hk).leftSites := by
  obtain ⟨y,hy⟩ := hlabel
  apply proximal_occurrence H hW hK F S hr hk
  · exact ((src).mem_regionSites _ _).mpr ⟨_,hy.symm⟩
  have hp := i.property.symm
  change -H.position i.val.1=(hst 1).completedMap (8*a) i.val.2 at hp
  rw [hy,(hst 1).completedMap_original] at hp
  rw [hp]
  have he : pairProxLabel hW hK y∈range (pairProxLabel (d:=d) (m:=m) hW hK) := mem_range_self y
  rw [range_pairProxLabel hW hK F r] at he
  rcases he with ⟨x,e⟩|⟨x,hx,e⟩
  · rw [←e,F.pair_ring_occurrence]
    linarith [F.ring_behind (scalePos hW) K r hbound x]
  · rw [←e,F.pair_arm_occurrence]
    change _≤W at hx
    linarith

private theorem compose_reindex {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] (e : X ≃ Y) (f : Y ≃ Z) (τ : QState X) :
    (QChannel.reindex (e.trans f)).mapState τ=(QChannel.reindex f).mapState ((QChannel.reindex e).mapState τ) := by
  apply QState.ext
  ext i j
  change (QChannel.reindex (e.trans f)).toLinearMap τ.val i j =
    (QChannel.reindex f).toLinearMap ((QChannel.reindex e).toLinearMap τ.val) i j
  simp [QChannel.reindex,Matrix.equivReindexMap,Matrix.coe_reindexLinearEquiv]

private theorem cast_restrict {I : Type*} [DecidableEq I] {D : I→Type*}
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] {V A B : Finset I} (e : A=B)
    (hA : A⊆V) (hB : B⊆V) (τ : QState (Basis D V)) :
    (QChannel.reindex (DoubledReadoutRecovery.basisCast (H:=D) e)).mapState ((restriction hA).mapState τ)=restrictState hB τ := by
  subst B; rfl

/-- The outside spectator can therefore be kept throughout. Removing just
that spectator gives the physical endpoint and earlier links, in order. -/
theorem tube (τ : (src).RegionState orig) :
    (removeOutside _ _ _).mapState (TransportedSeed.truncate (factors H hW hK F S hr hk)
      (support H hW hK F S hr hk) τ)=
      (cutToChain H hW hK F S hk bend behind).mapState (((src).restriction (S.arms.large_visible 1)).mapState τ) := by
  rw [TransportedSeed.truncate_tube,Factors.rightReadout,QChannel.mapState_comp]
  rw [show (factors H hW hK F S hr hk).rightCoordinates'=_ from CutFactors.rightCoordinates _ _ _ _ _ _ _]
  rw [compose_reindex]
  let sub := retainedCut_subset H hW hK F S (k:=k)
  let hT := (src).regionSites_mono (sub.trans (S.arms.large_visible 1))
  rw [cast_restrict (D:=(src).localBasis) (right_sites H hW hK F S hr hk) _ hT τ]
  simp only [cutToChain,QChannel.mapState_comp,FiniteEmbeddedWitness.toPhysical,compose_reindex]
  have eq := restrictState_trans (H:=(src).localBasis) ((src).regionSites_mono (S.arms.large_visible 1)) ((src).regionSites_mono sub) τ
  rw [show ((src).restriction sub).mapState (((src).restriction (S.arms.large_visible 1)).mapState τ)=
    restrictState (H:=(src).localBasis) hT τ from eq]
  rfl

end Seed
end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.Seed.fixed_proximal,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.Seed.tube] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
