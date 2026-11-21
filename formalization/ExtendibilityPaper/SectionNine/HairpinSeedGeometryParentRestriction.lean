import ExtendibilityPaper.SectionNine.HairpinJoinedConsistency

/-! A single protected parent admits the consistent marginal from every
long terminal state. The identification uses the actual spin occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder
open Set Topology MovingAnnuli ImmersedConstraints WorkingCollar TameStateFamily
section
open FiniteSystem
variable {E : Type*} [MetricSpace E] {A : AmbientSpinSystem E}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

private theorem source_through (s : Source A P) {V W : Set P} (h : V⊆W) {J : Finset s.Occurrence}
    (hj : J⊆s.regionSites W) (hy : s.regionSites V⊆J) (ρ : s.RegionState W) :
    restrictState (H:=s.localBasis) hy (restrictState (H:=s.localBasis) hj ρ)=(s.restriction h).mapState ρ := by
  change restrictState (H:=s.localBasis) hy (restrictState (H:=s.localBasis) hj ρ)=restrictState (H:=s.localBasis) (s.regionSites_mono h) ρ
  exact @restrictState_trans s.Occurrence s.occurrenceDecidableEq s.localBasis (fun _ => inferInstance) (fun _ => inferInstance) (s.regionSites W) J (s.regionSites V) hj hy ρ

end
variable {d m n : ℕ} {R ε W K : ℝ} (hW : 0<W) (hK : 1≤K)
variable (F : ChainFinger d R ε hW hK m) (G : ChainFinger d R ε hW hK n) (r : ℝ)
variable (H : AmbientSpinSystem (Hairpin.Ambient d)) (c : ℝ)
local notation "hs" => (by all_goals positivity : 0<4*W)
local notation "hl" => (by all_goals positivity : 0≤((m:ℝ)+2)*W)
local notation "S" => retainedSource hs hK hl F (r:=r) H
local notation "Q" => retainedArms hs hK hl F (r:=r)
local notation "T" => Retraction.finalTube d r (4*W/4) c
local notation "b" => (3*(4*W)/16)
variable {a : ℝ} (ha : 0≤a) (hR : a<4*W*R)
local notation "incl" => leftToLong hW hK F G r H c ha hR
local notation "dest" => workingSource H (G.pairHost hs K r 1) a ha hR
local notation "vis" => visibleRegion (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) a
local notation "parent" => proximalSource S Q T b

variable [hc : Fact (0≤c)]
local instance parentThroughCompact : CompactSpace (proximal S Q T b) := compact_left hW hK F r H c hc.out
local notation "inVis" => leftToLong_visible hW hK F G r H c ha hR

theorem protectedState_through {J : Finset (dest).Occurrence} (V : Set (proximal S Q T b))
    (hj : J⊆(dest).regionSites vis) (hy : (dest).regionSites ((incl).map '' V)⊆J)
    (τ : (dest).RegionState vis) :
    ((incl).fromTarget V).mapState (FiniteSystem.restrictState (H:=(dest).localBasis) hy
      (FiniteSystem.restrictState (H:=(dest).localBasis) hj τ))=
      protectedState hW hK F G r H c ha hR V τ := by
  exact congrArg ((incl).fromTarget V).mapState (source_through dest (inVis V) hj hy τ)

end ExtendibilityPaper.SectionNine.HairpinJoin
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinJoin.protectedState_through do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
