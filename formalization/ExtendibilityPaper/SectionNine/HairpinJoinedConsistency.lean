import ExtendibilityPaper.SectionNine.HairpinJoinedComparison
import ExtendibilityPaper.Quantum.ImmersedSourceConsistency

/-! A single protected parent admits the consistent marginal from every
long terminal state. The identification uses the actual spin occurrences. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder
open Set Topology MovingAnnuli ImmersedConstraints WorkingCollar TameStateFamily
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

theorem leftToLong_embedding : IsEmbedding (incl).map := by
  let : CompactSpace (retained hs hK hl F r) := isCompact_iff_compactSpace.mp (retained_compact hs hK hl F)
  exact (original_isClosedEmbedding _ _).isEmbedding.comp
    (((continuous_longOccurrence (n:=n) hW hK F r).isClosedEmbedding (longOccurrence_injective (n:=n) hW hK F r)).isEmbedding.comp IsEmbedding.subtypeVal)

theorem leftToLong_visible (V : Set (proximal S Q T b)) : (incl).map '' V ⊆ vis := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨longOccurrence (n:=n) hW hK F r x.val,rfl⟩

theorem compact_left (hc : 0≤c) : CompactSpace (proximal S Q T b) := by
  let : CompactSpace (retained hs hK hl F r) := isCompact_iff_compactSpace.mp (retained_compact hs hK hl F)
  exact isCompact_iff_compactSpace.mp (proximal_compact S Q T (retainedArms_closed hs hK hl F) (finalTube_compact _ _ _ hc).isClosed)

variable [hc : Fact (0≤c)]
local instance : CompactSpace (proximal S Q T b) := compact_left hW hK F r H c hc.out
local notation "inVis" => leftToLong_visible hW hK F G r H c ha hR

def protectedState (V : Set (proximal S Q T b)) (τ : (dest).RegionState vis) : (parent).RegionState V :=
  ((incl).fromTarget V).mapState (((dest).restriction (inVis V)).mapState τ)

theorem protectedState_consistent {U : Set (Hairpin.Ambient d)} {D ρ : ℝ} (data : BallDataOn H U D)
    (hρ : ρ≤D) (V : Set (proximal S Q T b)) (τ : (dest).RegionState vis)
    (hτ : IsConsistentOn dest data vis ρ hρ τ) :
    IsConsistentOn parent data V ρ hρ (protectedState hW hK F G r H c ha hR V τ) := by
  exact ((incl).isConsistentOn_fromTarget_iff (leftToLong_embedding hW hK F G r H c ha hR) data V hρ _).mp
    (hτ.restrict dest data (inVis V))

end ExtendibilityPaper.SectionNine.HairpinJoin
