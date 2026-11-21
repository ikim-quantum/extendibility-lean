import ExtendibilityPaper.SectionNine.HairpinRawMaterialPlacement
import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationGlue

/-! # The unrounded capped body and its material realization

Every point outside the two open holes belongs to one of the three
compact charts. The entire attaching rim lies inside the union of the
two cap neighborhoods. Those facts allow a rounding to use the local
cap charts while keeping the unrounded placement everywhere else. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
open BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)
variable (A : StandardAttachment S.outerDisk S.holeDisk S.collarGerm)

theorem narrow_ring_range (i : Bool) {w : V}
    (hw : w∈(S.outerDisk i).image \ interior (S.holeDisk i).image) :
    ∃ r : NarrowRingPoints d, r.val.1=i ∧ S.ringMap r.val=w := by
  rw [S.shell_eq] at hw
  obtain ⟨_,⟨z,rfl⟩,rfl⟩ := hw
  obtain ⟨η,pos,inc⟩ := innerRing_buffer d
  obtain ⟨v,hv⟩ := inc z (mem_closedBall_self pos.le)
  exact ⟨⟨(i,v),z,hv.symm⟩,rfl,congrArg (placedMap d 1 S.K S.q i) hv⟩

theorem raw_contains_punctured_body (round : A.Round) :
    handleBody (d+1) \ (interior (A.hole false) ∪ interior (A.hole true)) ⊆ range (S.rawCoord A) := by
  rintro x ⟨raw,outside⟩
  have cap (i) (hx : x∈capBall d i) (miss : x∉interior (A.hole i)) : x∈range (S.rawCoord A) := by
    have h : x∈A.annulus i '' ((S.outerDisk i).image \ interior (S.holeDisk i).image) := by
      rw [A.shell_image]
      exact ⟨⟨(A.placement i).symm x,(round.round_cap i _).mp (by rwa [(A.placement i).apply_symm_apply]),(A.placement i).apply_symm_apply _⟩,miss⟩
    obtain ⟨w,hw,eq⟩ := h
    obtain ⟨r,label,phy⟩ := S.narrow_ring_range i hw
    refine ⟨Sum.inr r,?_⟩
    change A.annulus r.val.1 (S.ringMap r.val)=x
    rwa [label,phy]
  rcases handleBody_subset raw with (⟨q,hq,eq⟩|left)|right
  · exact ⟨Sum.inl ⟨q,hq⟩,eq⟩
  · exact cap false left (fun h => outside (Or.inl h))
  · exact cap true right (fun h => outside (Or.inr h))

theorem rim_in_cap_neighborhoods {Nb : Bool → Set P}
    (capN : ∀ i, ∀ y∈capBall d i, y∉interior (A.placement i '' closedBall 0 (1/2)) → y∈Nb i) :
    attachingRims (d+1)⊆Nb false ∪ Nb true := by
  intro z hz
  obtain ⟨i,eq,hn,ball⟩ := rim_eq_handle hz
  have miss : z∉interior (A.placement i '' closedBall 0 (1/2)) := by
    intro h
    have far := (A.holes_away i (interior_subset h)).1
    rw [eq,physicalHandle_fst] at far
    change 3+1/4 < abs (portSign i*(4-2/(1+‖z.2‖^2))) at far
    rw [hn] at far
    cases i <;> norm_num [portSign] at far
  have h := capN i z ball miss
  cases i <;> first | exact Or.inl h | exact Or.inr h

theorem raw_position {Φ : P → V}
    (ring : ∀ i, ∀ w∈(S.outerDisk i).image \ interior (S.holeDisk i).image, Φ (A.annulus i w)=w)
    (handle : ∀ p∈handleCylinder (d+1), Φ (physicalHandle p)=S.tubeMap p)
    (z : NarrowPieces d) : Φ (S.rawCoord A z)=S.shapeMap (S.rawLift z) := by
  cases z with
  | inl q => exact handle q.val q.property
  | inr r => exact ring _ _ (S.narrow_ring_on_shell r)

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.raw_contains_punctured_body
