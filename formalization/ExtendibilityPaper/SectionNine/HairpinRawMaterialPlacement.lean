import ExtendibilityPaper.SectionNine.HairpinRawMaterialCharts

/-! # Embedding the whole unrounded bridge in the fixed hairpin material

The cap and handle charts give an honest embedding of their union in the
material window. Its physical readout is the cap-and-handle immersion.
All points of a given ring, including its outer sphere, have the original
ring label. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
open BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)
variable (A : StandardAttachment S.outerDisk S.holeDisk S.collarGerm)

abbrev NarrowPieces (d : ℕ) := NarrowHandlePoints d ⊕ NarrowRingPoints d

def rawCoord : NarrowPieces d → P :=
  Sum.elim (fun q => physicalHandle q.val) (fun r => A.annulus r.val.1 (S.ringMap r.val))

def rawLift : NarrowPieces d → S.Material :=
  Sum.elim S.tubeLift (fun r => S.ringPoint r.val)

theorem rawLift_window (z : NarrowPieces d) : S.rawLift z∈S.window := by
  cases z with
  | inl q => exact S.tubeLift_window q
  | inr r => exact Or.inr ⟨r.val,r.property,rfl⟩

theorem continuous_rawLift : Continuous S.rawLift :=
  S.continuous_tubeLift.sumElim (S.continuous_ringPoint.comp continuous_subtype_val)

theorem continuous_rawCoord : Continuous (S.rawCoord A) := by
  apply Continuous.sumElim (smooth_physicalHandle.continuous.comp continuous_subtype_val)
  apply continuous_iff_continuousAt.mpr
  intro r
  have side : Continuous (fun q : NarrowRingPoints d => q.val.1) := continuous_fst.comp continuous_subtype_val
  have near : ∀ᶠ q in 𝓝 r, q.val.1=r.val.1 :=
    side.continuousAt.eventually ((isOpen_discrete ({r.val.1} : Set Bool)).mem_nhds rfl)
  have phy := (S.continuous_ringMap.comp continuous_subtype_val).continuousAt (x:=r)
  have localChart : ContinuousAt (fun q : NarrowRingPoints d => A.annulus r.val.1 (S.ringMap q.val)) r :=
    ContinuousAt.comp (g:=(A.annulus r.val.1 : V → P)) (f:=fun q : NarrowRingPoints d => S.ringMap q.val)
      ((A.annulus r.val.1).continuousAt (A.shell_source _ (S.narrow_ring_on_shell r))) phy
  apply localChart.congr_of_eventuallyEq
  filter_upwards [near] with q h using congrArg (fun i => A.annulus i (S.ringMap q.val)) h

theorem raw_chart_fibers (round : A.Round) (x y : NarrowPieces d) :
    S.rawLift x=S.rawLift y ↔ S.rawCoord A x=S.rawCoord A y := by
  obtain ⟨_,Φ,_,_,_,_,_,ring,handle,_⟩ := S.exists_physical_immersion A round
  cases x with
  | inl q =>
    cases y with
    | inl v =>
      constructor
      · intro h
        have eq := congrArg S.shapeMap h
        have same := S.tubeMap_injOn q.property v.property eq
        exact congrArg physicalHandle same
      · intro h
        exact congrArg S.tubeLift (Subtype.ext (physicalHandle_injective q.property v.property h))
    | inr r => exact S.narrow_attachment_iff A round q r
  | inr r =>
    cases y with
    | inl q => exact eq_comm.trans ((S.narrow_attachment_iff A round q r).trans eq_comm)
    | inr v =>
      constructor
      · intro h
        have eq := S.ringMap_injective (congrArg S.shapeMap h)
        exact congrArg (S.rawCoord A ∘ Sum.inr) (Subtype.ext eq)
      · intro h
        have eq := congrArg Φ h
        change Φ (A.annulus r.val.1 (S.ringMap r.val))=Φ (A.annulus v.val.1 (S.ringMap v.val)) at eq
        rw [(ring _ _ (S.narrow_ring_on_shell r)).2,(ring _ _ (S.narrow_ring_on_shell v)).2] at eq
        exact congrArg S.ringPoint (S.ringMap_injective eq)

/-- The entire unrounded source, with both marked rings, has a material
placement determined by its charts. -/
theorem raw_material_placement (round : A.Round) :
    ∃ place : range (S.rawCoord A) → S.Material, IsClosedEmbedding place ∧
      (∀ z, place ⟨S.rawCoord A z,mem_range_self z⟩=S.rawLift z) ∧
      (∀ x, place x∈S.window) := by
  let project := rangeFactorization (S.rawCoord A)
  have cp : Continuous project := (S.continuous_rawCoord A).subtype_mk _
  have onto : Surjective project := rangeFactorization_surjective
  let place (z : range (S.rawCoord A)) := S.rawLift (surjInv onto z)
  have value (z : NarrowPieces d) : place (project z)=S.rawLift z :=
    (S.raw_chart_fibers A round _ _).mpr (congrArg Subtype.val (surjInv_eq onto (project z)))
  have cont : Continuous place := (Topology.IsQuotientMap.of_surjective_continuous onto cp).continuous_iff.mpr
    (S.continuous_rawLift.congr (fun z => (value z).symm))
  have hit : Injective place := by
    intro x y eq
    obtain ⟨r,rfl⟩ := onto x
    obtain ⟨s,rfl⟩ := onto y
    rw [value,value] at eq
    exact Subtype.ext ((S.raw_chart_fibers A round r s).mp eq)
  let : CompactSpace (range (S.rawCoord A)) := isCompact_iff_compactSpace.mp (isCompact_range (S.continuous_rawCoord A))
  exact ⟨place,cont.isClosedEmbedding hit,value,fun z => S.rawLift_window _⟩

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.raw_material_placement
