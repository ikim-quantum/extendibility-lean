import ExtendibilityPaper.SectionNine.BridgeRoundingNeighborhood
import ExtendibilityPaper.SectionNine.HairpinOpenBufferedMaterial
import ExtendibilityPaper.SectionNine.HairpinRawMaterialBody

/-! # An actual buffered material placement throughout a rounding neighborhood

The raw cap and handle embedding extends injectively through a whole
neighborhood of the two rims. Every material point of this enlarged
domain has a physical buffer of the same positive width. The extension
uses the actual inverse cap chart at each rim. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight GlobalSeed
open BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)
variable (A : StandardAttachment S.outerDisk S.holeDisk S.collarGerm)

/-- Keeping the placement inside the open set with a uniform buffer
allows the smooth rounding to include both sides of the raw rim. -/
theorem material_rounding_window (round : A.Round) (localShape : IsLocallyInjective S.shapeMap)
    (Nb : Bool → Set P) (Φ : P → V) (openN : ∀ i, IsOpen (Nb i)) (target : ∀ i, Nb i⊆(A.annulus i).target)
    (onN : ∀ i, ∀ z∈Nb i, Φ z=(A.annulus i).symm z)
    (capN : ∀ i, ∀ y∈capBall d i, y∉interior (A.placement i '' closedBall 0 (1/2)) → y∈Nb i)
    (onRing : ∀ i, ∀ w∈(S.outerDisk i).image \ interior (S.holeDisk i).image, Φ (A.annulus i w)=w)
    (onHandle : ∀ q∈handleCylinder (d+1), Φ (physicalHandle q)=S.tubeMap q) :
    ∃ (O : Set P) (f : ↥(range (S.rawCoord A)∪O) → S.Material) (η : ℝ) (hη : 0<η),
      IsOpen O ∧ attachingRims (d+1)⊆O ∧ Continuous f ∧ Injective f ∧
      (∀ z, S.shapeMap (f z)=Φ z.val) ∧ (∀ z, BufferedAt S.shapeMap (f z) η hη.le) ∧
      ∀ z : NarrowPieces d, f ⟨S.rawCoord A z,Or.inl (mem_range_self z)⟩=S.rawLift z := by
  let K := range (S.rawCoord A)
  obtain ⟨raw,embed,eq,window⟩ := S.raw_material_placement A round
  obtain ⟨η,hη,U,opU,wU,buffer⟩ := S.exists_open_buffered_window localShape
  have pos (x : K) : S.shapeMap (raw x)=Φ x.val := by
    obtain ⟨_,z,rfl⟩ := x
    rw [eq]
    exact (S.raw_position A onRing onHandle z).symm
  have charts (x : P) (hx : x∈attachingRims (d+1)) :
      ∃ patch : Set P, IsOpen patch ∧ x∈patch ∧ ContinuousOn Φ patch ∧ InjOn Φ patch := by
    have union := S.rim_in_cap_neighborhoods A capN hx
    obtain ⟨i,hit⟩ : ∃ i, x∈Nb i := union.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    refine ⟨Nb i,openN i,hit,((A.annulus i).continuousOn_symm.mono (target i)).congr (onN i),?_⟩
    intro a ha b hb same
    rw [onN i a ha,onN i b hb] at same
    exact (A.annulus i).symm.injOn (target i ha) (target i hb) same
  have subK : attachingRims (d+1)⊆K := by
    intro z hz
    obtain ⟨i,same,hn,_⟩ := rim_eq_handle hz
    refine ⟨Sum.inl ⟨(portSign i,z.2),⟨by cases i <;> norm_num [portSign],mem_closedBall_zero_iff.mpr hn.le⟩⟩,same.symm⟩
  have compact : IsCompact K := isCompact_range (S.continuous_rawCoord A)
  obtain ⟨O,f,op,inc,cf,one,phy,start⟩ := thicken_compact_material_rim compact attachingRims_compact subK Φ
    S.shapeMap S.continuous_shapeMap localShape raw embed.continuous embed.injective pos charts (fun x => by
      have h := buffer (raw x) (wU (window x))
      let centered (v : V) := ∃ s : C(closedBall v η,S.Material),
        (∀ z, S.shapeMap (s z)=z.val) ∧ s ⟨v,mem_closedBall_self hη.le⟩=raw x
      exact ⟨η,hη,(congrArg centered (pos x)).mp h⟩)
  obtain ⟨H,oH,hH⟩ := isOpen_induced_iff.mp (opU.preimage cf)
  have all (x : K) : x.val∈H := by
    have good : f ⟨x.val,Or.inl x.property⟩∈U := (start x).symm ▸ wU (window x)
    exact (show (⟨x.val,Or.inl x.property⟩ : ↥(K∪O))∈Subtype.val ⁻¹' H from hH.symm ▸ good)
  let patch := O∩H
  let includePoint (x : ↥(K∪patch)) : ↥(K∪O) := ⟨x.val,x.property.imp_right And.left⟩
  have ci : Continuous includePoint := continuous_subtype_val.subtype_mk _
  have hits (x : ↥(K∪patch)) : f (includePoint x)∈U := by
    have h : x.val∈H := x.property.elim (fun k => all ⟨_,k⟩) And.right
    exact (show includePoint x∈f ⁻¹' U from hH ▸ h)
  refine ⟨patch,f ∘ includePoint,η,hη,op.inter oH,fun z hz => ⟨inc hz,all ⟨z,subK hz⟩⟩,cf.comp ci,
    one.comp (fun a b h => Subtype.ext (congrArg (fun z : ↥(K∪O) => z.val) h)),fun z => phy _,
    fun z => buffer _ (hits z),?_⟩
  intro z
  exact (start ⟨_,mem_range_self z⟩).trans (eq z)
end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.material_rounding_window
