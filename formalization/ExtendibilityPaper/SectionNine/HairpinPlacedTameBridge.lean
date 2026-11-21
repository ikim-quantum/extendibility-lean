import ExtendibilityPaper.SectionNine.HairpinRoundedMaterialPlacement
import ExtendibilityPaper.SectionNine.HairpinMaterialRingCollar
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothTame

/-! # A fixed tame bridge with its two material collars

The geometric half-collars, the material placement and its exterior buffer
belong to the same immersion of the two-holed ball. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight GlobalSeed
open TameParameterSpace GeometricCollar BridgeSpine BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
variable (u v : Hairpin.Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
local notation "hL" => (by norm_num : (0:ℝ)<3)
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "N" => SmoothHoledBall.Boundary (holeFunction u v r) 0 (0:V) 3
local notation "bnd" => (SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary

theorem exists_placed_tame_bridge (hw : S.w≤1) (localShape : IsLocallyInjective S.shapeMap) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∃ (R : ℝ) (P : Point bnd R) (place : X → S.Material) (η : ℝ) (hη : 0<η),
      Continuous place ∧ Injective place ∧ (∀ x, S.shapeMap (place x)=P.f.map x) ∧
      (∀ x, BufferedAt S.shapeMap (place x) η hη.le) ∧
      (∀ i, P.f.map '' {x | x.val∈sphere (if i then v else u) r}=frontier (S.outerDisk i).image ∧
        InjOn P.f.map {x | x.val∈sphere (if i then v else u) r}) ∧
      (∀ i, ∃ U : Set X, IsOpen U ∧ {x | x.val∈sphere (if i then v else u) r} ⊆ U ∧
        InjOn P.f.map U ∧ MapsTo P.f.map U (S.outerDisk i).image) ∧
      ∀ i, ∀ x∈halfCollar P {n | ((bnd).inclusion n).val∈sphere (if i then v else u) r},
        ∃ y : RoundAnnulus.Source (d+2), place x=S.ringPoint (i,y) := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  obtain ⟨ψ,put,η,hη,cput,iput,pos,buf,loc,faces,inward,marks⟩ := S.exists_buffered_round_bridge hw localShape u v hu hv sep hr small
  obtain ⟨p,hb,hp⟩ := exists_immersedRegion_of_local hu hv sep small hr ψ loc
  obtain ⟨R,hR,normal,curv,chart⟩ := isTame_of_round_boundary hu hv sep small hr p hb
  let P : Point bnd R := ⟨p,hb,normal,hR,curv,chart⟩
  let read (x : X) : ↥(roundSource u v r) := ⟨x.val,by rw [←roundBridge_eq hu hv sep small hr]; exact x.property⟩
  have cr : Continuous read := continuous_subtype_val.subtype_mk _
  have ir : Injective read := fun x y e => Subtype.ext (congrArg (fun z : ↥(roundSource u v r) => z.val) e)
  have position (x : X) : S.shapeMap ((put ∘ read) x)=P.f.map x := (pos (read x)).trans (hp x).symm
  let ends (i : Bool) : Set N := {n | ((bnd).inclusion n).val∈sphere (if i then v else u) r}
  obtain ⟨w,hw',leR,labeled⟩ := S.place_halfCollars_in_rings P localShape (put ∘ read) (cput.comp cr) position ends
    (fun i n hn => marks i (read ((bnd).inclusion n)) hn)
  have germ (i : Bool) : ∃ U : Set X, IsOpen U ∧ {x | x.val∈sphere (if i then v else u) r} ⊆ U ∧
      InjOn p.map U ∧ MapsTo p.map U (S.outerDisk i).image := by
    obtain ⟨U,op,sub,inj,into⟩ := inward i
    refine ⟨Subtype.val ⁻¹' U,op.preimage continuous_subtype_val,fun _ hx => sub hx,?_,?_⟩
    · intro x hx y hy eq
      exact Subtype.ext (inj ⟨hx,(read x).property⟩ ⟨hy,(read y).property⟩
        ((hp x).symm.trans (eq.trans (hp y))))
    · intro x hx
      rw [hp]
      exact into ⟨hx,(read x).property⟩
  refine ⟨w,P.restrictScale hw' leR,put ∘ read,η,hη,cput.comp cr,iput.comp ir,position,fun x => buf (read x),?_,germ,labeled⟩
  intro i
  change p.map '' _=_ ∧ InjOn p.map _
  obtain ⟨im,one⟩ := faces i
  constructor
  · rw [←im]
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,(hp x).symm⟩
    · rintro ⟨z,hz,rfl⟩
      have hz0 : holeFunction u v r z=0 := by
        apply ((holeFunction_sign sep small hr z).2.2).mpr
        cases i
        · exact Or.inl hz
        · exact Or.inr hz
      let x : X := ⟨z,by
        change SmoothHoledBall.definingFunction (holeFunction u v r) 0 (0:V) 3 z≤0
        simp [SmoothHoledBall.definingFunction,hz0]⟩
      exact ⟨x,hz,hp x⟩
  · intro x hx y hy eq
    exact Subtype.ext (one hx hy ((hp x).symm.trans (eq.trans (hp y))))

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_placed_tame_bridge
