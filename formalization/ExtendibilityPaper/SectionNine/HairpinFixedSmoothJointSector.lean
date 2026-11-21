import ExtendibilityPaper.SectionNine.HairpinPlacedTameBridge
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothFinal
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorScaledMaterial

/-! # Joint vacuum sector of one fixed smooth hairpin bridge

The shape, the immersion, its tame width and the two labeled ends are
chosen before either the physical system or the requested dilation. The
state is read on the actual geometric half-collars of the scaled immersion.
-/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin HairpinJoin MovingAnnuli SectionEight
open TameParameterSpace ImmersedConstraints GeometricCollar GlobalSeed BridgeSpine
universe u
variable {d : ℕ}
local notation "V" => Hairpin.Ambient d
variable (u v : Hairpin.Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem model_outer_radius_pos : (0:ℝ)<3 := by norm_num
local notation "hL" => model_outer_radius_pos
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "bnd" => (SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary
local notation "ends" => (fun (i : Bool) => {n | ((bnd).inclusion n).val∈sphere (if i then v else u) r})

/-- A fixed smooth model of Theorem 9.11 in data-radius-one units. Each
requested lower bound on the dilation can be met for all spin systems and
all bounded local dimensions with the same model and both prescribed faces. -/
theorem exists_fixed_smooth_joint_sector :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.source_isManifold hg hL hhole hreg
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
    letI : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
    ∃ (S : BridgeShape d) (R : ℝ) (P : Point bnd R),
      (∀ i, P.f.map '' {x | x.val∈sphere (if i then v else u) r}=frontier (S.outerDisk i).image ∧
        InjOn P.f.map {x | x.val∈sphere (if i then v else u) r}) ∧
      (∀ i, ∃ U : Set X, IsOpen U ∧ {x | x.val∈sphere (if i then v else u) r} ⊆ U ∧
        InjOn P.f.map U ∧ MapsTo P.f.map U (S.outerDisk i).image) ∧
      ∀ minScale : ℝ, ∃ s : ℝ, ∃ hs : 0<s, minScale ≤ s ∧ ∃ hR : 8<s*R,
        ∀ (H : AmbientSpinSystem.{0,u} V) (g : GlobalState H.siteBasis) {micro : ℝ},
        MicroExtendible H g micro 1 → 0 < micro → micro≤(MainScales.constants (d+2)).microscopic →
        micro≤1/(294912*((2*depth d : ℕ):ℝ)^2) →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        GlobalJointSectorNonempty (H:=reflectedSystem H) g
          (Point.similarity 0 s hs (LinearIsometryEquiv.refl ℝ _) P) (by norm_num : (0:ℝ)≤8)
          hR one_pos (by linarith) ends := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨S,η,hη,hw,_,physical⟩ := exists_fixed_smooth_bridge_shape.{u} d
  have localShape : IsLocallyInjective S.shapeMap := by
    let E : AmbientSpinSystem.{0,u} V := {
      Site := PEmpty
      position := PEmpty.elim
      dim := fun _ => 1
      dim_pos := fun _ => Nat.zero_lt_one
      finite_on_compact := fun _ _ => Set.toFinite _ }
    obtain ⟨M,_,_,_,_,real⟩ := physical 0 1
    obtain ⟨F,-⟩ := M.paths 0
    obtain ⟨B⟩ := real (len:=(((0:ℕ):ℝ)+2)*M.W) (by have := M.positive; positivity) F (reflectedSystem E)
    exact fixed_shape_locally_injective (H:=E) B
  obtain ⟨R,P,place,α,hα,cp,ip,pos,buffer,faces,inward,collars⟩ := S.exists_placed_tame_bridge u v hu hv sep hr small hw localShape
  obtain ⟨threshold,seed⟩ := exists_material_joint_seed_threshold_of_buffer.{u} P ends localShape place cp ip pos hα buffer
    (fun i x hx => by obtain ⟨y,hy⟩ := collars i x hx; exact ⟨(i,y),hy.symm⟩)
  refine ⟨S,R,P,faces,inward,fun minScale => ?_⟩
  obtain ⟨M,wide,_,_,_,real⟩ := physical 0 (max (max (minScale/4) (threshold/4)) (3/R))
  have lower := (le_max_left (max (minScale/4) (threshold/4)) (3/R)).trans wide
  have sMin := (le_max_left (minScale/4) (threshold/4)).trans lower
  have sThreshold := (le_max_right (minScale/4) (threshold/4)).trans lower
  have radius := (div_le_iff₀ P.positive).mp ((le_max_right _ (3/R)).trans wide)
  obtain ⟨F,-⟩ := M.paths 0
  refine ⟨4*M.W,by linarith [M.positive],by linarith,by linarith,?_⟩
  intro H g micro hext hm hs hstep D dim
  obtain ⟨B⟩ := real (len:=(((0:ℕ):ℝ)+2)*M.W) (by have := M.positive; positivity) F (reflectedSystem H)
  exact (seed (H:=H) B (by linarith) g hext hm hs hstep D dim).choose_spec

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
#print axioms ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_fixed_smooth_joint_sector
