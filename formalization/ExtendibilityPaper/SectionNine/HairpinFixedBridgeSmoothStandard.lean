import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothRegion

/-! One smooth normalized bridge inside the buffered bridge material.

The rounding of the smooth bridge is confined to two explicit open pieces
of the collars of the fixed material: the part of the wide handle within
the collar depth of each annulus. With this choice the smooth immersed
region on the two-holed ball has image inside the physical image of the
buffered material, contains the two narrow annuli and the handle of half
width outside the two collar pieces, and carries the two hole spheres of
the round source bijectively onto the two outer spheres of the annuli. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open scoped Topology ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
open MovingAnnuli SectionEight Set Metric Topology Filter BridgeSpine BridgeSpine.CapHandle StandardMerging
variable {d : ℕ}
local notation "V" => Geometry.Ambient (d+1+1)

namespace BridgeShape
variable (S : BridgeShape d)

/-- Handle parameters within the collar depth of one annulus. -/
def endInterval (i : Bool) : Set ℝ :=
  if i then Ioo (portParameter S.K S.q (-S.e) true) (portParameter S.K S.q S.e true)
  else Ioo (portParameter S.K S.q S.e false) (portParameter S.K S.q (-S.e) false)

/-- The open piece of the wide handle inside the collar of one annulus. -/
def rimDomain (i : Bool) : Set (Hairpin.Ambient d) :=
  {x | ‖transverse d x‖<S.w ∧ x 0∈S.endInterval i}

def rimNeighborhood (i : Bool) : Set V := handleChart d (3/4) S.q '' S.rimDomain i

private theorem root_pos (h : ℝ) (hh : h≤S.e) : 0<2+(3/4+S.K+10-h)/S.q := by
  have hq := S.q_pos
  have hK := S.bound
  have he := S.depth_le
  have := div_pos (by linarith : (0:ℝ)<3/4+S.K+10-h) hq
  linarith

private theorem root_lt {a b : ℝ} (hab : a<b) (hb : b≤S.e) :
    √(2+(3/4+S.K+10-b)/S.q)<√(2+(3/4+S.K+10-a)/S.q) := by
  apply Real.sqrt_lt_sqrt (S.root_pos b hb).le
  have := div_lt_div_of_pos_right (show (3/4:ℝ)+S.K+10-b<3/4+S.K+10-a by linarith) S.q_pos
  linarith

theorem rimDomain_open (i : Bool) : IsOpen (S.rimDomain i) := by
  have h₀ : Continuous (fun x : Hairpin.Ambient d => x 0) := by fun_prop
  have ht : Continuous (fun x : Hairpin.Ambient d => ‖transverse d x‖) := by
    unfold transverse plane; fun_prop
  refine (isOpen_lt ht continuous_const).inter ?_
  cases i
  · exact isOpen_Ioo.preimage h₀
  · exact isOpen_Ioo.preimage h₀

/-- Each point of the collar piece lies on a slice of height less than the
collar depth. -/
theorem rimDomain_height (i : Bool) {x : Hairpin.Ambient d} (hx : x∈S.rimDomain i) :
    x∈bridgeDomain d S.K S.q S.w S.e ∧ ∃ h : ℝ, |h|<S.e ∧ x 0=portParameter S.K S.q h i := by
  have hq := S.q_pos
  have he := S.depth_pos
  let h := 3/4+S.K+10+S.q*(2-(x 0)^2)
  have hroot : 2+(3/4+S.K+10-h)/S.q=(x 0)^2 := by dsimp [h]; field_simp; ring
  obtain ⟨hw,hI⟩ := hx
  have pe := S.root_pos S.e le_rfl
  have pme := S.root_pos (-S.e) (by linarith)
  cases i
  · have hI' : x 0∈Ioo (portParameter S.K S.q S.e false) (portParameter S.K S.q (-S.e) false) := hI
    rw [portParameter_false,portParameter_false] at hI'
    have pos : 0<x 0 := lt_of_le_of_lt (Real.sqrt_nonneg _) hI'.1
    have lo : 2+(3/4+S.K+10-S.e)/S.q<(x 0)^2 := (Real.sqrt_lt' pos).mp hI'.1
    have hi : (x 0)^2<2+(3/4+S.K+10-(-S.e))/S.q := (Real.lt_sqrt pos.le).mp hI'.2
    have hlt : |h|<S.e := by
      rw [abs_lt]
      have e1 : (3/4+S.K+10-S.e)/S.q<(x 0)^2-2 := by linarith
      have e2 : (x 0)^2-2<(3/4+S.K+10-(-S.e))/S.q := by linarith
      rw [div_lt_iff₀ hq] at e1
      rw [lt_div_iff₀ hq] at e2
      dsimp [h]
      constructor <;> nlinarith
    refine ⟨⟨⟨?_,hI'.2.le⟩,hw.le⟩,h,hlt,?_⟩
    · rw [portParameter_true]
      linarith [Real.sqrt_nonneg (2+(3/4+S.K+10-(-S.e))/S.q)]
    · rw [portParameter_false,hroot,Real.sqrt_sq pos.le]
  · have hI' : x 0∈Ioo (portParameter S.K S.q (-S.e) true) (portParameter S.K S.q S.e true) := hI
    rw [portParameter_true,portParameter_true] at hI'
    have neg : x 0<0 := lt_of_lt_of_le hI'.2 (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have lo : 2+(3/4+S.K+10-S.e)/S.q<(x 0)^2 := by
      have h := (Real.sqrt_lt' (show 0< -x 0 by linarith)).mp (by linarith [hI'.2])
      rwa [neg_sq] at h
    have hi : (x 0)^2<2+(3/4+S.K+10-(-S.e))/S.q := by
      have h := (Real.lt_sqrt (show 0≤ -x 0 by linarith)).mp (by linarith [hI'.1])
      rwa [neg_sq] at h
    have hlt : |h|<S.e := by
      rw [abs_lt]
      have e1 : (3/4+S.K+10-S.e)/S.q<(x 0)^2-2 := by linarith
      have e2 : (x 0)^2-2<(3/4+S.K+10-(-S.e))/S.q := by linarith
      rw [div_lt_iff₀ hq] at e1
      rw [lt_div_iff₀ hq] at e2
      dsimp [h]
      constructor <;> nlinarith
    refine ⟨⟨⟨hI'.1.le,?_⟩,hw.le⟩,h,hlt,?_⟩
    · rw [portParameter_false]
      linarith [Real.sqrt_nonneg (2+(3/4+S.K+10-(-S.e))/S.q)]
    · rw [portParameter_true,hroot]
      have : √((x 0)^2)= -x 0 := by
        rw [show (x 0)^2=(-x 0)^2 by ring,Real.sqrt_sq (by linarith)]
      rw [this,neg_neg]

theorem rimNeighborhood_open (i : Bool) : IsOpen (S.rimNeighborhood i) := by
  have sub : S.rimDomain i ⊆ S.handleOPH.source :=
    fun x hx => S.handleOPH_source (S.rimDomain_height i hx).1
  exact S.handleOPH.isOpen_image_of_subset_source (S.rimDomain_open i) sub

/-- Both attaching rims lie in their collar pieces. -/
theorem rim_mem (i : Bool) (x : Geometry.Ambient (d+1)) (hx : ‖x‖=1) :
    S.collarGerm i (0,x)∈S.rimNeighborhood i := by
  refine ⟨S.tubeCoord (portSign i*(1+0),x),⟨?_,?_⟩,rfl⟩
  · rw [tubeCoord_transverse,norm_smul,transverseCopy_norm,hx,Real.norm_eq_abs,
      abs_of_pos (by linarith [S.width_pos])]
    linarith [S.width_pos]
  · rw [tubeCoord_zero]
    have he := S.depth_pos
    have l1 := S.root_lt (a:=0) (b:=S.e) he le_rfl
    have l2 := S.root_lt (a:=-S.e) (b:=0) (by linarith) he.le
    cases i
    · have hs : -S.halfLength*(portSign false*(1+0))=S.halfLength := by simp [portSign]
      change -S.halfLength*(portSign false*(1+0))∈Ioo (portParameter S.K S.q S.e false)
        (portParameter S.K S.q (-S.e) false)
      rw [hs,halfLength,portParameter_false,portParameter_false,portParameter_false]
      exact ⟨l1,l2⟩
    · have hs : -S.halfLength*(portSign true*(1+0))= -S.halfLength := by simp [portSign]
      change -S.halfLength*(portSign true*(1+0))∈Ioo (portParameter S.K S.q (-S.e) true)
        (portParameter S.K S.q S.e true)
      rw [hs,halfLength,portParameter_false,portParameter_true,portParameter_true]
      exact ⟨neg_lt_neg l2,neg_lt_neg l1⟩

theorem outerDisk_frontier (i : Bool) :
    frontier (S.outerDisk i).image=S.endChart i '' sphere (shellCenter d) 8 := by
  rw [outerDisk_image]
  change frontier ((S.endChart i).toHomeomorph '' _)=(S.endChart i).toHomeomorph '' _
  rw [←(S.endChart i).toHomeomorph.image_frontier,frontier_closedBall _ (by norm_num : (8:ℝ)≠0)]

/-- The collar pieces stay away from the outer spheres. -/
theorem rimNeighborhood_disjoint (hw : S.w≤1) (i : Bool) :
    Disjoint (S.rimNeighborhood i) (frontier (S.outerDisk i).image) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ hf
  obtain ⟨hD,h,hh,ht⟩ := S.rimDomain_height i hx
  obtain ⟨v,hv,eq⟩ := S.slice_collar i hh.le hD ht
  rw [S.outerDisk_frontier,eq] at hf
  obtain ⟨z,hz,hzeq⟩ := hf
  rw [endChart_apply] at hzeq
  have hz' : templateChart d z=attachmentChart d (v,h) := placedMap_one_injective _ _ _ hzeq
  have hzs : z=(templateChart d).symm (attachmentChart d (v,h)) := by
    rw [←hz',(templateChart d).symm_apply_apply]
  have hd := attachment_dist_sq v h (hv.trans hw)
  rw [←hzs,mem_sphere.mp hz] at hd
  have hroot : √(49-‖v‖^2)≤7 := by
    rw [show (7:ℝ)=√49 by rw [show (49:ℝ)=7^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v‖])
  have he := S.depth_le
  obtain ⟨h1,h2⟩ := abs_lt.mp hh
  nlinarith [Real.sqrt_nonneg (49-‖v‖^2),mul_nonneg (Real.sqrt_nonneg (49-‖v‖^2)) (sub_nonneg.mpr h2.le),
    mul_nonneg (Real.sqrt_nonneg (49-‖v‖^2)) (show 0≤h+S.e by linarith)]

/-- **One smooth normalized bridge inside the buffered material.** -/
theorem exists_smooth_bridge (hw : S.w≤1) (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) :
    letI := SmoothHoledBall.sourceChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
      (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
    letI := SmoothHoledBall.boundaryChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
      (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
    ∃ p : ImmersedRegion (d+1+1) (SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3)
        (SmoothHoledBall.Boundary (holeFunction u v r) 0 (0:V) 3),
      p.boundary=(SmoothHoledBall.immersedRegion (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
        (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)).boundary ∧
      (∀ m, (∃ i, p.map m∈((S.outerDisk i).image \ interior (S.holeDisk i).image) ∪ S.rimNeighborhood i) ∨
        p.map m∈S.tubeMap '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)) ∧
      (∀ m, p.map m∈range S.shapeMap) ∧
      (∀ i, ∀ w∈(S.outerDisk i).image \ interior (S.holeDisk i).image, w∉S.rimNeighborhood i →
        ∃ m, p.map m=w) ∧
      (∀ q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1,
        S.tubeMap q∉S.rimNeighborhood false ∪ S.rimNeighborhood true → ∃ m, p.map m=S.tubeMap q) ∧
      ∀ i, p.map '' {m | m.val∈sphere (if i then v else u) r}=frontier (S.outerDisk i).image ∧
        InjOn p.map {m | m.val∈sphere (if i then v else u) r} := by
  let := SmoothHoledBall.sourceChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
    (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
  let := SmoothHoledBall.boundaryChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
    (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
  obtain ⟨ψ,loc,image,shells,handle,faces⟩ := S.exists_round_realization hw S.rimNeighborhood
    S.rimNeighborhood_open S.rim_mem u v hu hv sep hr small
  obtain ⟨p,hb,hp⟩ := exists_immersedRegion_of_local hu hv sep small hr ψ loc
  have mem (m : SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3) : m.val∈roundSource u v r := by
    rw [←roundBridge_eq hu hv sep small hr]; exact m.property
  have lift {z : V} (hz : z∈roundSource u v r) :
      ∃ m : SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3, m.val=z :=
    ⟨⟨z,by
      have h := hz
      rw [←roundBridge_eq hu hv sep small hr] at h
      exact h⟩,rfl⟩
  have inShape (y : V) (h : (∃ i, y∈((S.outerDisk i).image \ interior (S.holeDisk i).image) ∪
      S.rimNeighborhood i) ∨ y∈S.tubeMap '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)) :
      y∈range S.shapeMap := by
    rcases h with ⟨i,h|h⟩|h
    · rw [S.shell_eq] at h
      obtain ⟨_,⟨x,rfl⟩,rfl⟩ := h
      obtain ⟨η,hη,hh⟩ := innerRing_buffer d
      obtain ⟨z,hz⟩ := hh x (mem_closedBall_self hη.le)
      exact ⟨S.ringPoint (i,z),by
        change placedMap d 1 S.K S.q i ((markedRing d).map z)=_
        rw [hz]⟩
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨S.handlePoint ⟨x,(S.rimDomain_height i hx).1⟩,rfl⟩
    · obtain ⟨q,hq,rfl⟩ := h
      exact ⟨S.handlePoint ⟨S.tubeCoord q,S.handleDomain_subset_bridgeDomain
        (S.tubeCoord_mem (abs_le.mpr hq.1) (mem_closedBall_zero_iff.mp hq.2))⟩,rfl⟩
  refine ⟨p,hb,fun m => ?_,fun m => ?_,fun i w hw' out => ?_,fun q hq out => ?_,fun i => ?_⟩
  · rw [hp]; exact image m.val (mem m)
  · apply inShape
    rw [hp]; exact image m.val (mem m)
  · obtain ⟨z,hz,eq⟩ := shells i w hw' out
    obtain ⟨m,rfl⟩ := lift hz
    exact ⟨m,(hp m).trans eq⟩
  · obtain ⟨z,hz,eq⟩ := handle q hq out
    obtain ⟨m,rfl⟩ := lift hz
    exact ⟨m,(hp m).trans eq⟩
  · obtain ⟨im,inj⟩ := faces i (S.rimNeighborhood_disjoint hw i)
    have sphereIn : sphere (if i then v else u) r ⊆ roundSource u v r := by
      intro z hz
      have hz0 : holeFunction u v r z=0 := by
        apply ((holeFunction_sign sep small hr z).2.2).mpr
        cases i
        · exact Or.inl hz
        · exact Or.inr hz
      rw [←roundBridge_eq hu hv sep small hr]
      change SmoothHoledBall.definingFunction (holeFunction u v r) 0 (0:V) 3 z≤0
      simp [SmoothHoledBall.definingFunction,hz0]
    constructor
    · rw [←im]
      ext w
      constructor
      · rintro ⟨m,hm,rfl⟩
        exact ⟨m.val,hm,(hp m).symm⟩
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨m,rfl⟩ := lift (sphereIn hz)
        exact ⟨m,hz,hp m⟩
    · intro a ha b hb' eq
      rw [hp,hp] at eq
      exact Subtype.ext (inj ha hb' eq)

end BridgeShape
end ExtendibilityPaper.SectionNine.HairpinJoin
