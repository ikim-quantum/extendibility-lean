import ExtendibilityPaper.SectionNine.BridgeCappedDiskPlacement
import ExtendibilityPaper.SectionNine.BridgeCapMaterialCollarPlacement
import ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy

/-! A filled cap can be placed in its prescribed collar coordinates while
sending the disk to be removed into a chosen interior neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {d m : ℕ}

/-- Move any compact part of the open ball into a prescribed open patch.
The motion at time one is supported on a compact subset of the open ball. -/
theorem move_compact_in_cap {K U : Set (Ambient d)} (cK : IsCompact K)
    (inside : K ⊆ ball 0 1) (op : IsOpen U) (target : (U ∩ ball 0 1).Nonempty) :
    ∃ (D : Ambient d ≃ₘ[ℝ] Ambient d) (S : Set (Ambient d)), IsCompact S ∧ S ⊆ ball 0 1 ∧
      (∀ x∉S, D x=x) ∧ D '' K ⊆ U := by
  let e : OpenPartialHomeomorph (Ambient d) (Ambient d) := .univUnitBall
  have allE : ∀ x, x∈e.source := fun _ => trivial
  have smooth : ContDiff ℝ ∞ e := OpenPartialHomeomorph.contDiff_univUnitBall
  have inverse : ContDiffOn ℝ ∞ e.symm e.target := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  obtain ⟨y,hy,hball⟩ := target
  let w := e.symm y
  have near : e ⁻¹' U ∈ 𝓝 w := (op.preimage smooth.continuous).mem_nhds (by
    change e (e.symm y)∈U; rwa [e.right_inv hball])
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp near
  let L := e.symm '' K
  have compactL : IsCompact L := cK.image_of_continuousOn (inverse.continuousOn.mono inside)
  obtain ⟨R,hR,bound⟩ := compactL.isBounded.subset_ball_lt 0 0
  let k := min 1 (ε/(R+1))
  have hk : 0<k := lt_min zero_lt_one (by positivity)
  have hk1 : k≤1 := min_le_left _ _
  let scale := CompactFiberShrinkIsotopy.factor k
  have pos := CompactFiberShrinkIsotopy.factor_pos hk hk1
  let H (t : ℝ) : Ambient d ≃ₘ[ℝ] Ambient d := {
    toFun := fun x => t • w + scale t • x
    invFun := fun x => (scale t)⁻¹ • (x-t • w)
    left_inv := fun x => by simp [smul_smul,scale,(pos t).ne']
    right_inv := fun x => by simp [smul_smul,scale,(pos t).ne']
    contMDiff_toFun := by change ContMDiff _ _ _ (fun x : Ambient d => t • w + scale t • x); apply ContDiff.contMDiff; fun_prop
    contMDiff_invFun := by change ContMDiff _ _ _ (fun x : Ambient d => (scale t)⁻¹ • (x-t • w)); apply ContDiff.contMDiff; fun_prop }
  have joint : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) :=
    (contDiff_fst.smul contDiff_const).add (((CompactFiberShrinkIsotopy.contDiff_factor k).comp contDiff_fst).smul contDiff_snd)
  obtain ⟨A,S,cs,_,_,track⟩ := supported_compact_track H joint
    (fun x => by change (0:ℝ) • w + scale 0 • x=x; simp [scale,CompactFiberShrinkIsotopy.factor_of_nonpos]) compactL
  obtain ⟨fixed,acts⟩ := track 1 ⟨zero_le_one,le_rfl⟩
  let D := SmoothChartSupportedMotion.ambientDiffeomorph e (A 1) cs
    (fun x _ => allE x) fixed smooth.contDiffOn inverse
  refine ⟨D,e '' S,cs.image smooth.continuous,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact e.map_source (allE x)
  · exact fun x hx => SmoothChartSupportedMotion.ambientDiffeomorph_fixed _ _ _ _ _ _ _ hx
  · rintro _ ⟨x,hx,rfl⟩
    let z := e.symm x
    have hL : z∈L := ⟨x,hx,rfl⟩
    have eq : e z=x := e.right_inv (inside hx)
    have onChart : D (e z)=e (A 1 z) :=
      SmoothChartSupportedMotion.ambientDiffeomorph_apply _ _ _ _ _ _ _ (allE _)
    rw [←eq,onChart,acts hL]
    apply small
    change dist ((1:ℝ) • w + scale 1 • z) w < ε
    simp only [one_smul,scale,CompactFiberShrinkIsotopy.factor_of_one_le k le_rfl,
      dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hk.le]
    have hbound := mem_ball_zero_iff.mp (bound hL)
    have hmul := (le_div_iff₀ (show 0<R+1 by linarith)).mp (min_le_right 1 (ε/(R+1)))
    change k*(R+1)≤ε at hmul
    nlinarith [mul_lt_mul_of_pos_left hbound hk]

local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

/-- Interior of the physical cap at axial distance greater than a quarter
from the seam band. -/
def distalCapPatch (s : ℝ) : Set P :=
  {p | 3+1/4 < abs p.1 ∧ (p.1-3*s)^2+‖p.2‖^2<1}

theorem distalCapPatch_isOpen (s : ℝ) : IsOpen (distalCapPatch (m:=m) s) :=
  (isOpen_lt continuous_const continuous_fst.abs).inter
    (isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.norm.pow 2)) continuous_const)

/-- Both a prescribed attaching collar and an arbitrary compact subset
of the cap interior can be controlled in one placement. In particular
the disk to be removed may be kept clear of the subsequent rounding. -/
theorem place_collar_with_interior_hole [NeZero m] (a : OpenPartialHomeomorph P V)
    (ca : {0} ×ˢ closedBall (0:E) 1 ⊆ a.source)
    (sa : ContDiffOn ℝ ∞ a a.source) (sia : ContDiffOn ℝ ∞ a.symm a.target)
    (side : ∀ p∈a.source, ‖a p‖<1 ↔ 0<p.1) (s : ℝ) (hs : |s|=1)
    {K : Set V} (compactK : IsCompact K) (inside : K⊆ball 0 1) :
    ∃ (A : V ≃ₘ[ℝ] P) (W : Set P), IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
      W ⊆ a.source ∧
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2≤1 ↔ z∈closedBall 0 1) ∧
      (∀ p∈W, A (a p)=physicalHandle (s*(1+p.1),p.2)) ∧ A '' K ⊆ distalCapPatch s := by
  obtain ⟨A,W,op,face,src,caps,placed⟩ := place_material_collar_at_port a ca sa sia side s hs
  let U := A ⁻¹' distalCapPatch s
  have openU : IsOpen U := (distalCapPatch_isOpen s).preimage A.continuous
  have inBall : U⊆ball 0 1 := by
    rw [←interior_closedBall (0:V) one_ne_zero]
    exact interior_maximal (fun z hz => (caps z).mp hz.2.le) openU
  let q : P := ((7/2)*s,0)
  have sq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  have far : q∈distalCapPatch s := by
    change 3+1/4 < abs (7/2*s) ∧ (7/2*s-3*s)^2+‖(0:E)‖^2<1
    rw [abs_mul,hs,norm_zero]; constructor
    · norm_num
    · nlinarith
  have witness : A.symm q ∈ U := by change A (A.symm q)∈distalCapPatch s; rwa [A.apply_symm_apply]
  obtain ⟨D,S,cS,inS,fix,moves⟩ := move_compact_in_cap compactK inside openU ⟨_,witness,inBall witness⟩
  let O := W ∩ (a.source ∩ a ⁻¹' Sᶜ)
  have cover : {0} ×ˢ closedBall (0:E) 1 ⊆ O := by
    rintro ⟨t,x⟩ h
    have hW := face h
    refine ⟨hW,src hW,?_⟩
    intro hit
    have pos := (side _ (src hW)).mp (mem_ball_zero_iff.mp (inS hit))
    have ht : t=0 := h.1
    simp [ht] at pos
  have preserve := SmoothDiffeomorphMovingHoledBallImages.image_closedBall
    (fun _ : ℝ => D) 0 0 1 (fun x hx => fix x (fun h => hx (inS h)))
  refine ⟨D.trans A,O,op.inter (a.isOpen_inter_preimage cS.isClosed.isOpen_compl),cover,
    fun _ hp => hp.2.1,?_,?_,?_⟩
  · intro z
    change ((A (D z)).1-3*s)^2+‖(A (D z)).2‖^2≤1 ↔ _
    rw [caps]
    constructor
    · intro hz; rw [←preserve] at hz; obtain ⟨x,hx,eq⟩ := hz; exact D.injective eq ▸ hx
    · intro hz; rw [←preserve]; exact ⟨_,hz,rfl⟩
  · intro p hp
    change A (D (a p))=_
    rw [fix _ hp.2.2]; exact placed p hp.1
  · rintro _ ⟨z,hz,rfl⟩
    exact moves ⟨z,hz,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
