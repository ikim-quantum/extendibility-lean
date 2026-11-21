import ExtendibilityPaper.SectionNine.HairpinHandleChart

/-! The straight end slices of the physical handle are precisely the
spherical graph disks on the two annular attachments. -/
noncomputable section
open scoped RealInnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Set Metric Real
variable {d : ℕ}

private theorem port_iff (x : Ambient d) : x∈Geometry.normalHyperplane (axis d) ↔ x 0=0 := by
  unfold Geometry.normalHyperplane
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [axis,EuclideanSpace.inner_single_left]

private theorem frame_slice {t : ℝ} (ht : 1 < |t|) (w : ℝ) :
    normalFrame t '' {x : Ambient d | x 0=0 ∧ ‖x‖≤w} =
      {x : Ambient d | x∈Geometry.normalHyperplane (axis d) ∧ ‖x‖≤w} := by
  rw [normalFrame_disk d 0 (r:=1) zero_lt_one,straight_tangent d ht]
  have ht₀ : t≠0 := by rintro rfl; norm_num at ht
  ext x
  simp [real_inner_smul_right,EuclideanSpace.inner_single_right,port_iff,ht₀,and_comm]

/-- Comparison on a whole transverse slice, allowing the material frame to
turn between the two ends. The height is measured from the inner annulus. -/
theorem handle_slice_eq_attachment {L r K t w : ℝ} (i : Bool) (ht : 1 < |t|)
    (hi : r*height t=ordinate r i)
    (hgraph : ∀ v : PortPlane d, ‖v‖≤w →
      graphHeight (‖v‖^2)+(L+r*(2-t^2)+K+10)≤ -1/4) :
    (fun x : Ambient d => handleChart d L r (plane d t 0+x)) ''
        {x | x 0=0 ∧ ‖x‖≤w} =
      (fun v : PortPlane d => placedMap d 1 K r i
        (attachmentChart d (v,L+r*(2-t^2)+K+10))) '' closedBall 0 w := by
  let h := L+r*(2-t^2)+K+10
  have formula (x : Ambient d) (hx : x 0=0) (v : PortPlane d)
      (hv : ‖v‖≤w) (he : normalFrame t x=v) :
      handleChart d L r (plane d t 0+x)=placedMap d 1 K r i (attachmentChart d (v,h)) := by
    have hax : (plane d t 0+x) 0=t := by simp [hx]
    have htr : transverse d (plane d t 0+x)=x := by rw [transverse,hax]; abel
    have hn : ‖v‖=‖x‖ := by change ‖(v:Ambient d)‖=_; rw [←he,normalFrame_norm]
    rw [handleChart_apply,hax,htr,he,←hn,attachmentChart_graph v h (hgraph v hv)]
    simp only [placedMap,one_smul,Hairpin.core,hi,plane,axis,h]
    module
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hm : normalFrame t x∈normalFrame t '' {x : Ambient d | x 0=0 ∧ ‖x‖≤w} :=
      ⟨x,hx,rfl⟩
    rw [frame_slice ht] at hm
    let v : PortPlane d := ⟨normalFrame t x,hm.1⟩
    exact ⟨v,mem_closedBall_zero_iff.mpr hm.2,(formula x hx.1 v hm.2 rfl).symm⟩
  · rintro ⟨v,hv,rfl⟩
    have hnorm := mem_closedBall_zero_iff.mp hv
    have hm : (v:Ambient d)∈{x : Ambient d | x∈Geometry.normalHyperplane (axis d) ∧ ‖x‖≤w} :=
      ⟨v.property,hnorm⟩
    rw [←frame_slice ht] at hm
    obtain ⟨x,hx,he⟩ := hm
    exact ⟨x,hx,formula x hx.1 v hnorm he⟩

/-- Signed core parameter at an axial height above either annular face. -/
def portParameter (K r h : ℝ) (i : Bool) : ℝ :=
  if i then -√(2+(3/4+K+10-h)/r) else √(2+(3/4+K+10-h)/r)

private theorem port_parameter_spec {K r h : ℝ} (hK : 1≤K) (hr : 0<r)
    (hh : h≤1) (i : Bool) :
    let t := portParameter K r h i
    1 < |t| ∧ r*height t=ordinate r i ∧ 3/4+r*(2-t^2)+K+10=h := by
  let q := 2+(3/4+K+10-h)/r
  have hq : 1<q := by
    dsimp [q]
    linarith [div_pos (by linarith : 0<(3/4:ℝ)+K+10-h) hr]
  have hs : (√q)^2=q := sq_sqrt (by linarith)
  have hroot : 1<√q := by nlinarith [sqrt_nonneg q]
  have he : 3/4+r*(2-q)+K+10=h := by
    dsimp [q]
    field_simp
    ring
  cases i <;> simp only [portParameter, Bool.false_eq_true, ite_false, ite_true, ordinate]
  · change 1 < |√q| ∧ _ ∧ _
    rw [abs_of_pos (by linarith),height_upper hroot.le,hs]
    exact ⟨hroot,mul_one _,he⟩
  · change 1 < |-√q| ∧ _ ∧ _
    rw [abs_neg,abs_of_pos (by linarith),height_lower (by linarith : -√q≤ -1),neg_sq,hs]
    exact ⟨hroot,mul_neg_one _,he⟩

/-- The two actual end disks agree on an entire band of heights. One width
works on both ends before a material arm length is specified. -/
theorem exists_attachment_band (d : ℕ) : ∃ ε>0, ε≤1 ∧
    (∀ {K r h w : ℝ}, 1≤K → 0<r → |h|≤ε → w≤ε → ∀ i : Bool,
      let t := portParameter K r h i
      (fun x : Ambient d => handleChart d (3/4) r (plane d t 0+x)) ''
          {x | x 0=0 ∧ ‖x‖≤w} =
        (fun v : PortPlane d => placedMap d 1 K r i (attachmentChart d (v,h))) '' closedBall 0 w) ∧
    ∀ (v : PortPlane d) (h : ℝ), ‖v‖≤ε → |h|≤ε →
      (attachmentChart d (v,h)∈range (innerRing d).map ↔ h≤0) ∧
      ∃ x : Geometry.RoundAnnulus.Source (d+2), ∃ y : Geometry.RoundBall.Source (d+2),
        ringOccurrence d x=coreOccurrence d y ∧ (markedRing d).map x=attachmentChart d (v,h) ∧
          ∀ L (hL : 0≤L), (Shoulder.core d hL).map y=attachmentChart d (v,h) := by
  obtain ⟨U,hU,h₀,hchart⟩ := attachment_neighborhood d
  let g := fun z : PortPlane d × ℝ => graphHeight (‖z.1‖^2)+z.2
  have hg : Continuous g := (graph_smooth.continuous.comp (continuous_fst.norm.pow 2)).add continuous_snd
  have hopen := hU.inter (isOpen_lt hg (continuous_const (y:= -(1:ℝ)/4)))
  have hz : (0,0)∈U∩{z | g z< -1/4} := ⟨h₀,by norm_num [g]⟩
  obtain ⟨b,hb,hinside⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
  let ε := min 1 (b/2)
  have hε : 0<ε := lt_min zero_lt_one (half_pos hb)
  have hε₁ : ε≤1 := min_le_left _ _
  have hεb : ε<b := (min_le_right _ _).trans_lt (half_lt_self hb)
  have hbox (v : PortPlane d) (h : ℝ) (hv : ‖v‖≤ε) (hh : |h|≤ε) :
      (v,h)∈U∩{z | g z< -1/4} := by
    apply hinside
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq] using max_lt (hv.trans_lt hεb) (hh.trans_lt hεb)
  refine ⟨ε,hε,hε₁,?_,fun v h hv hh => hchart (v,h) (hbox v h hv hh).1⟩
  intro K r h w hK hr hh hw i
  obtain ⟨ht,hi,he⟩ := port_parameter_spec hK hr ((le_abs_self h).trans (hh.trans hε₁)) i
  have heq := handle_slice_eq_attachment (d:=d) (L:=3/4) (K:=K) (w:=w) i ht hi
    (fun v hv => by rw [he]; exact (hbox v h (hv.trans hw) hh).2.le)
  rwa [he] at heq

end ExtendibilityPaper.SectionNine.HairpinJoin
