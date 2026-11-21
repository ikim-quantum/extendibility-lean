import ExtendibilityPaper.SectionNine.BridgeFrameShaveAnnulus
import ExtendibilityPaper.SectionNine.BridgeFrameOneSidedLevel

/-! Shorten an arbitrary marked endpoint annulus to an actual prescribed
small level of a transverse boundary-depth coordinate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N}

private theorem shave_to_graph (A : MarkedAnnularEnd f) (H : Ambient d → ℝ)
    (sm : ContDiff ℝ ∞ H) (hH : ∀ n : RoundBall.Boundary d, 0<H n.val ∧ H n.val<1) :
    ∃ (cut : ℝ) (B : ℝ → MarkedAnnularEnd f), cut<1 ∧
      (∀ t, (B t).outer=A.outer) ∧ (∀ z, (B 0).mark z=A.mark z) ∧
      (∀ t z, cut≤z.2.val → (B t).mark z=A.mark z) ∧
      (∀ t, (B t).source⊆A.source) ∧
      Continuous (fun z : ℝ × RoundAnnulus.Source d => (B z.1).mark z.2) ∧
      range (B 1).mark=A.mark '' {z | 1-z.2.val≤H z.1.val} ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × RoundAnnulus.Source d => (B z.1).annulus.map z.2) := by
  let S := sphere (0:Ambient d) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have ne : S.Nonempty := ⟨_,(RoundBall.boundaryBasepoint d).property⟩
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn ne sm.continuous.continuousOn
  have hx0 := (hH ⟨x,hx⟩).1
  let O := {z : Ambient d | H x/2<H z ∧ H z<1}
  have hO : IsOpen O := (isOpen_lt continuous_const sm.continuous).inter (isOpen_lt sm.continuous continuous_const)
  have sub : S⊆O := fun z hz => ⟨(half_lt_self hx0).trans_le (isMinOn_iff.mp hmin z hz),(hH ⟨z,hz⟩).2⟩
  obtain ⟨e,he,heO⟩ := hS.exists_cthickening_subset_open hO sub
  let K := cthickening e S
  have near : S⊆interior K := (self_subset_thickening he S).trans (interior_maximal (thickening_subset_cthickening e S) isOpen_thickening)
  obtain ⟨χ,one,out,unit⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,Ambient d) (n:=⊤) hS.isClosed near
  let h (z : Ambient d) := χ z*(1-H z)
  have bounds (z : Ambient d) : 0≤h z ∧ h z≤1-H x/2 := by
    by_cases zK : z∈K
    · have v := heO zK
      exact ⟨mul_nonneg (unit z).1 (sub_nonneg.mpr v.2.le),
        (mul_le_of_le_one_left (sub_nonneg.mpr v.2.le) (unit z).2).trans (sub_le_sub_left v.1.le 1)⟩
    · have bs := (hH ⟨x,hx⟩).2; simp only [h,out z zK,zero_mul]; constructor <;> linarith
  let cut := 1-H x/4
  have cut1 : cut<1 := by unfold cut; linarith
  obtain ⟨D⟩ := shave_annular_coordinates_below h (χ.contMDiff.contDiff.mul (contDiff_const.sub sm))
    K (hS.cthickening) (fun z hz => by simp [h,out z hz])
    (by unfold cut; linarith : 1-H x/2<cut) cut1.le bounds
  refine ⟨cut,D.endAt A,cut1,fun _ => rfl,fun z => congrArg A.mark (D.start z),
    fun t z hz => D.protected_collar _ t z hz,
    fun t _ ⟨z,hh⟩ => ⟨D.map t z,hh⟩,A.mark.continuous.comp D.smooth.continuous,?_,A.annulus.map.contMDiff.comp D.smooth⟩
  change range (A.mark ∘ D.map 1)=_
  rw [range_comp,D.occupied]
  apply congrArg (A.mark '' ·)
  ext z
  change Real.smoothTransition 1 * (χ z.1.val*(1-H z.1.val))≤z.2.val ↔ _
  rw [Real.smoothTransition.one,one.self_of_nhdsSet _ z.1.property,one_mul,one_mul]
  change _ ↔ 1-z.2.val≤H z.1.val
  constructor <;> intro h' <;> linarith

theorem shorten_to_collar_level (A : MarkedAnnularEnd f) (D : Ambient d × ℝ → ℝ) (sm : ContDiff ℝ ∞ D)
    (wall : ∀ n : RoundBall.Boundary d, D (n.val,0)=0)
    (transverse : ∀ n : RoundBall.Boundary d, 0<fderiv ℝ D (n.val,0) (0,1)) :
    ∃ w h₀ : ℝ, 0<w ∧ w<1 ∧ 0<h₀ ∧ ∀ h, 0<h → h<h₀ →
      ∃ (cut : ℝ) (B : ℝ → MarkedAnnularEnd f), cut<1 ∧
        (∀ t, (B t).outer=A.outer) ∧ (∀ z, (B 0).mark z=A.mark z) ∧
        (∀ t z, cut≤z.2.val → (B t).mark z=A.mark z) ∧
        range (B 1).mark=A.mark '' {z | 1-z.2.val≤w ∧ D (z.1.val,1-z.2.val)≤h} ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × RoundAnnulus.Source d => (B z.1).annulus.map z.2) := by
  obtain ⟨w,h₀,hw,hw₁,hh₀,level⟩ := collar_depth_level_graph D sm (isCompact_sphere (0 : Ambient d) 1)
    ⟨_,(RoundBall.boundaryBasepoint d).property⟩ (fun x hx => wall ⟨x,hx⟩) (fun x hx => transverse ⟨x,hx⟩) zero_lt_one
  refine ⟨w,h₀,hw,hw₁,hh₀,fun h hh small => ?_⟩
  obtain ⟨H,sH,spec⟩ := level h hh small
  obtain ⟨cut,B,hcut,fill,start,fix,_,_,occ,sB⟩ := shave_to_graph A H sH (fun n =>
    ⟨(spec _ n.property).1, (spec _ n.property).2.1.trans hw₁⟩)
  refine ⟨cut,B,hcut,fill,start,fix,occ.trans ?_,sB⟩
  apply congrArg (A.mark '' ·)
  ext z
  have hz : 0≤1-z.2.val := sub_nonneg.mpr z.2.property.2
  obtain ⟨_,ltw,_,iff⟩ := spec _ z.1.property
  change 1-z.2.val≤H z.1.val ↔ 1-z.2.val≤w ∧ D (z.1.val,1-z.2.val)≤h
  exact ⟨fun le => ⟨le.trans ltw.le,(iff _ ⟨hz,le.trans ltw.le⟩).mpr le⟩,fun ⟨le,hit⟩ => (iff _ ⟨hz,le⟩).mp hit⟩

theorem shorten_to_one_sided_level_in_source (A : MarkedAnnularEnd f) (D : Ambient d × ℝ → ℝ) {O : Set (Ambient d)} (ho : IsOpen O) (inO : sphere 0 1⊆O)
    {w : ℝ} (hw : 0<w) (hw₁ : w≤1)
    (ct : ContinuousOn D (sphere 0 1 ×ˢ Icc 0 w)) (sm : ContDiffOn ℝ ∞ D (O ×ˢ Ioo 0 w))
    (wall : ∀ n : RoundBall.Boundary d, D (n.val,0)=0)
    (transverse : ∀ n : RoundBall.Boundary d, ∀ s∈Ioo 0 w, 0<fderiv ℝ D (n.val,s) (0,1)) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h, 0<h → h<h₀ →
      ∃ (cut : ℝ) (B : ℝ → MarkedAnnularEnd f), cut<1 ∧
        (∀ t, (B t).outer=A.outer) ∧ (∀ z, (B 0).mark z=A.mark z) ∧
        (∀ t z, cut≤z.2.val → (B t).mark z=A.mark z) ∧
        (∀ t, (B t).source⊆A.source) ∧
      Continuous (fun z : ℝ × RoundAnnulus.Source d => (B z.1).mark z.2) ∧
      range (B 1).mark=A.mark '' {z | 1-z.2.val≤w ∧ D (z.1.val,1-z.2.val)≤h} ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × RoundAnnulus.Source d => (B z.1).annulus.map z.2) := by
  obtain ⟨h₀,hh₀,level⟩ := one_sided_collar_level_graph (isCompact_sphere (0 : Ambient d) 1)
    ⟨_,(RoundBall.boundaryBasepoint d).property⟩ ho inO hw D ct sm (fun x hx => wall ⟨x,hx⟩)
    (fun x hx => transverse ⟨x,hx⟩)
  refine ⟨h₀,hh₀,fun h hh small => ?_⟩
  obtain ⟨H,sH,spec⟩ := level h hh small
  obtain ⟨cut,B,hcut,fill,start,fix,inSrc,ctMark,occ,sB⟩ := shave_to_graph A H sH (fun n =>
    ⟨(spec _ n.property).1, (spec _ n.property).2.1.trans_le hw₁⟩)
  refine ⟨cut,B,hcut,fill,start,fix,inSrc,ctMark,occ.trans ?_,sB⟩
  apply congrArg (A.mark '' ·)
  ext z
  have hz : 0≤1-z.2.val := sub_nonneg.mpr z.2.property.2
  obtain ⟨_,ltw,_,iff⟩ := spec _ z.1.property
  change 1-z.2.val≤H z.1.val ↔ 1-z.2.val≤w ∧ D (z.1.val,1-z.2.val)≤h
  exact ⟨fun le => ⟨le.trans ltw.le,(iff _ ⟨hz,le.trans ltw.le⟩).mpr le⟩,fun ⟨le,hit⟩ => (iff _ ⟨hz,le⟩).mp hit⟩

theorem shorten_to_one_sided_level (A : MarkedAnnularEnd f) (D : Ambient d × ℝ → ℝ) {O : Set (Ambient d)} (ho : IsOpen O) (inO : sphere 0 1⊆O)
    {w : ℝ} (hw : 0<w) (hw₁ : w≤1)
    (ct : ContinuousOn D (sphere 0 1 ×ˢ Icc 0 w)) (sm : ContDiffOn ℝ ∞ D (O ×ˢ Ioo 0 w))
    (wall : ∀ n : RoundBall.Boundary d, D (n.val,0)=0)
    (transverse : ∀ n : RoundBall.Boundary d, ∀ s∈Ioo 0 w, 0<fderiv ℝ D (n.val,s) (0,1)) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h, 0<h → h<h₀ →
      ∃ (cut : ℝ) (B : ℝ → MarkedAnnularEnd f), cut<1 ∧
        (∀ t, (B t).outer=A.outer) ∧ (∀ z, (B 0).mark z=A.mark z) ∧
        (∀ t z, cut≤z.2.val → (B t).mark z=A.mark z) ∧
        range (B 1).mark=A.mark '' {z | 1-z.2.val≤w ∧ D (z.1.val,1-z.2.val)≤h} ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × RoundAnnulus.Source d => (B z.1).annulus.map z.2) := by
  obtain ⟨a,ha,form⟩ := shorten_to_one_sided_level_in_source A D ho inO hw hw₁ ct sm wall transverse
  refine ⟨a,ha,fun h hh small => ?_⟩
  obtain ⟨cut,B,ltc,fill,start,fix,_,_,occ,sB⟩ := form h hh small
  exact ⟨cut,B,ltc,fill,start,fix,occ,sB⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.shorten_to_collar_level
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.shorten_to_one_sided_level
