import ExtendibilityPaper.SectionNine.BridgeFramePorts
import ExtendibilityPaper.SectionNine.BridgeFrameAffinePorts

/-! Simultaneous straightening at two material port points. Distinct
source points may have exactly the same physical image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open BridgeFrame
variable {E X V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem affine_source_germ (g : X → E) (sg : ContDiff ℝ ∞ g) (c : X)
    (L : X ≃L[ℝ] E) (dg : HasFDerivAt g L.toContinuousLinearMap c)
    {U : Set X} (oU : IsOpen U) (hc : c∈U) :
    ∃ D : X ≃ₘ[ℝ] X, D c=c ∧ (∀ z∉U, D z=z) ∧
      ∀ᶠ z in 𝓝 c, g (D z)=g c+L (z-c) := by
  let A : X ≃ₘ[ℝ] E := {
    toFun := fun z => g c+L (z-c)
    invFun := fun y => c+L.symm (y-g c)
    left_inv := fun z => by simp
    right_inv := fun y => by simp
    contMDiff_toFun := (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff
    contMDiff_invFun := (contDiff_const.add (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff }
  have Ac : A c=g c := by change g c+L (c-c)=_; simp
  let G (z : X) := g (z+c)
  have dG : HasFDerivAt G L.toContinuousLinearMap 0 := by
    have h := (show HasFDerivAt g L.toContinuousLinearMap (0+c) by simpa using dg).comp 0
      ((hasFDerivAt_id (𝕜:=ℝ) (0:X)).add_const c)
    exact h.congr_fderiv (by ext; simp)
  obtain ⟨r,hr,H,_,_,aff,fixed,_⟩ := straighten_port (sg.comp (contDiff_id.add contDiff_const)) L dG
    (A.toHomeomorph.isOpenMap U oU) (by change g (0+c)∈A '' U; simpa [←Ac] using mem_image_of_mem A hc)
  let D := A.trans ((H 1).trans A.symm)
  have ev (z : X) : A (D z)=H 1 (A z) := A.apply_symm_apply _
  have localForm : ∀ᶠ z in 𝓝 c, H 1 (g z)=A z := by
    filter_upwards [ball_mem_nhds c hr] with z hz
    have hz' : z-c∈ball (0:X) r := by simpa [mem_ball,dist_eq_norm] using hz
    change H 1 (g z)=g c+L (z-c)
    simpa [G] using aff (z-c) hz'
  have Dc : D c=c := A.injective ((ev c).trans (by rw [Ac]; exact localForm.self_of_nhds))
  refine ⟨D,Dc,?_,?_⟩
  · intro z hz; apply A.injective
    exact (ev z).trans (fixed 1 _ (fun h => hz (A.injective.mem_set_image.mp h)))
  · have ct : Tendsto D (𝓝 c) (𝓝 c) := by
      simpa only [Dc] using (D.contMDiff.continuous.continuousAt (x:=c)).tendsto
    filter_upwards [ct.eventually localForm] with z hz
    exact (H 1).injective (hz.trans (ev z))

/-- Equal physical germs at the two attachment points have exactly the
same affine port data after a single change of material coordinates. It
preserves the chosen regularity domain and fixes both attachment points. -/
theorem common_affine_source_ports (g h : ℝ × V → E) (sg : ContDiff ℝ ∞ g)
    {U : Set (ℝ × V)} (oU : IsOpen U) (c₀ : (0:ℝ × V)∈U) (c₁ : ((1,0):ℝ × V)∈U)
    (S : Set (ℝ × V)) (oS : IsOpen S) (s₀ : (0:ℝ × V)∈S) (s₁ : ((1,0):ℝ × V)∈S)
    (d₀ : (fderiv ℝ g 0).IsInvertible) (d₁ : (fderiv ℝ g (1,0)).IsInvertible)
    (agree₀ : g=ᶠ[𝓝 0] h) (agree₁ : g=ᶠ[𝓝 (1,0)] h) :
    ∃ D : (ℝ × V) ≃ₘ[ℝ] (ℝ × V), D 0=0 ∧ D (1,0)=(1,0) ∧ D '' U=U ∧ (∀ z∉S, D z=z) ∧
      ∃ (P : AffinePorts (g ∘ D)) (Q : AffinePorts (h ∘ D)),
        P.first=Q.first ∧ P.last=Q.last ∧ P.radius=Q.radius := by
  let b : ℝ × V := (1,0)
  let U₀ := (U ∩ S) ∩ {z : ℝ × V | z.1<1/3}
  let U₁ := (U ∩ S) ∩ {z : ℝ × V | 2/3<z.1}
  obtain ⟨L,eL⟩ := d₀
  obtain ⟨R,eR⟩ := d₁
  obtain ⟨F,F₀,Ffix,Floc⟩ := affine_source_germ g sg 0 L (eL ▸ (sg.differentiable (by simp) 0).hasFDerivAt)
    ((oU.inter oS).inter (isOpen_lt continuous_fst continuous_const)) (show (0:ℝ × V)∈U₀ from ⟨⟨c₀,s₀⟩,by norm_num⟩)
  obtain ⟨G,G₁,Gfix,Gloc⟩ := affine_source_germ g sg b R (eR ▸ (sg.differentiable (by simp) b).hasFDerivAt)
    ((oU.inter oS).inter (isOpen_lt continuous_const continuous_fst)) (show b∈U₁ from ⟨⟨c₁,s₁⟩,by norm_num [b]⟩)
  have near : (G : ℝ × V → ℝ × V)=ᶠ[𝓝 0] id := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show (0:ℝ × V)∈{z | z.1<(2/3:ℝ)} from by norm_num)] with z hz
    exact Gfix _ (fun h => (show z.1<2/3 from hz).not_gt h.2)
  have far : (F : ℝ × V → ℝ × V)=ᶠ[𝓝 b] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show b∈{z : ℝ × V | (1/3:ℝ)<z.1} from by norm_num [b])] with z hz
    exact Ffix _ (fun h => (show 1/3<z.1 from hz).not_gt h.2)
  let D := G.trans F
  have D₀ : D 0=0 := by change F (G 0)=_; rw [near.self_of_nhds]; exact F₀
  have D₁ : D b=b := by change F (G b)=_; rw [G₁]; exact far.self_of_nhds
  have tend {c : ℝ × V} (hc : D c=c) : Tendsto D (𝓝 c) (𝓝 c) :=
    by simpa only [hc] using (D.contMDiff.continuous.continuousAt (x:=c)).tendsto
  have tf : Tendsto G (𝓝 b) (𝓝 b) := by
    simpa only [G₁] using (G.contMDiff.continuous.continuousAt (x:=b)).tendsto
  have left : ∀ᶠ z in 𝓝 (0:ℝ × V),
      (g (D z)=g (D 0)+L z) ∧ (h (D z)=h (D 0)+L z) := by
    filter_upwards [near,Floc,(tend D₀).eventually agree₀] with z hz hl he
    have eq : g (D z)=g 0+L z := by change g (F (G z))=_; rw [hz]; simpa using hl
    rw [D₀,←he,←agree₀.self_of_nhds]; exact ⟨eq,eq⟩
  have right : ∀ᶠ z in 𝓝 b,
      (g (D z)=g (D b)+R (z-b)) ∧ (h (D z)=h (D b)+R (z-b)) := by
    filter_upwards [tf.eventually far,Gloc,(tend D₁).eventually agree₁] with z hz hl he
    have eq : g (D z)=g b+R (z-b) := by change g (F (G z))=_; rw [hz]; exact hl
    rw [D₁,←he,←agree₁.self_of_nhds]; exact ⟨eq,eq⟩
  obtain ⟨r,hr,inL⟩ := Metric.mem_nhds_iff.mp left
  obtain ⟨s,hs,inR⟩ := Metric.mem_nhds_iff.mp right
  have DU : D '' U=U := by
    apply image_eq_of_fixed_exterior (Subset.rfl (s:=U)) D
    intro z hz; change F (G z)=_; rw [Gfix _ (fun h => hz h.1.1),Ffix _ (fun h => hz h.1.1)]
  have keep (z) (hz : z∉S) : D z=z := by
    change F (G z)=_; rw [Gfix _ (fun h => hz h.1.2),Ffix _ (fun h => hz h.1.2)]
  exact ⟨D,D₀,D₁,DU,keep,
    ⟨min r s,lt_min hr hs,L,R,fun _ hz => (inL (ball_subset_ball (min_le_left ..) hz)).1,
      fun _ hz => (inR (ball_subset_ball (min_le_right ..) hz)).1⟩,
    ⟨min r s,lt_min hr hs,L,R,fun _ hz => (inL (ball_subset_ball (min_le_left ..) hz)).2,
      fun _ hz => (inR (ball_subset_ball (min_le_right ..) hz)).2⟩,rfl,rfl,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
