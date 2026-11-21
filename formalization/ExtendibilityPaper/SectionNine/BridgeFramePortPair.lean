import ExtendibilityPaper.SectionNine.BridgeFrameAlignedPorts
import ExtendibilityPaper.SectionNine.BridgeFrameNormalizePorts

/-! Common affine attaching data for two tubes whose curved germs have
been aligned. The same ambient normalization is applied to both caps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem common_affine_ports {g h : ℝ × V → E} (P : AffinePorts h)
    (h0 : g=ᶠ[𝓝 0] h) (h1 : g=ᶠ[𝓝 ((1,0):ℝ × V)] h) :
    ∃ (A : AffinePorts g) (B : AffinePorts h), A.radius=B.radius ∧ A.first=B.first ∧ A.last=B.last := by
  obtain ⟨u,hu,hU⟩ := Metric.mem_nhds_iff.mp h0
  obtain ⟨v,hv,hV⟩ := Metric.mem_nhds_iff.mp h1
  let r := min P.radius (min u v)
  have hr : 0<r := lt_min P.positive (lt_min hu hv)
  have hP : r≤P.radius := min_le_left .. 
  have hu' : r≤u := (min_le_right ..).trans (min_le_left ..)
  have hv' : r≤v := (min_le_right ..).trans (min_le_right ..)
  let B : AffinePorts h := ⟨r,hr,P.first,P.last,fun z hz => P.left _ (ball_subset_ball hP hz),
    fun z hz => P.right _ (ball_subset_ball hP hz)⟩
  let A : AffinePorts g := ⟨r,hr,P.first,P.last,
    fun z hz => (hU (ball_subset_ball hu' hz)).trans ((P.left _ (ball_subset_ball hP hz)).trans
      (congrArg (fun x : E => x+P.first z) h0.eq_of_nhds.symm)),
    fun z hz => (hV (ball_subset_ball hv' hz)).trans ((P.right _ (ball_subset_ball hP hz)).trans
      (congrArg (fun x : E => x+P.last (z-(1,0))) h1.eq_of_nhds.symm))⟩
  exact ⟨A,B,rfl,rfl,rfl⟩

/-- Two aligned smooth endpoint germs become the *same* pair of affine
port frames, with one common certified radius on both whole tubes. -/
theorem make_common_ports {g h : ℝ × V → E} (hh : ContDiff ℝ ∞ h)
    (h₀ : (materialFrame h 0).IsInvertible) (h₁ : (materialFrame h 1).IsInvertible)
    (left : g=ᶠ[𝓝 0] h) (right : g=ᶠ[𝓝 ((1,0):ℝ × V)] h)
    {F D : Set E} (hdis : Disjoint F D) (hp : h 0∈interior F) (hq : h (1,0)∈interior D) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t, H t '' F=F ∧ H t '' D=D) ∧
      ∃ (A : AffinePorts (H 1 ∘ g)) (B : AffinePorts (H 1 ∘ h)),
        A.radius=B.radius ∧ A.first=B.first ∧ A.last=B.last := by
  obtain ⟨H,hH,hH₀,hF,⟨P⟩⟩ := normalize_tube_ports hh h₀ h₁ (hdis.mono_left interior_subset)
    (hdis.symm.mono_left interior_subset) hp hq
  exact ⟨H,hH,hH₀,hF,common_affine_ports P (left.fun_comp (H 1)) (right.fun_comp (H 1))⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
