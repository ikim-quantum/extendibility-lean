import ExtendibilityPaper.SectionNine.BridgeFrameMatchPort
import ExtendibilityPaper.SectionNine.BridgeFramePorts

/-! Match a physical attachment germ given only its actual material map
and invertible derivative. A global coordinate diffeomorphism representing
its germ is constructed by supported affine straightening. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E X V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem global_representative_of_germ {g : X → E} (hg : ContDiff ℝ ∞ g) (hz : g 0=0)
    (A : X ≃L[ℝ] E) (hd : HasFDerivAt g A.toContinuousLinearMap 0) :
    ∃ e : X ≃ₘ[ℝ] E, e=ᶠ[𝓝 0] g ∧ e 0=0 ∧
      HasFDerivAt e.symm A.symm.toContinuousLinearMap 0 := by
  obtain ⟨r,hr,H,_,_,h₁,_,_⟩ := straighten_port hg A hd isOpen_univ (mem_univ _)
  let e := A.toDiffeomorph.trans (H 1).symm
  have he : (e : X → E)=ᶠ[𝓝 0] g := by
    filter_upwards [ball_mem_nhds (0:X) hr] with x hx
    change (H 1).symm (A x)=g x
    have h := h₁ x hx
    rw [hz,zero_add] at h
    rw [←h,(H 1).symm_apply_apply]
  have he₀ := he.eq_of_nhds.trans hz
  have he₀' : e.symm 0=0 := e.injective ((e.apply_symm_apply _).trans he₀.symm)
  have hin : HasFDerivAt e A.toContinuousLinearMap (e.symm 0) := by
    rw [he₀']; exact hd.congr_of_eventuallyEq he
  exact ⟨e,he,he₀,e.toHomeomorph.toOpenPartialHomeomorph.hasFDerivAt_symm (by trivial) hin⟩

/-- The entire marked collar may use a nonlinear physical chart. The
determinant tested is the relative determinant of its actual tangent frame. -/
theorem match_raw_affine_port {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (hz : g 0=0)
    (L : (ℝ × V) ≃L[ℝ] E) (hd : HasFDerivAt g L.toContinuousLinearMap 0)
    (B : E ≃L[ℝ] (ℝ × V)) {S O : Set E} (hO : IsOpen O) (h₀ : (0:E)∈O)
    (hcap : ∀ᶠ x in 𝓝 (0:E), x∈S ↔ (B x).1≤0)
    (hport : ∀ᶠ z in 𝓝 (0:ℝ × V), g z∈S ↔ z.1≤0)
    (hdet : 0<LinearMap.det (L.symm.trans B.symm).toLinearMap) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t∈Icc (0:ℝ) 1, A t '' S=S) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉O, A t x=x) ∧
      ∀ z∈closedBall 0 r, A 1 (g z)=B.symm z := by
  obtain ⟨e,he,he₀,hi⟩ := global_representative_of_germ hg hz L hd
  have hD : HasFDerivAt (B.symm ∘ e.symm) (L.symm.trans B.symm).toContinuousLinearMap 0 :=
    B.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hi
  have hport' : ∀ᶠ z in 𝓝 (0:ℝ × V), e z∈S ↔ z.1≤0 := by
    filter_upwards [he,hport] with x hx h using hx ▸ h
  obtain ⟨r,hr,A,hA,hA₀,hAS,hfix,hend⟩ := match_oriented_port e B he₀ S O hO h₀ hcap hport'
    (by rw [hD.fderiv]; exact hdet)
  obtain ⟨u,hu,hnear⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min r (u/2),lt_min hr (half_pos hu),A,hA,hA₀,hAS,hfix,?_⟩
  intro z hz
  rw [←hnear (closedBall_subset_ball ((min_le_right r (u/2)).trans_lt (half_lt_self hu)) hz)]
  exact hend _ (closedBall_subset_closedBall (min_le_left ..) hz)

end ExtendibilityPaper.SectionNine.BridgeFrame
