import ExtendibilityPaper.SectionNine.BridgeCapAttachingDisk
import ExtendibilityPaper.SectionNine.BridgeCapParametrizedPlacement

/-! Prescribed material coordinates for a round face in the boundary of a filled end. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m

/-- Place every point of a material disk with an open attaching chart, keeping
the same angular map on the entire outer collar of the filled end. -/
theorem place_charted_cap_face (e : OpenPartialHomeomorph S E) (all : e.target = univ)
    (se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source) (si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target)
    (u : OpenPartialHomeomorph E E)
    (su : ContDiffOn ℝ ∞ u u.source) (sv : ContDiffOn ℝ ∞ u.symm u.target)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (inside : closedBall 0 r ⊆ u.source) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {b : ℝ}, 3/4 ≤ b → A (b • n.val) = b • (φ n : Ambient (m+1))) ∧
      ∀ x ∈ closedBall 0 r, φ (e.symm (u x)) = e.symm (q • O x) := by
  obtain ⟨O,K,H,cK,sH,start,fix,place⟩ := place_parametrized_chart_disk u su sv hr hq inside
  obtain ⟨A,φ,normA,core,collar,action⟩ := lift_cap_chart_motion e all se si H sH start cK fix
  refine ⟨O,A,φ,normA,core,collar,?_⟩
  intro x hx
  have target : u x ∈ e.target := all ▸ mem_univ _
  rw [action _ (e.map_target target),e.right_inv target,place x hx]

/-- Every proper concentric subdisk of an arbitrary closed attaching disk
admits exact parametrized placement across the collar of its filled end.
The chart target radius is two, the radius of the closed hemisphere. -/
theorem place_attaching_subface (f : RoundBall.Source m → S)
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    {r : ℝ} (hr : 0 < r) (small : r < 1) :
    ∃ (pole : S) (O : E ≃ₗᵢ[ℝ] E) (A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
      (φ : SphereMark (m+1)), (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {b : ℝ}, 3/4 ≤ b → A (b • n.val) = b • (φ n : Ambient (m+1))) ∧
      ∀ x : RoundBall.Source m, ‖x.val‖ ≤ r →
        φ (f x) = (chartAt E pole).symm ((2 / r) • O x.val) := by
  obtain ⟨e,D,⟨pole,chart⟩,all,inside,se,si,coord⟩ := attaching_disk_chart f smooth inj regular
  obtain ⟨O,A,φ,normA,core,collar,place⟩ := place_charted_cap_face e all se si D.interiorChart
    D.contDiffOn_interiorChart D.contDiffOn_interiorChart_symm hr (div_pos (by norm_num : (0:ℝ)<2) hr)
    (D.closedBall_subset_interiorChart_source small)
  refine ⟨pole,O,A,φ,normA,core,collar,?_⟩
  intro x hx
  have h := place x.val (mem_closedBall_zero_iff.mpr hx)
  rw [D.interiorChart_apply,D.ambientMap_coe,coord,e.left_inv (inside ⟨x,rfl⟩)] at h
  simpa only [←chart] using h

end ExtendibilityPaper.SectionNine.BridgeSpine
