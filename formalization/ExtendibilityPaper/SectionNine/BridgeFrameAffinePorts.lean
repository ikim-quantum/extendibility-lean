import ExtendibilityPaper.SectionNine.BridgeFrameCapTransport

/-! Collar size, exact material tracking, and the affine shear band are
derived from equality of the two port charts on small Euclidean balls. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure AffinePorts (g : ℝ × V → E) where
  radius : ℝ
  positive : 0<radius
  first : (ℝ × V) ≃L[ℝ] E
  last : (ℝ × V) ≃L[ℝ] E
  left : ∀ z∈ball 0 radius, g z=g 0+first z
  right : ∀ z∈ball (1,0) radius, g z=g (1,0)+last (z-(1,0))

namespace AffinePorts
variable {g : ℝ × V → E} (P : AffinePorts g)
def width := min (P.radius/2) (1/6)
omit [CompleteSpace E] in
theorem width_pos : 0<P.width := lt_min (half_pos P.positive) (by norm_num)
omit [CompleteSpace E] in
theorem width_lt : P.width<P.radius := (min_le_left _ _).trans_lt (half_lt_self P.positive)
omit [CompleteSpace E] in
theorem width_small : P.width≤1/6 := min_le_right _ _

omit [CompleteSpace E] in
private theorem port_mem {s c : ℝ} {y : V} (hs : |s-c|≤P.width) (hy : ‖y‖<P.radius) :
    (s,y)∈ball (c,0) P.radius := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_zero_right]
  exact ⟨hs.trans_lt P.width_lt,hy⟩

omit [CompleteSpace E] in
private theorem near_affine (s : ℝ) (hs : s∈Icc (0:ℝ) P.width) :
    g=ᶠ[𝓝 (s,0)] fun z => g 0+P.first (z-((0:ℝ),(0:V))) := by
  have hm := P.port_mem (s:=s) (c:=0) (y:=(0:V)) (by simpa [abs_of_nonneg hs.1] using hs.2)
    (by simpa using P.positive)
  filter_upwards [isOpen_ball.mem_nhds hm] with z hz
  change g z=g 0+P.first (z-0)
  simpa using P.left z hz

omit [CompleteSpace E] in
private theorem far_affine (s : ℝ) (hs : s∈Icc (1-P.width) 1) :
    g=ᶠ[𝓝 (s,0)] fun z => g (1,0)+P.last (z-(1,0)) := by
  have hm := P.port_mem (s:=s) (c:=1) (y:=(0:V)) (by rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1])
    (by simpa using P.positive)
  filter_upwards [isOpen_ball.mem_nhds hm] with z hz using P.right z hz

omit [CompleteSpace E] in
theorem first_frame (s : ℝ) (hs : s∈Icc (0:ℝ) P.width) :
    materialFrame g s=P.first.toContinuousLinearMap :=
  affine_chart_frame _ _ _ _ (P.near_affine _ hs)

omit [CompleteSpace E] in
theorem last_frame (s : ℝ) (hs : s∈Icc (1-P.width) 1) :
    materialFrame g s=P.last.toContinuousLinearMap :=
  affine_chart_frame _ _ _ _ (P.far_affine _ hs)

theorem near_motion (hg : ContDiff ℝ ∞ g) (t s : ℝ) (hs : s∈Icc (0:ℝ) P.width)
    (y : V) (hy : ‖y‖<P.radius) : straightenMaterial g t (s,y)=g 0+P.first (s,y) := by
  have hcoord : g (s,y)=g 0+P.first ((s,y)-((0:ℝ),(0:V))) := by
    simpa using P.left _ (P.port_mem (s:=s) (c:=0) (by simpa [abs_of_nonneg hs.1] using hs.2) hy)
  have h₀ := P.first_frame 0 ⟨le_rfl,P.width_pos.le⟩
  rw [straightenMaterial_on_attachment (affine_chart_jet (g 0) P.first.toContinuousLinearMap 0 s y (P.near_affine s hs) hcoord),
    straightTube_left_interval _ _ (smooth_materialFrame hg) (by linarith [P.width_small]) hs
      (fun u hu => (P.first_frame u hu).trans h₀.symm),h₀]
  rfl

theorem far_motion (hg : ContDiff ℝ ∞ g) (t s : ℝ) (hs : s∈Icc (1-P.width) 1)
    (y : V) (hy : ‖y‖<P.radius) : straightenMaterial g t (s,y)=
      integratedCore (materialFrame g) (g (0,0)) t 1 + materialFrame g (endTime t)
        (P.last.symm (g (s,y)-g (1,0))) := by
  have he := P.right _ (P.port_mem (s:=s) (c:=1) (by rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1]) hy)
  have h₁ := P.last_frame 1 ⟨by linarith [P.width_pos],le_rfl⟩
  rw [straightenMaterial_on_attachment (affine_chart_jet (g (1,0)) P.last.toContinuousLinearMap 1 s y (P.far_affine s hs) he),
    straightTube_right_interval _ _ (smooth_materialFrame hg) (by linarith [P.width_small]) hs
      (fun u hu => (P.last_frame u hu).trans h₁.symm),he]
  simp
end AffinePorts
end ExtendibilityPaper.SectionNine.BridgeFrame
