import ExtendibilityPaper.SectionNine.BridgeCapTubeFacesCollar

/-! Open hemisphere charts of the unit sphere.

The open hemisphere around a pole `q` is the part of the stereographic
chart at `q` over the open ball of radius `capRadius 0`. Composing with
the inverse of the standard diffeomorphism of the whole space onto that
ball gives an open chart from the hemisphere onto all of `E`. The chart
and its inverse are smooth on the hemisphere and on `E`.

The charts of two opposite poles have disjoint sources. For `0 < a < 1`
the standard cap of height `a` around `q` lies in the hemisphere of `q`,
and the chart sends it onto a centered closed ball. A motion of `E` with
compact support therefore transfers to the sphere through each chart, and
the two transferred motions have disjoint supports. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

theorem capRadius_zero_pos : 0 < capRadius 0 :=
  capRadius_pos (by norm_num) (by norm_num)

/-- The chart of the open hemisphere around `q` onto all of `E`. -/
def hemisphereChart (q : Sph) : OpenPartialHomeomorph Sph E :=
  (chartAt E q).trans (OpenPartialHomeomorph.univBall (0:E) (capRadius 0)).symm

theorem hemisphereChart_apply (q : Sph) (n : Sph) :
    hemisphereChart q n=
      (OpenPartialHomeomorph.univBall (0:E) (capRadius 0)).symm (chartAt E q n) := rfl

theorem hemisphereChart_symm_apply (q : Sph) (y : E) :
    (hemisphereChart q).symm y=
      (chartAt E q).symm (OpenPartialHomeomorph.univBall (0:E) (capRadius 0) y) := rfl

private theorem hemisphereChart_source_eq (q : Sph) :
    (hemisphereChart q).source=
      (chartAt E q).source ∩ chartAt E q ⁻¹' ball 0 (capRadius 0) := by
  unfold hemisphereChart
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.univBall_target 0 capRadius_zero_pos]

/-- The source of the chart is exactly the open hemisphere. -/
theorem hemisphereChart_source (q : Sph) :
    (hemisphereChart q).source={n : Sph | 0 < ⟪q.val,n.val⟫_ℝ} := by
  rw [hemisphereChart_source_eq]
  ext n
  constructor
  · rintro ⟨src,hn⟩
    change 0 < ⟪q.val,n.val⟫_ℝ
    rw [height_eq q src]
    exact (height_lt (a := 0) (by norm_num) (by norm_num) (norm_nonneg _)).mp
      (mem_ball_zero_iff.mp hn)
  · intro h
    change 0 < ⟪q.val,n.val⟫_ℝ at h
    have src := mem_chart_source q (show (-1:ℝ) < ⟪q.val,n.val⟫_ℝ by linarith)
    refine ⟨src,mem_ball_zero_iff.mpr ?_⟩
    rw [height_eq q src] at h
    exact (height_lt (a := 0) (by norm_num) (by norm_num) (norm_nonneg _)).mpr h

theorem mem_hemisphereChart_source (q : Sph) {n : Sph} :
    n∈(hemisphereChart q).source ↔ 0 < ⟪q.val,n.val⟫_ℝ := by
  rw [hemisphereChart_source]
  rfl

/-- The chart is onto all of `E`. -/
theorem hemisphereChart_target (q : Sph) : (hemisphereChart q).target=univ := by
  unfold hemisphereChart
  rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.univBall_source,chart_target,preimage_univ,inter_univ]

/-- The chart is smooth on the open hemisphere. -/
theorem contMDiffOn_hemisphereChart (q : Sph) :
    ContMDiffOn (𝓡 m) (𝓡 m) ∞ (hemisphereChart q) (hemisphereChart q).source := by
  have se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (chartAt E q) (chartAt E q).source := contMDiffOn_chart
  have sb : ContMDiffOn (𝓡 m) (𝓡 m) ∞
      (OpenPartialHomeomorph.univBall (0:E) (capRadius 0)).symm (ball 0 (capRadius 0)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  rw [hemisphereChart_source_eq]
  exact sb.comp (se.mono inter_subset_left) inter_subset_right

/-- The inverse chart is smooth on all of `E`. -/
theorem contMDiff_hemisphereChart_symm (q : Sph) :
    ContMDiff (𝓡 m) (𝓡 m) ∞ (hemisphereChart q).symm := by
  have whole : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (chartAt E q).symm (chartAt E q).target :=
    contMDiffOn_chart_symm
  rw [chart_target] at whole
  exact (contMDiffOn_univ.mp whole).comp
    (OpenPartialHomeomorph.contDiff_univBall (c := (0:E)) (r := capRadius 0)).contMDiff

theorem contMDiffOn_hemisphereChart_symm (q : Sph) :
    ContMDiffOn (𝓡 m) (𝓡 m) ∞ (hemisphereChart q).symm (hemisphereChart q).target :=
  (contMDiff_hemisphereChart_symm q).contMDiffOn

/-- The inverse chart is smooth as a map into the ambient space. -/
theorem contDiff_hemisphereChart_symm_val (q : Sph) :
    ContDiff ℝ ∞ (fun y : E => ((hemisphereChart q).symm y).val) :=
  contMDiff_iff_contDiff.mp
    ((RoundBall.contMDiff_boundary_coe (m+1)).comp (contMDiff_hemisphereChart_symm q))

/-- The hemispheres of two opposite poles are disjoint. -/
theorem hemisphereChart_source_disjoint (q : Sph) :
    Disjoint (hemisphereChart q).source (hemisphereChart (-q)).source := by
  rw [disjoint_left]
  intro n hn hn'
  rw [mem_hemisphereChart_source] at hn hn'
  change 0 < ⟪-q.val,n.val⟫_ℝ at hn'
  rw [inner_neg_left] at hn'
  linarith

/-- The hemispheres of the two face poles are disjoint. -/
theorem facePole_hemisphereChart_source_disjoint (pole : Sph) :
    Disjoint (hemisphereChart (facePole pole false)).source
      (hemisphereChart (facePole pole true)).source :=
  hemisphereChart_source_disjoint pole

/-- A standard cap of positive height lies in the hemisphere of its pole. -/
theorem stdCap_image_subset_hemisphereChart_source (q : Sph) {a : ℝ} (ha : 0 < a) (hi : a < 1) :
    stdCap q a '' closedBall 0 1 ⊆ (hemisphereChart q).source := by
  rw [stdCap_image q (by linarith) hi,hemisphereChart_source]
  intro n hn
  exact ha.trans_le hn

/-- The standard cap parametrization in the hemisphere chart. -/
theorem hemisphereChart_stdCap (q : Sph) (a : ℝ) (x : E) :
    hemisphereChart q (stdCap q a x)=
      (OpenPartialHomeomorph.univBall (0:E) (capRadius 0)).symm (capRadius a • x) := by
  rw [hemisphereChart_apply]
  unfold stdCap
  rw [(chartAt E q).right_inv (by rw [chart_target]; exact mem_univ _)]

/-- Radius of the standard cap of height `a` in the hemisphere chart. -/
def hemisphereCapRadius (a : ℝ) : ℝ := capRadius a/√(capRadius 0^2-capRadius a^2)

private theorem capRadius_lt_zero {a : ℝ} (ha : 0 < a) (hi : a < 1) :
    capRadius a < capRadius 0 := by
  have lo : (-1:ℝ) < a := by linarith
  have pos := capRadius_pos lo hi
  have h := (height_le lo hi pos.le).mp le_rfl
  exact (height_lt (a := 0) (by norm_num) (by norm_num) pos.le).mpr (ha.trans_le h)

theorem hemisphereCapRadius_pos {a : ℝ} (ha : 0 < a) (hi : a < 1) :
    0 < hemisphereCapRadius a := by
  have pos := capRadius_pos (show (-1:ℝ) < a by linarith) hi
  have lt := capRadius_lt_zero ha hi
  exact div_pos pos (Real.sqrt_pos.mpr (by nlinarith))

private theorem univBall_norm_le {r s : ℝ} (hs : 0 < s) (hsr : s < r) (x : E) :
    ‖OpenPartialHomeomorph.univBall (0:E) r x‖ ≤ s ↔ ‖x‖ ≤ s/√(r^2-s^2) := by
  have hr : 0 < r := hs.trans hsr
  have app : OpenPartialHomeomorph.univBall (0:E) r x=r • (√(1+‖x‖^2))⁻¹ • x := by
    simp [OpenPartialHomeomorph.univBall,hr,OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall]
  have w0 : 0 < √(1+‖x‖^2) := Real.sqrt_pos.mpr (by positivity)
  have w2 : √(1+‖x‖^2)^2=1+‖x‖^2 := Real.sq_sqrt (by positivity)
  have nu : ‖OpenPartialHomeomorph.univBall (0:E) r x‖=r*‖x‖/√(1+‖x‖^2) := by
    rw [app,norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg w0.le]
    field_simp
  have gap : 0 < r^2-s^2 := by nlinarith
  have g0 : 0 < √(r^2-s^2) := Real.sqrt_pos.mpr gap
  have g2 : √(r^2-s^2)^2=r^2-s^2 := Real.sq_sqrt gap.le
  rw [nu,div_le_iff₀ w0,le_div_iff₀ g0,←sq_le_sq₀ (by positivity) (by positivity),
    ←sq_le_sq₀ (a := ‖x‖*√(r^2-s^2)) (by positivity) hs.le,mul_pow,mul_pow,mul_pow,w2,g2]
  constructor <;> intro h <;> nlinarith

/-- The height over the pole of a point of the hemisphere chart is at
least `a` exactly on a centered closed ball. -/
theorem le_inner_hemisphereChart_symm_iff (q : Sph) {a : ℝ} (ha : 0 < a) (hi : a < 1) (y : E) :
    a ≤ ⟪q.val,((hemisphereChart q).symm y).val⟫_ℝ ↔ ‖y‖ ≤ hemisphereCapRadius a := by
  have lo : (-1:ℝ) < a := by linarith
  rw [hemisphereChart_symm_apply,chart_height,←height_le lo hi (norm_nonneg _)]
  exact univBall_norm_le (capRadius_pos lo hi) (capRadius_lt_zero ha hi) y

/-- In the hemisphere chart the standard cap is a centered closed ball. -/
theorem hemisphereChart_image_stdCap (q : Sph) {a : ℝ} (ha : 0 < a) (hi : a < 1) :
    hemisphereChart q '' (stdCap q a '' closedBall 0 1)=
      closedBall 0 (hemisphereCapRadius a) := by
  have inside := stdCap_image_subset_hemisphereChart_source q ha hi
  rw [stdCap_image q (by linarith) hi] at inside ⊢
  ext y
  rw [mem_closedBall_zero_iff,←le_inner_hemisphereChart_symm_iff q ha hi]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rw [(hemisphereChart q).left_inv (inside hn)]
    exact hn
  · intro h
    exact ⟨(hemisphereChart q).symm y,h,
      (hemisphereChart q).right_inv (by rw [hemisphereChart_target]; exact mem_univ _)⟩

/-- Open smooth charts of the two opposite open hemispheres onto all of
`E`, with disjoint sources, each containing every standard cap of positive
height around its pole. -/
theorem exists_open_hemisphere_charts (pole : Sph) :
    ∃ e : Bool → OpenPartialHomeomorph Sph E,
      (∀ i, (e i).source={n : Sph | 0 < ⟪(facePole pole i).val,n.val⟫_ℝ}) ∧
      (∀ i, (e i).target=univ) ∧
      (∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i) (e i).source) ∧
      (∀ i, ContMDiff (𝓡 m) (𝓡 m) ∞ (e i).symm) ∧
      Disjoint (e false).source (e true).source ∧
      (∀ i (a : ℝ), 0 < a → a < 1 →
        stdCap (facePole pole i) a '' closedBall 0 1 ⊆ (e i).source) ∧
      ∀ i (a : ℝ), 0 < a → a < 1 →
        e i '' (stdCap (facePole pole i) a '' closedBall 0 1)=
          closedBall 0 (hemisphereCapRadius a) :=
  ⟨fun i => hemisphereChart (facePole pole i),
    fun _ => hemisphereChart_source _,fun _ => hemisphereChart_target _,
    fun _ => contMDiffOn_hemisphereChart _,fun _ => contMDiff_hemisphereChart_symm _,
    facePole_hemisphereChart_source_disjoint pole,
    fun _ _ ha hi => stdCap_image_subset_hemisphereChart_source _ ha hi,
    fun _ _ ha hi => hemisphereChart_image_stdCap _ ha hi⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
