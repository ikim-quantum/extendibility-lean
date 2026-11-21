import ExtendibilityPaper.SectionNine.BridgeDiagonalRimFamilyGerm

/-! Corner roundings made in local face charts: independence of the chart.

A *face chart* at the rims of the capped handle is a pair of functions
`U'`, `V'` on an open set `O` whose nonpositive sets have the capped handle
as their union on `O`. Both vanish, with nonzero differentials, on a
compact piece `C ⊆ O` of the rims. A face chart has no base coordinate and
no normal disks, its two faces may be listed in either order, and each
function continues its face beyond the corner in its own way. A finite
family of face charts is the datum; nothing relates two of them except
that they cut out the same capped handle.

A body is rounded in such charts when at each of its frontier points near
the rims it has a local defining function whose differential is a
nonnegative combination `α dU' + β dV'` of the differentials of one chart,
up to an error of norm at most `θ (α + β)`. A monotone function of `U'` and
`V'`, at any scale, has error zero. The error term admits roundings whose
profile varies along the rim.

The reference is one tubular chart `κ` of the rims in which the capped
handle is the raw corner. Its diagonal shift is a flow of the physical
space with velocity `diagField κ`, along which both corner coordinates of
`κ` grow at unit speed. A face chart is a second presentation of the same
corner, so by the one-sided test at a rim point the diagonal field is
outward for `U'` and `V'` on the rim piece, in whichever order the faces
are listed. On a compact neighborhood of the piece the two derivatives
are bounded below and the field is bounded, which gives a radius and a
tilt for the chart. For a finite family the least radius and tilt serve
all charts.

Hence there are a radius `δ` and a tilt `θ`, depending on the family, such
that every closed body which is the capped handle off a smaller
neighborhood of the rims and is rounded in the charts with tilt `θ` is the
image of the closed unit ball under a global diffeomorphism. The diagonal
profile of the body in `κ` is not assumed: it is produced by
`disk_of_diagonal_germ` from the transversality derived here. At frontier
points where the body is still the capped handle the transversality is
read off the raw corner of `κ`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry DiagonalCorner
variable {m : ℕ}
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

namespace FaceTransition

/-! ### Elementary bounds -/

theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (pos : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with empty|ne
  · exact ⟨1,one_pos,fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀,least⟩ := Finite.exists_min f
    exact ⟨f i₀,pos i₀,least⟩

theorem exists_pos_lower {X : Type*} [TopologicalSpace X] {N : Set X} (compact : IsCompact N)
    {f : X → ℝ} (cf : ContinuousOn f N) (pos : ∀ q ∈ N, 0 < f q) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ N, c ≤ f q := by
  rcases N.eq_empty_or_nonempty with rfl|ne
  · exact ⟨1,one_pos,fun q hq => (notMem_empty q hq).elim⟩
  · obtain ⟨x,hx,least⟩ := compact.exists_isMinOn ne cf
    exact ⟨f x,pos x hx,fun q hq => least hq⟩

/-- A functional which is close to a nonnegative combination of two
functionals is positive on a vector on which both are bounded below. -/
theorem tilted_cone_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B L : X →L[ℝ] ℝ} {w : X} {c M θ α β : ℝ} (hc : 0 < c) (cA : c ≤ A w) (cB : c ≤ B w)
    (hM : ‖w‖ ≤ M) (hθ : 0 ≤ θ) (small : θ * M ≤ c / 2) (a0 : 0 ≤ α) (b0 : 0 ≤ β)
    (ab : 0 < α + β) (tilt : ‖L - (α • A + β • B)‖ ≤ θ * (α + β)) : 0 < L w := by
  have split : L w = α * A w + β * B w + (L - (α • A + β • B)) w := by
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  have op := (L - (α • A + β • B)).le_opNorm w
  rw [Real.norm_eq_abs] at op
  have lower := (abs_le.mp op).1
  have n0 := norm_nonneg w
  have t0 := norm_nonneg (L - (α • A + β • B))
  have e1 : ‖L - (α • A + β • B)‖ * ‖w‖ ≤ θ * (α + β) * M :=
    mul_le_mul tilt hM n0 (mul_nonneg hθ ab.le)
  have e2 : θ * (α + β) * M ≤ (α + β) * (c / 2) := by
    have := mul_le_mul_of_nonneg_left small ab.le
    linarith
  have e3 : (α + β) * c ≤ α * A w + β * B w := by
    have h1 := mul_le_mul_of_nonneg_left cA a0
    have h2 := mul_le_mul_of_nonneg_left cB b0
    linarith
  have e4 : 0 < (α + β) * (c / 2) := mul_pos ab (by linarith)
  rw [split]
  linarith

/-! ### The diagonal field of a tubular chart -/

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The velocity of the diagonal shift of a tubular chart, a vector field
of the physical space. -/
def diagField (κ : OpenPartialHomeomorph (Y × Ambient 2) (ℝ × Ambient m)) (q : ℝ × Ambient m) :
    ℝ × Ambient m :=
  fderiv ℝ (fun w : (ℝ × Ambient m) × ℝ => cornerShift κ w.1 w.2) (q,0) (0,1)

theorem cornerShift_zero (κ : OpenPartialHomeomorph (Y × Ambient 2) P) {q : P}
    (hq : q ∈ κ.target) : cornerShift κ q 0 = q := by
  rw [cornerShift,zero_smul,add_zero]
  exact κ.right_inv hq

theorem contDiffAt_shift_zero (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) {q : P}
    (hq : q ∈ κ.target) :
    ContDiffAt ℝ ∞ (fun w : P × ℝ => cornerShift κ w.1 w.2) (q,0) :=
  contDiffAt_cornerShift κ smooth inv hq (by
    rw [zero_smul,add_zero]
    exact κ.map_target hq)

/-- The diagonal shift through a point has the diagonal field as its
velocity. -/
theorem hasDerivAt_cornerShift (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) {q : P}
    (hq : q ∈ κ.target) : HasDerivAt (fun τ : ℝ => cornerShift κ q τ) (diagField κ q) 0 := by
  have F := ((contDiffAt_shift_zero κ smooth inv hq).differentiableAt (by simp)).hasFDerivAt
  have line : HasDerivAt (fun τ : ℝ => ((q,τ) : P × ℝ)) ((0:P),(1:ℝ)) 0 :=
    (hasDerivAt_const (0:ℝ) q).prodMk (hasDerivAt_id (0:ℝ))
  exact F.comp_hasDerivAt (0:ℝ) line

/-- The diagonal field is continuous on the image of the chart. -/
theorem continuousOn_diagField (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) :
    ContinuousOn (diagField κ) κ.target := by
  intro q hq
  have d : ContinuousAt (fderiv ℝ (fun w : P × ℝ => cornerShift κ w.1 w.2)) (q,0) :=
    ((contDiffAt_shift_zero κ smooth inv hq).fderiv_right (m:=0) (by simp)).continuousAt
  have pair : ContinuousAt (fun q : P => ((q,(0:ℝ)) : P × ℝ)) q :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ((ContinuousAt.comp (f:=fun q : P => ((q,(0:ℝ)) : P × ℝ)) d pair).clm_apply
    continuousAt_const).continuousWithinAt

/-- The derivative of a function along the diagonal of a normal disk is
its differential on the diagonal field. -/
theorem hasDerivAt_along_diag (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) {y : Y}
    {z : Ambient 2} (hz : ((y,z) : Y × Ambient 2) ∈ κ.source) {φ : P → ℝ}
    (dφ : DifferentiableAt ℝ φ (κ (y,z))) :
    HasDerivAt (fun τ : ℝ => φ (κ (y,z + τ • diagUp)))
      (fderiv ℝ φ (κ (y,z)) (diagField κ (κ (y,z)))) 0 := by
  have hq := κ.map_source hz
  have line := hasDerivAt_cornerShift κ smooth inv hq
  have start : cornerShift κ (κ (y,z)) 0 = κ (y,z) := cornerShift_zero κ hq
  have at0 : HasFDerivAt φ (fderiv ℝ φ (κ (y,z))) (cornerShift κ (κ (y,z)) 0) := by
    rw [start]
    exact dφ.hasFDerivAt
  have comp := at0.comp_hasDerivAt (0:ℝ) line
  have eq : (fun τ : ℝ => φ (κ (y,z + τ • diagUp))) =
      φ ∘ fun τ : ℝ => cornerShift κ (κ (y,z)) τ := by
    funext τ
    rw [Function.comp_apply,cornerShift_chart κ hz]
  rw [eq]
  exact comp

/-- Both corner coordinates of the chart grow at unit speed along its
diagonal field. -/
theorem fderiv_corner_diagField (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) {y : Y}
    {z : Ambient 2} (hz : ((y,z) : Y × Ambient 2) ∈ κ.source) (i : Fin 2) :
    fderiv ℝ (fun p : P => (κ.symm p).2 i) (κ (y,z)) (diagField κ (κ (y,z))) = 1 := by
  have hq := κ.map_source hz
  have dφ : DifferentiableAt ℝ (fun p : P => (κ.symm p).2 i) (κ (y,z)) :=
    ((contDiffOn_corner κ inv i).contDiffAt (κ.open_target.mem_nhds hq)).differentiableAt
      (by simp)
  have along := hasDerivAt_along_diag κ smooth inv hz dφ
  have cont : ContinuousAt (fun τ : ℝ => ((y,z + τ • diagUp) : Y × Ambient 2)) 0 :=
    (continuous_const.prodMk (continuous_const.add
      (continuous_id.smul continuous_const))).continuousAt
  have start : ((y,z + (0:ℝ) • diagUp) : Y × Ambient 2) ∈ κ.source := by
    rw [zero_smul,add_zero]
    exact hz
  have near : ∀ᶠ τ : ℝ in 𝓝 0, ((y,z + τ • diagUp) : Y × Ambient 2) ∈ κ.source :=
    cont.eventually (κ.open_source.mem_nhds start)
  have upAll : ∀ j : Fin 2, diagUp j = 1 := by
    rw [Fin.forall_fin_two]
    exact ⟨diagUp_zero,diagUp_one⟩
  have up := upAll i
  have ev : (fun τ : ℝ => (κ.symm (κ (y,z + τ • diagUp))).2 i) =ᶠ[𝓝 0] fun τ : ℝ => z i + τ := by
    filter_upwards [near] with τ hτ
    rw [κ.left_inv hτ]
    simp [up]
  have line : HasDerivAt (fun τ : ℝ => z i + τ) 1 0 := (hasDerivAt_id (0:ℝ)).const_add (z i)
  exact along.unique (line.congr_of_eventuallyEq ev)

/-! ### The window of one face chart -/

/-- Change from the tubular chart to a face chart. On the open set `O` the
capped handle is the union of the nonpositive sets of `U'` and `V'`, which
vanish with nonzero differentials on the compact piece `C ⊆ O` of the
rims. Then there are a radius and a tilt such that, on the metric
neighborhood of `C` of that radius, every functional within the tilt of a
nonnegative combination of the differentials of `U'` and `V'` is positive
on the diagonal field of the tubular chart. The faces need not be listed
in the order of the corner coordinates of the tubular chart. -/
theorem exists_face_window (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {O C : Set P} (openO : IsOpen O) (compactC : IsCompact C) (CO : C ⊆ O)
    (CK : C ⊆ attachingRims m) {U' V' : P → ℝ} (sU : ContDiffOn ℝ 1 U' O)
    (sV : ContDiffOn ℝ 1 V' O)
    (same : ∀ q ∈ O, (q ∈ handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0))
    (zero : ∀ p ∈ C, U' p = 0 ∧ V' p = 0)
    (regular : ∀ p ∈ C, fderiv ℝ U' p ≠ 0 ∧ fderiv ℝ V' p ≠ 0) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ 0 < θ ∧ ∀ q ∈ thickening ρ C, q ∈ O ∧
      ∀ (α β : ℝ) (L : P →L[ℝ] ℝ), 0 ≤ α → 0 ≤ β → 0 < α + β →
        ‖L - (α • fderiv ℝ U' q + β • fderiv ℝ V' q)‖ ≤ θ * (α + β) →
        0 < L (diagField κ q) := by
  have src {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have coord {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) (i : Fin 2) :
      (κ.symm (κ (y,z))).2 i = z i := by rw [κ.left_inv (src hz)]
  let T : Set P := κ '' (univ ×ˢ ball (0:Ambient 2) 2)
  have openT : IsOpen T := κ.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
    (fun z hz => box ⟨mem_univ _,ball_subset_closedBall hz.2⟩)
  have targetT : T ⊆ κ.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact κ.map_source (box ⟨mem_univ _,ball_subset_closedBall hz.2⟩)
  have subT : C ⊆ O ∩ T := fun p hp => by
    obtain ⟨y,rfl⟩ := rimSurj p (CK hp)
    exact ⟨CO hp,(y,0),⟨mem_univ _,mem_ball_self (by norm_num)⟩,rfl⟩
  have zeroNorm : ‖(0:Ambient 2)‖ ≤ 2 := by rw [norm_zero]; norm_num
  have sU0 : ContDiffOn ℝ 1 (cornerU κ) (O ∩ T) :=
    ((contDiffOn_corner κ inv 0).mono (inter_subset_right.trans targetT)).of_le (by simp)
  have sV0 : ContDiffOn ℝ 1 (cornerV κ) (O ∩ T) :=
    ((contDiffOn_corner κ inv 1).mono (inter_subset_right.trans targetT)).of_le (by simp)
  have cν : ContinuousOn (diagField κ) (O ∩ T) :=
    (continuousOn_diagField κ smooth inv).mono (inter_subset_right.trans targetT)
  obtain ⟨ρ,hρ,window⟩ := RimChart.exists_chart_window compactC (openO.inter openT) subT sU0 sV0
    (sU.mono inter_subset_left) (sV.mono inter_subset_left)
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj p (CK hp)
      exact ⟨coord zeroNorm 0,coord zeroNorm 1,(zero _ hp).1,(zero _ hp).2⟩)
    (fun q hq => by
      obtain ⟨hO,⟨y,z⟩,hz,rfl⟩ := hq
      have hz' : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz.2).le
      change ((κ.symm (κ (y,z))).2 0 ≤ 0 ∨ (κ.symm (κ (y,z))).2 1 ≤ 0) ↔ _
      rw [coord hz' 0,coord hz' 1,← raw y z hz']
      exact same _ hO)
    (fun p hp => regular p hp) cν
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj p (CK hp)
      have one0 := fderiv_corner_diagField κ smooth inv (y:=y) (z:=0) (src zeroNorm) 0
      have one1 := fderiv_corner_diagField κ smooth inv (y:=y) (z:=0) (src zeroNorm) 1
      change 0 < fderiv ℝ (fun p : P => (κ.symm p).2 0) (κ (y,0)) (diagField κ (κ (y,0))) ∧
        0 < fderiv ℝ (fun p : P => (κ.symm p).2 1) (κ (y,0)) (diagField κ (κ (y,0)))
      rw [one0,one1]
      exact ⟨one_pos,one_pos⟩)
  let N : Set P := cthickening (ρ / 2) C
  have compactN : IsCompact N := compactC.cthickening
  have subN : N ⊆ thickening ρ C := cthickening_subset_thickening' hρ (half_lt_self hρ) C
  have inO : ∀ q ∈ N, q ∈ O ∩ T := fun q hq => (window q (subN hq)).1
  have cU : ContinuousOn (fun q : P => fderiv ℝ U' q (diagField κ q)) N :=
    (((sU.mono inter_subset_left).continuousOn_fderiv_of_isOpen (openO.inter openT)
      le_rfl).clm_apply cν).mono inO
  have cV : ContinuousOn (fun q : P => fderiv ℝ V' q (diagField κ q)) N :=
    (((sV.mono inter_subset_left).continuousOn_fderiv_of_isOpen (openO.inter openT)
      le_rfl).clm_apply cν).mono inO
  obtain ⟨cu,cupos,lowU⟩ := exists_pos_lower compactN cU (fun q hq => (window q (subN hq)).2.1)
  obtain ⟨cv,cvpos,lowV⟩ := exists_pos_lower compactN cV (fun q hq => (window q (subN hq)).2.2)
  obtain ⟨M,hM⟩ := compactN.exists_bound_of_continuousOn (cν.mono inO)
  let c := min cu cv
  have cpos : 0 < c := lt_min cupos cvpos
  have Mpos : 0 < |M| + 1 := by positivity
  refine ⟨ρ / 2,c / (2 * (|M| + 1)),half_pos hρ,div_pos cpos (by positivity),?_⟩
  intro q hq
  have hN : q ∈ N := thickening_subset_cthickening _ _ hq
  refine ⟨(inO q hN).1,?_⟩
  intro α β L a0 b0 ab tilt
  refine tilted_cone_pos (M:=|M| + 1) cpos ((min_le_left _ _).trans (lowU q hN))
    ((min_le_right _ _).trans (lowV q hN))
    ((hM q hN).trans ((le_abs_self M).trans (by linarith))) (div_pos cpos (by positivity)).le ?_
    a0 b0 ab tilt
  have : c / (2 * (|M| + 1)) * (|M| + 1) = c / 2 := by
    field_simp
  rw [this]

/-! ### Frontier points where the body is the raw corner -/

/-- At a frontier point of a body which is the capped handle near the
point, off the zero section of the tubular chart, one of the two corner
coordinates of the chart is a local defining function. Its derivative
along the diagonal is one. -/
theorem raw_frontier_sign (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {Ω : Set P} {y : Y} {z : Ambient 2} (hz1 : ‖z‖ ≤ 1) (hz0 : z ≠ 0)
    (locRaw : ∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ Ω ↔ p ∈ handleBody m))
    (fr : κ (y,z) ∈ frontier Ω) :
    ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (κ (y,z)) ∧ (∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ Ω ↔ φ p ≤ 0)) ∧
      0 < deriv (fun τ : ℝ => φ (κ (y,z + τ • diagUp))) 0 := by
  have src {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have coord {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) (i : Fin 2) :
      (κ.symm (κ (y,z))).2 i = z i := by rw [κ.left_inv (src hz)]
  have hsrc : ((y,z) : Y × Ambient 2) ∈ κ.source := src (by linarith)
  have tgt := κ.map_source hsrc
  have cc (i : Fin 2) : Continuous fun w : Ambient 2 => w i :=
    (show ContDiff ℝ ∞ (fun w : Ambient 2 => w i) from
      contDiff_euclidean.mp contDiff_id i).continuous
  have nb (S : Set (Ambient 2)) (openS : IsOpen S) (hS : S ⊆ closedBall (0:Ambient 2) 2)
      (zS : z ∈ S) : κ '' ((univ : Set Y) ×ˢ S) ∈ 𝓝 (κ (y,z)) :=
    (κ.isOpen_image_of_subset_source (isOpen_univ.prod openS)
      (fun p hp => box ⟨mem_univ _,hS hp.2⟩)).mem_nhds ⟨(y,z),⟨mem_univ _,zS⟩,rfl⟩
  have zball : z ∈ ball (0:Ambient 2) 2 := mem_ball_zero_iff.mpr (by linarith)
  have inBall {S : Set (Ambient 2)} : ball (0:Ambient 2) 2 ∩ S ⊆ closedBall (0:Ambient 2) 2 :=
    inter_subset_left.trans ball_subset_closedBall
  have one (i : Fin 2) : deriv (fun τ : ℝ => (κ.symm (κ (y,z + τ • diagUp))).2 i) 0 = 1 := by
    have dφ : DifferentiableAt ℝ (fun p : P => (κ.symm p).2 i) (κ (y,z)) :=
      ((contDiffOn_corner κ inv i).contDiffAt (κ.open_target.mem_nhds tgt)).differentiableAt
        (by simp)
    rw [(hasDerivAt_along_diag κ smooth inv hsrc dφ).deriv,
      fderiv_corner_diagField κ smooth inv hsrc i]
  by_cases h1 : 0 < z 1
  · refine ⟨cornerU κ,(contDiffOn_corner κ inv 0).contDiffAt (κ.open_target.mem_nhds tgt),?_,?_⟩
    · filter_upwards [locRaw,nb (ball 0 2 ∩ {w | 0 < w 1})
        (isOpen_ball.inter (isOpen_lt continuous_const (cc 1))) inBall ⟨zball,h1⟩] with p hp hA
      obtain ⟨⟨y',w⟩,⟨-,hw,hw1⟩,rfl⟩ := hA
      have hw2 : ‖w‖ ≤ 2 := (mem_ball_zero_iff.mp hw).le
      have hw1' : 0 < w 1 := hw1
      change _ ↔ (κ.symm (κ (y',w))).2 0 ≤ 0
      rw [hp,raw y' w hw2,coord hw2 0]
      exact ⟨fun h => h.elim id (fun h => absurd h (not_le.mpr hw1')),Or.inl⟩
    · change 0 < deriv (fun τ : ℝ => (κ.symm (κ (y,z + τ • diagUp))).2 0) 0
      rw [one 0]
      exact one_pos
  · by_cases h0 : 0 < z 0
    · refine ⟨cornerV κ,(contDiffOn_corner κ inv 1).contDiffAt (κ.open_target.mem_nhds tgt),
        ?_,?_⟩
      · filter_upwards [locRaw,nb (ball 0 2 ∩ {w | 0 < w 0})
          (isOpen_ball.inter (isOpen_lt continuous_const (cc 0))) inBall ⟨zball,h0⟩]
          with p hp hA
        obtain ⟨⟨y',w⟩,⟨-,hw,hw0⟩,rfl⟩ := hA
        have hw2 : ‖w‖ ≤ 2 := (mem_ball_zero_iff.mp hw).le
        have hw0' : 0 < w 0 := hw0
        change _ ↔ (κ.symm (κ (y',w))).2 1 ≤ 0
        rw [hp,raw y' w hw2,coord hw2 1]
        exact ⟨fun h => h.elim (fun h => absurd h (not_le.mpr hw0')) id,Or.inr⟩
      · change 0 < deriv (fun τ : ℝ => (κ.symm (κ (y,z + τ • diagUp))).2 1) 0
        rw [one 1]
        exact one_pos
    · exfalso
      have z0 : z 0 ≤ 0 := not_lt.mp h0
      have z1 : z 1 ≤ 0 := not_lt.mp h1
      have neg : z 0 < 0 ∨ z 1 < 0 := by
        by_contra h
        obtain ⟨a,b⟩ := not_or.mp h
        apply hz0
        ext i
        revert i
        rw [Fin.forall_fin_two]
        exact ⟨by simpa using le_antisymm z0 (not_lt.mp a),
          by simpa using le_antisymm z1 (not_lt.mp b)⟩
      apply fr.2
      rw [mem_interior_iff_mem_nhds]
      rcases neg with n0|n1
      · filter_upwards [locRaw,nb (ball 0 2 ∩ {w | w 0 < 0})
          (isOpen_ball.inter (isOpen_lt (cc 0) continuous_const)) inBall ⟨zball,n0⟩]
          with p hp hA
        obtain ⟨⟨y',w⟩,⟨-,hw,hw0⟩,rfl⟩ := hA
        have hw0' : w 0 < 0 := hw0
        exact hp.mpr ((raw y' w (mem_ball_zero_iff.mp hw).le).mpr (Or.inl hw0'.le))
      · filter_upwards [locRaw,nb (ball 0 2 ∩ {w | w 1 < 0})
          (isOpen_ball.inter (isOpen_lt (cc 1) continuous_const)) inBall ⟨zball,n1⟩]
          with p hp hA
        obtain ⟨⟨y',w⟩,⟨-,hw,hw1⟩,rfl⟩ := hA
        have hw1' : w 1 < 0 := hw1
        exact hp.mpr ((raw y' w (mem_ball_zero_iff.mp hw).le).mpr (Or.inr hw1'.le))

/-! ### Two tubular charts -/

section TwoCharts
variable {Y' EY' HY' : Type*} [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [TopologicalSpace HY']
  {I' : ModelWithCorners ℝ EY' HY'} [TopologicalSpace Y'] [ChartedSpace HY' Y']

/-- Change of tubular chart. Two tubular charts of the rims in each of
which the capped handle is the raw corner are related by an arbitrary
diffeomorphism which preserves the union of the two faces. The diagonal
field of the first chart is outward for both corner coordinates of the
second on a metric neighborhood of the rims. Neither the base coordinates
nor the normal disks of the two charts are related, and the transition may
exchange the two faces. -/
theorem exists_diagonal_outward_of_tubular_charts
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    (κ' : OpenPartialHomeomorph (Y' × Ambient 2) P)
    (smooth' : ContMDiffOn (I'.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ' κ'.source)
    (inv' : ContMDiffOn 𝓘(ℝ,P) (I'.prod 𝓘(ℝ,Ambient 2)) ∞ κ'.symm κ'.target)
    (box' : (univ : Set Y') ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ'.source)
    (rimSurj' : ∀ p ∈ attachingRims m, ∃ y, κ' (y,0) = p)
    (raw' : ∀ (y : Y') (z : Ambient 2), ‖z‖ ≤ 2 →
      (κ' (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ thickening ρ (attachingRims m),
      0 < fderiv ℝ (cornerU κ') q (diagField κ q) ∧
        0 < fderiv ℝ (cornerV κ') q (diagField κ q) := by
  have src' {y : Y'} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y' × Ambient 2) ∈ κ'.source :=
    box' ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have coord' {y : Y'} {z : Ambient 2} (hz : ‖z‖ ≤ 2) (i : Fin 2) :
      (κ'.symm (κ' (y,z))).2 i = z i := by rw [κ'.left_inv (src' hz)]
  have zeroNorm : ‖(0:Ambient 2)‖ ≤ 2 := by rw [norm_zero]; norm_num
  let T' : Set P := κ' '' (univ ×ˢ ball (0:Ambient 2) 2)
  have openT' : IsOpen T' := κ'.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
    (fun z hz => box' ⟨mem_univ _,ball_subset_closedBall hz.2⟩)
  have targetT' : T' ⊆ κ'.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact κ'.map_source (box' ⟨mem_univ _,ball_subset_closedBall hz.2⟩)
  obtain ⟨ρ,θ,hρ,hθ,window⟩ := exists_face_window κ smooth inv box rimSurj raw openT'
    (ReferenceFillet.isCompact_attachingRims (m:=m))
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj' p hp
      exact ⟨(y,0),⟨mem_univ _,mem_ball_self (by norm_num)⟩,rfl⟩)
    subset_rfl (U':=cornerU κ') (V':=cornerV κ')
    (((contDiffOn_corner κ' inv' 0).mono targetT').of_le (by simp))
    (((contDiffOn_corner κ' inv' 1).mono targetT').of_le (by simp))
    (fun q hq => by
      obtain ⟨⟨y,z⟩,hz,rfl⟩ := hq
      have hz' : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz.2).le
      change _ ↔ ((κ'.symm (κ' (y,z))).2 0 ≤ 0 ∨ (κ'.symm (κ' (y,z))).2 1 ≤ 0)
      rw [coord' hz' 0,coord' hz' 1]
      exact raw' y z hz')
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj' p hp
      exact ⟨coord' zeroNorm 0,coord' zeroNorm 1⟩)
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj' p hp
      exact ⟨corner_regular κ' smooth' inv' box' y 0,corner_regular κ' smooth' inv' box' y 1⟩)
  refine ⟨ρ,hρ,fun q hq => ⟨?_,?_⟩⟩
  · exact (window q hq).2 1 0 _ zero_le_one le_rfl (by norm_num) (by
      rw [one_smul,zero_smul,add_zero,sub_self,norm_zero]
      positivity)
  · exact (window q hq).2 0 1 _ le_rfl zero_le_one (by norm_num) (by
      rw [one_smul,zero_smul,zero_add,sub_self,norm_zero]
      positivity)

end TwoCharts

/-! ### Bodies rounded in a finite family of face charts -/

variable [CompactSpace Y] [NeZero m]

set_option maxHeartbeats 800000 in
/-- Disk recognition for a body rounded in local face charts.

The tubular chart `κ` of the rims, in which the capped handle is the raw
corner, is the reference. The datum is a finite family of face charts
`(O i, U' i, V' i)` with compact rim pieces `C i ⊆ O i`. There are a radius
`δ` and a tilt `θ` such that the following holds for every closed body `Ω`.
Suppose `Ω` is the capped handle off the closed metric neighborhood of the
rims of some radius `η < δ`, and at each frontier point of `Ω` in that
neighborhood there are a chart whose rim piece is within `δ` of the point
and a local defining function of `Ω` whose differential is within
`θ (α + β)` of a nonnegative combination `α dU' + β dV'` of the
differentials of that chart, with `α + β > 0`. Then `Ω` is the image of the
closed unit ball under a global diffeomorphism. The metric neighborhood of
radius `δ` of each rim piece lies in the domain of its chart.

The body is not written in `κ`: no profile, graph or sign in `κ` is
assumed. Different charts may be used at different frontier points. -/
theorem disk_of_face_atlas_rounding (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {ι : Type*} [Finite ι] {O C : ι → Set P} {U' V' : ι → P → ℝ}
    (openO : ∀ i, IsOpen (O i)) (compactC : ∀ i, IsCompact (C i)) (CO : ∀ i, C i ⊆ O i)
    (CK : ∀ i, C i ⊆ attachingRims m)
    (sU : ∀ i, ContDiffOn ℝ 1 (U' i) (O i)) (sV : ∀ i, ContDiffOn ℝ 1 (V' i) (O i))
    (same : ∀ i, ∀ q ∈ O i, (q ∈ handleBody m ↔ U' i q ≤ 0 ∨ V' i q ≤ 0))
    (zero : ∀ i, ∀ p ∈ C i, U' i p = 0 ∧ V' i p = 0)
    (regular : ∀ i, ∀ p ∈ C i, fderiv ℝ (U' i) p ≠ 0 ∧ fderiv ℝ (V' i) p ≠ 0) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ (∀ i, thickening δ (C i) ⊆ O i) ∧
      ∀ Ω : Set P, IsClosed Ω → ∀ η : ℝ, η < δ →
      (∀ p, p ∉ cthickening η (attachingRims m) → (p ∈ Ω ↔ p ∈ handleBody m)) →
      (∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims m) →
        ∃ i, q ∈ thickening δ (C i) ∧ ∃ (φ : P → ℝ) (α β : ℝ), ContDiffAt ℝ ∞ φ q ∧
          (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
          ‖fderiv ℝ φ q - (α • fderiv ℝ (U' i) q + β • fderiv ℝ (V' i) q)‖ ≤ θ * (α + β)) →
      ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  classical
  have src {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have coord {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) (i : Fin 2) :
      (κ.symm (κ (y,z))).2 i = z i := by rw [κ.left_inv (src hz)]
  choose ρ θ hρ hθ hwin using fun i => exists_face_window κ smooth inv box rimSurj raw
    (openO i) (compactC i) (CO i) (CK i) (sU i) (sV i) (same i) (zero i) (regular i)
  obtain ⟨δ₁,hδ₁,leρ⟩ := exists_pos_le_of_finite ρ hρ
  obtain ⟨θ₀,hθ₀,leθ⟩ := exists_pos_le_of_finite θ hθ
  let core : Set (Ambient 2) := {z | |diagS z| < 1 / 16 ∧ |diagH z| < 1 / 4}
  have openCore : IsOpen core :=
    (isOpen_lt contDiff_diagS.continuous.abs continuous_const).inter
      (isOpen_lt contDiff_diagH.continuous.abs continuous_const)
  have coreSub : core ⊆ diagCore (1 / 16) := fun z hz => ⟨hz.1.le,hz.2.le⟩
  have coreUnit : diagCore (1 / 16) ⊆ closedBall (0:Ambient 2) 1 :=
    diagCore_subset_unit (by norm_num)
  have coreSrc : (univ : Set Y) ×ˢ core ⊆ κ.source := fun p hp =>
    box ⟨mem_univ _,closedBall_subset_closedBall (by norm_num) (coreUnit (coreSub hp.2))⟩
  have openG : IsOpen (κ '' ((univ : Set Y) ×ˢ core)) :=
    κ.isOpen_image_of_subset_source (isOpen_univ.prod openCore) coreSrc
  have zeroCore : (0:Ambient 2) ∈ core := by
    have s0 : diagS (0:Ambient 2) = 0 := by simp [diagS]
    have h0 : diagH (0:Ambient 2) = 0 := by simp [diagH]
    change |diagS (0:Ambient 2)| < 1 / 16 ∧ |diagH (0:Ambient 2)| < 1 / 4
    rw [s0,h0,abs_zero]
    constructor <;> norm_num
  have rimsG : attachingRims m ⊆ κ '' ((univ : Set Y) ×ˢ core) := fun p hp => by
    obtain ⟨y,rfl⟩ := rimSurj p hp
    exact ⟨(y,0),⟨mem_univ _,zeroCore⟩,rfl⟩
  obtain ⟨δ₂,hδ₂,inG⟩ :=
    (ReferenceFillet.isCompact_attachingRims (m:=m)).exists_thickening_subset_open openG rimsG
  refine ⟨min δ₁ δ₂,θ₀,lt_min hδ₁ hδ₂,hθ₀,
    fun i q hq => (hwin i q (thickening_mono ((min_le_left _ _).trans (leρ i)) _ hq)).1,?_⟩
  intro Ω closed η hη agree germ
  have nearG : cthickening η (attachingRims m) ⊆ κ '' ((univ : Set Y) ×ˢ diagCore (1 / 16)) :=
    (cthickening_subset_thickening' (lt_min hδ₁ hδ₂) hη _).trans
      ((thickening_mono (min_le_right _ _) _).trans
        (inG.trans (image_mono (prod_mono_right coreSub))))
  refine disk_of_diagonal_germ κ smooth inv box rimMem rimSurj raw (a₀:=1 / 16) (by norm_num)
    (by norm_num) closed (fun p hp => agree p (fun h => hp (nearG h))) ?_
  intro y z hz fr
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (coreUnit hz)
  have hsrc : ((y,z) : Y × Ambient 2) ∈ κ.source := src (by linarith)
  have tgt := κ.map_source hsrc
  by_cases near : κ (y,z) ∈ cthickening η (attachingRims m)
  · obtain ⟨i,hi,φ,α,β,sφ,loc,a0,b0,ab,tilt⟩ := germ _ fr near
    have win := (hwin i _ (thickening_mono ((min_le_left _ _).trans (leρ i)) _ hi)).2 α β
      (fderiv ℝ φ (κ (y,z))) a0 b0 ab (tilt.trans (mul_le_mul_of_nonneg_right (leθ i) ab.le))
    refine ⟨φ,sφ,loc,?_⟩
    rw [(hasDerivAt_along_diag κ smooth inv hsrc (sφ.differentiableAt (by simp))).deriv]
    exact win
  · have locRaw : ∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ Ω ↔ p ∈ handleBody m) := by
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds near] with p hp
      exact agree p hp
    have z0 : z ≠ 0 := by
      rintro rfl
      exact near (self_subset_cthickening _ (rimMem y))
    exact raw_frontier_sign κ smooth inv box raw hz1 z0 locRaw fr

end FaceTransition
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.exists_face_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.exists_diagonal_outward_of_tubular_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.disk_of_face_atlas_rounding] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
