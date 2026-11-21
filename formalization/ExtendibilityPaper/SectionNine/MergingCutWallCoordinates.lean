import ExtendibilityPaper.SectionNine.MergingTubeCutDisk
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Independent height and wall coordinates on the whole band between the
physical cutting disk and the top attaching face. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

private theorem tangential_chord {b n V W k : ℝ} (hb : 0<b)
    (height : |n-b/2| ≤ b/12) (wall : V∈Icc (-b/12) (b/32))
    (chord : 6*b*|k| ≤ W) (eq : W+2*n*k = b^2/16-(n-b/2)^2-b*V) :
    b^2/64 ≤ W-k^2 := by
  obtain ⟨nlo,nhi⟩ := abs_le.mp height
  obtain ⟨vlo,vhi⟩ := wall
  have nsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr height
  rw [sq_abs] at nsq
  have nk : |2*n*k| ≤ W/4 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤2*n)]
    nlinarith [mul_le_mul_of_nonneg_right (show 2*n≤3*b/2 by linarith) (abs_nonneg k)]
  obtain ⟨klo,khi⟩ := abs_le.mp nk
  have low : 7*b^2/384 ≤ W := by
    nlinarith [mul_le_mul_of_nonneg_left vhi hb.le]
  have high : W ≤ b^2/5 := by
    nlinarith [sq_nonneg (n-b/2),mul_le_mul_of_nonneg_left vlo hb.le]
  have ka : |k|≤b/24 := by
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad hb]
  have ksq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ka
  rw [sq_abs] at ksq
  nlinarith [sq_nonneg b]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The physical functions used for the convex and reentrant roundings.
Their common height coordinate vanishes on the original top face. -/
def cutWallCoordinates (j : Bool) (b : ℝ) (x : Ambient d) : ℝ × ℝ :=
  (seamTop F outN outTube b x,seamWall F outN outTube (F.boundaryMap '' rim i j) b x)

theorem cut_coords_smooth {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool) :
    ContDiffOn ℝ ∞ (cutWallCoordinates F i ν hs tube j b) (thickening s (F.boundaryMap '' rim i j)) := by
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have sw := contDiffOn_trenchFunction_rim F outN outTube i j curv hs (H.reach j) b
  have height : ContDiffOn ℝ ∞ (F.signedNormalHeight outN outTube)
      (thickening s (F.boundaryMap '' rim i j)) := fun _ hx =>
    (F.contDiffAt_signedNormalHeight outN outTube curv (thickening_subset_of_subset s (image_subset_range _ _) hx)).contDiffWithinAt
  exact (height.sub contDiffOn_const).prodMk ((contDiffOn_const.sub sw).div_const b)

/-- Both planar directions can be lifted on the whole strip, also on
the side toward the middle latitude band. -/
theorem cut_wall_submersion_wide {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool) (x : Ambient d)
    (h1 : |(cutWallCoordinates F i ν hs tube j b x).1| ≤ b/12)
    (h2 : (cutWallCoordinates F i ν hs tube j b x).2 ∈ Icc (-b/12) (b/32)) :
    x∈thickening s (F.boundaryMap '' rim i j) ∧
      Surjective (fderiv ℝ (cutWallCoordinates F i ν hs tube j b) x) := by
  let Γ := F.boundaryMap '' rim i j
  let n := F.signedNormalHeight outN outTube x
  let V := seamWall F outN outTube Γ b x
  have hb := H.hb
  have bs := H.hbs
  change |n-b/2|≤b/12 at h1
  change V∈Icc (-b/12) (b/32) at h2
  have tr : infDist x Γ ^ 2 = b*n-3*b^2/16-b*V := by
    dsimp [V,seamWall,trenchFunction,n]
    field_simp
    ring
  have near : infDist x Γ < s := by
    by_contra! far
    have sq := mul_self_le_mul_self (show 0≤b by positivity) (show b≤ infDist x Γ by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h1).2 hb.le,
      mul_le_mul_of_nonneg_left h2.1 hb.le,sq_pos_of_pos hb]
  have inR := (mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H.dim j)).mpr near
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  refine ⟨inR,?_⟩
  obtain ⟨p,t,ht,ex⟩ := exists_tube_point F outN outTube (physical_rim_nonempty F i H.dim j)
    (image_subset_range _ _) near
  have nt : n=t := by
    change F.signedNormalHeight outN outTube x=t
    rw [←ex,F.signedNormalHeight_normalTube outN outTube p t ht]
  subst t
  obtain ⟨w,chord,dst,der⟩ := tube_point_data F outN outTube (isCompact_rimImage F i j)
    (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curv hb bs p n ht
    (ex ▸ near)
  rw [ex] at dst der
  let N := (outN).map p
  let k := ⟪w,N⟫_ℝ
  let J := w-k • N
  have unit : ⟪N,N⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,(outN).norm_one]; norm_num
  have zero : ⟪N,J⟫_ℝ=0 := by
    dsimp [J]; rw [inner_sub_right,real_inner_smul_right,unit,real_inner_comm w N]; simp [k]
  have perp : ⟪w,J⟫_ℝ=‖w‖^2-k^2 := by
    dsimp only [J]; rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right]; dsimp [k]; ring
  have bound := tangential_chord hb h1 h2 chord (by linarith [tr,dst] : ‖w‖^2+2*n*k = _)
  have nonzero : ⟪w,J⟫_ℝ≠0 := by rw [perp]; nlinarith [sq_pos_of_pos hb]
  let U' := innerSL ℝ N
  let V' := b⁻¹ • -(innerSL ℝ ((2:ℝ) • (w+(n-b/2) • N)))
  have ht' : HasFDerivAt (seamTop F outN outTube b) U' x := by
    rw [←ex]
    exact (F.hasFDerivAt_signedNormalHeight_normalTube outN outTube curv p n ht).sub_const _
  have hv' : HasFDerivAt (seamWall F outN outTube Γ b) V' x := by
    have eq : seamWall F outN outTube Γ b = fun y => b⁻¹*(b^2/16-trenchFunction F outN outTube Γ b y) := by
      funext y; rw [seamWall,div_eq_inv_mul]
    rw [eq]
    exact (der.const_sub (b^2/16)).const_mul b⁻¹
  have dΦ : fderiv ℝ (cutWallCoordinates F i ν hs tube j b) x = U'.prod V' :=
    (ht'.prodMk hv').fderiv
  have uN : U' N=1 := unit
  have uJ : U' J=0 := zero
  have vJ : V' J ≠ 0 := by
    simp only [V',smul_apply,neg_apply,innerSL_apply_apply,real_inner_smul_left,inner_add_left,
      smul_eq_mul,zero,mul_zero,add_zero]
    exact mul_ne_zero (inv_ne_zero hb.ne') (neg_ne_zero.mpr (mul_ne_zero (by norm_num) nonzero))
  rw [dΦ]
  rintro ⟨a,z⟩
  refine ⟨a • N + ((z-a*V' N)/V' J) • J,Prod.ext ?_ ?_⟩
  · change U' _=a
    simp [map_add,map_smul,uN,uJ]
  · change V' _=z
    simp only [map_add,map_smul,smul_eq_mul]
    field_simp
    ring

theorem cut_wall_submersion {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool) (x : Ambient d)
    (h1 : |(cutWallCoordinates F i ν hs tube j b x).1| ≤ b/12)
    (h2 : |(cutWallCoordinates F i ν hs tube j b x).2| ≤ b/32) :
    x∈thickening s (F.boundaryMap '' rim i j) ∧
      Surjective (fderiv ℝ (cutWallCoordinates F i ν hs tube j b) x) :=
  cut_wall_submersion_wide F i ν hs tube H j x h1
    ⟨by linarith [(abs_le.mp h2).1,H.hb],(abs_le.mp h2).2⟩

private theorem projection_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ × ℝ} {Ω : Set E} (op : IsOpen Ω) (sf : ContDiffOn ℝ ∞ f Ω) {x : E} (hx : x∈Ω)
    (surj : Surjective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E ((ℝ × ℝ) × (fderiv ℝ f x).ker), x∈e.source ∧
      (∀ z,(e z).1=f z) ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let L := fderiv ℝ f x
  have strict := (sf.contDiffAt (op.mem_nhds hx)).hasStrictFDerivAt (by simp)
  have onto : L.range=⊤ := LinearMap.range_eq_top.mpr surj
  let comp := L.ker_closedComplemented_of_finiteDimensional_range
  let D := strict.implicitFunctionDataOfComplemented f L onto comp
  let g := D.prodFun
  have sg : ContDiffOn ℝ ∞ g Ω :=
    sf.prodMk (((Classical.choose comp).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  let U := Ω ∩ (fderiv ℝ g) ⁻¹' {A | A.IsInvertible}
  have openU : IsOpen U := (sg.fderiv_of_isOpen op (m:=0) (by simp)).continuousOn.isOpen_inter_preimage op
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let e₀ := D.toOpenPartialHomeomorph
  let e := e₀.restr U
  have dom : e.source=e₀.source ∩ U := e₀.restr_source' U openU
  have eq : (e : E → _) = g := rfl
  have sub : e.source⊆Ω := fun y hy => ((dom ▸ hy).2).1
  refine ⟨e,dom ▸ ⟨D.pt_mem_toOpenPartialHomeomorph_source,hx,D.isInvertible_fderiv_prodFun⟩,
    fun _ => rfl,eq ▸ sg.mono sub,?_⟩
  intro y hy
  obtain ⟨B,hB⟩ := ((dom ▸ e.map_target hy).2).2
  have atx := sg.contDiffAt (op.mem_nhds (sub (e.map_target hy)))
  apply (e.contDiffAt_symm hy (f₀':=B) ?_ (eq ▸ atx)).contDiffWithinAt
  rw [eq,hB]
  exact (atx.differentiableAt (by simp)).hasFDerivAt

/-- A smooth local product chart in which both physical rounding functions
are literally their two planar defining functions. The remaining coordinates
run along the common levels. -/
theorem cut_wall_chart {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool) (x : Ambient d)
    (h1 : |(cutWallCoordinates F i ν hs tube j b x).1| ≤ b/12)
    (h2 : |(cutWallCoordinates F i ν hs tube j b x).2| ≤ b/32) :
    let f := cutWallCoordinates F i ν hs tube j b
    ∃ e : OpenPartialHomeomorph (Ambient d) ((ℝ × ℝ) × (fderiv ℝ f x).ker), x∈e.source ∧
      (∀ z,(e z).1=f z) ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨mem,reg⟩ := cut_wall_submersion F i ν hs tube H j x h1 h2
  exact projection_chart isOpen_thickening (cut_coords_smooth F i ν hs tube H j) mem reg

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_wall_chart
