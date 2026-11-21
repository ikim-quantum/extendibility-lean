import ExtendibilityPaper.SectionNine.ReverseCompletedArmTamenessReach
import ExtendibilityPaper.Geometry.SmoothDiskEquatorDistance
import ExtendibilityPaper.Geometry.NearestPointAnnulus
import ExtendibilityPaper.Geometry.NearestPointReach

/-! # Holes of the completed arms between two metric bounds

The hole of a completed arm of Theorem 9.13 is cut out of the closed slab of
thickness `a` about the boundary sphere by a wall. Here the wall is a level
of the distance to the near patch. The sharp hole is
`{x | dist(x,∂F) ≤ a, dist(x,near patch) ≤ c}`, and a hole is admissible if
it lies between the sharp holes of two wall radii `c₁ ≤ c₂` with
`a + δ ≤ c₁` and `c₂ < 2a`. For two admissible holes that are images of
smooth disks, the two completed arms hold with separation `δ`. No
stereographic cap and no cap control enters.

The wall function is the squared distance to the near patch minus `c^2`.
Under tameness of the boundary and reach `R` of the equator its derivative
at `x` is twice the inner product with the displacement from the nearest
point of the patch, its gradient has norm `2c` on the wall, and the
derivative is `2`-Lipschitz on the closed tube of radius `R/2`. Inside the
slab the wall lies on the level `c` of the distance to the equator. At a point
of the slab below the equator whose distance `t` to the boundary satisfies
`9a/16 ≤ t`, the gradients of the wall and of the squared distance to the
lower patch have a common ascent direction with rates `dist(x,upper)` and
`t`. The zero sublevel of the smooth maximum of the wall function and of any
slab function lies between the sharp holes of radii `sqrt(c^2 - 3η/2)` and
`c`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmHeightWall
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseCompletedArmTameness

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

section Sandwich
variable (n : Ambient d) (hn : ‖n‖ = 1)

/-- The sharp hole of thickness `a` and wall radius `c` about the pole `n`. -/
def metricHole (a c : ℝ) : Set (Ambient d) :=
  cthickening a (range F.boundaryMap) ∩ {x | infDist x (nearPatch F n) ≤ c}

/-- A hole between the sharp holes of wall radii `c₁` and `c₂`. -/
structure MetricSandwich (a c₁ c₂ : ℝ) (H : Set (Ambient d)) : Prop where
  inner : metricHole F n a c₁ ⊆ H
  outer : H ⊆ metricHole F n a c₂

theorem metricHole_sandwich (a c : ℝ) : MetricSandwich F n a c c (metricHole F n a c) :=
  ⟨subset_rfl,subset_rfl⟩

theorem range_subset_patches : range F.boundaryMap ⊆ nearPatch F n ∪ farPatch F n := by
  rintro _ ⟨p,rfl⟩
  rcases le_total 0 ⟪n,p.val⟫_ℝ with h | h
  · exact Or.inl ⟨p,h,rfl⟩
  · exact Or.inr ⟨p,h,rfl⟩

variable {a δ c₁ c₂ : ℝ} {H : Set (Ambient d)}

/-- Outside an admissible hole the collar is closer to the far patch by
more than `δ`. -/
theorem metric_gap (hδ : 0 ≤ δ) (hc : a + δ ≤ c₁) (S : MetricSandwich F n a c₁ c₂ H) :
    ∀ x ∈ collar F a \ H, infDist x (farPatch F n) + δ < infDist x (nearPatch F n) := by
  rintro x ⟨hx,hxH⟩
  have hnear : c₁ < infDist x (nearPatch F n) := by
    by_contra hcon
    exact hxH (S.inner ⟨thickening_subset_cthickening a _ hx,not_lt.mp hcon⟩)
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  rcases range_subset_patches F n hy with h | h
  · have h1 : infDist x (nearPatch F n) ≤ dist x y := infDist_le_dist_of_mem h
    linarith
  · have h1 : infDist x (farPatch F n) ≤ dist x y := infDist_le_dist_of_mem h
    linarith

include hn in
/-- An admissible hole stays within `2a` of the near patch. -/
theorem metric_near (hc : c₂ < 2*a) (S : MetricSandwich F n a c₁ c₂ H) :
    collar F a ∩ H ⊆ thickening (2*a) (nearPatch F n) := by
  rintro x ⟨_,hxH⟩
  exact (mem_thickening_iff_infDist_lt (nearPatch_nonempty F n hn)).mpr
    ((S.outer hxH).2.trans_lt hc)

theorem metric_subset_cthickening (S : MetricSandwich F n a c₁ c₂ H) :
    H ⊆ cthickening a (range F.boundaryMap) := fun _ hx => (S.outer hx).1

theorem infDist_le_of_mem_cthickening (ha : 0 ≤ a) {x : Ambient d}
    (hx : x ∈ cthickening a (range F.boundaryMap)) : infDist x (range F.boundaryMap) ≤ a :=
  ENNReal.toReal_le_of_le_ofReal ha (mem_cthickening_iff.mp hx)

variable (normal : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

local notation "Tube" => WorkingCollar.normalTube F.toImmersedRegion normal

include hn hTube in
/-- The interior of an admissible hole lies in the open collar. -/
theorem interior_metric_subset_collar (ha : 0 < a) (haR : a < R)
    (S : MetricSandwich F n a c₁ c₂ H) : interior H ⊆ collar F a := by
  intro x hx
  have hR : 0 < R := ha.trans haR
  have hbound : ∀ y ∈ H, infDist y (range F.boundaryMap) ≤ a := fun y hy =>
    infDist_le_of_mem_cthickening F ha.le (S.outer hy).1
  have hxR : x ∈ collar F R :=
    cthickening_subset_thickening' hR haR _ (S.outer (interior_subset hx)).1
  rw [collar_eq_tube F normal R] at hxR
  obtain ⟨⟨p,t⟩,⟨_,ht⟩,rfl⟩ := hxR
  change Tube (p,t) ∈ interior H at hx
  change Tube (p,t) ∈ collar F a
  have htle : |t| ≤ a := by
    have h := hbound _ (interior_subset hx)
    rwa [tube_infDist F normal hTube p t (abs_lt.mpr ht)] at h
  by_cases hlt : |t| < a
  · rw [collar_eq_tube F normal a]
    exact ⟨(p,t),⟨mem_univ _,abs_lt.mp hlt⟩,rfl⟩
  · exfalso
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    set m := min (ε/2) ((R-a)/2) with hm
    have hm0 : 0 < m := lt_min (half_pos hε) (by linarith)
    have hmε : m < ε := (min_le_left _ _).trans_lt (by linarith)
    have hmR : a + m < R := by
      have := min_le_right (ε/2) ((R-a)/2)
      linarith
    have hta : |t| = a := le_antisymm htle (not_lt.mp hlt)
    have step (t' : ℝ) (habs : |t'| = a + m) (hdist : |t' - t| = m) : False := by
      have hy : Tube (p,t') ∈ H := by
        apply hball
        rw [mem_ball, dist_eq_norm]
        change ‖F.boundaryMap p + t' • normal.map p - (F.boundaryMap p + t • normal.map p)‖ < ε
        rw [show F.boundaryMap p + t' • normal.map p - (F.boundaryMap p + t • normal.map p) =
          (t' - t) • normal.map p by rw [sub_smul]; abel, norm_smul, normal.norm_one,
          Real.norm_eq_abs, mul_one, hdist]
        exact hmε
      have h1 := hbound _ hy
      rw [tube_infDist F normal hTube p t' (by rw [habs]; exact hmR), habs] at h1
      linarith
    rcases abs_eq (by linarith : (0:ℝ) ≤ a) |>.mp hta with h | h
    · refine step (a + m) (abs_of_pos (by linarith)) ?_
      rw [h, add_sub_cancel_left, abs_of_pos hm0]
    · refine step (-(a + m)) (by rw [abs_neg, abs_of_pos (by linarith)]) ?_
      rw [h, show -(a + m) - -a = -m by ring, abs_neg, abs_of_pos hm0]

end Sandwich

section Assembly
variable (normal : F.toImmersedRegion.UnitNormal) (i : Fin d)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {a δ c₁ c₂ c₃ c₄ : ℝ}

local notation "e" => EuclideanSpace.single i (1:ℝ)

include hTube in
/-- Both completed arms for any two smooth disks that are admissible holes
about the two poles. The separation `δ` is limited only by `a + δ ≤ c₁`
and `a + δ ≤ c₃`. -/
theorem completedArms_of_metricSandwich (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R) (hδ : 0 < δ)
    (hu₁ : a + δ ≤ c₁) (hu₂ : c₂ < 2*a) (hl₁ : a + δ ≤ c₃) (hl₂ : c₄ < 2*a)
    (Gu Gl : SmoothDiskEmbedding d)
    (Su : MetricSandwich F (e : Ambient d) a c₁ c₂ Gu.image)
    (Sl : MetricSandwich F (-(e : Ambient d)) a c₃ c₄ Gl.image) :
    ∃ q : Configuration (Ambient d), CompletedArms F i a δ
      (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R/4) hc) q Gu Gl := by
  have haR : a < R := by linarith
  have haR4 : a ≤ R/4 := by linarith
  have hB : ∀ x ∈ collar F a \ Gu.image, patchDifference F i x < -δ := by
    intro x hx
    have h := metric_gap F (e : Ambient d) hδ.le hu₁ Su x hx
    rw [farPatch_pole, nearPatch_pole] at h
    unfold patchDifference
    linarith
  have hD : ∀ x ∈ collar F a \ Gl.image, δ < patchDifference F i x := by
    intro x hx
    have h := metric_gap F (-(e : Ambient d)) hδ.le hl₁ Sl x hx
    rw [farPatch_neg_pole, nearPatch_neg_pole] at h
    unfold patchDifference
    linarith
  have cover : collar F a ⊆ Gu.image ∪ Gl.image := by
    intro x hx
    by_contra hcon
    rw [mem_union, not_or] at hcon
    linarith [hB x ⟨hx,hcon.1⟩, hD x ⟨hx,hcon.2⟩]
  let q := armConfiguration F i a Gu.image Gl.image cover
  have hsep := armConfiguration_separated F i cover hB hD
  have hcut := armConfiguration_occupiedCut F i cover hB hD ha haR4 normal hR hTube hc
  have hup : collar F a ∩ Gu.image ⊆ thickening (2*a) (F.upperPatch i) := by
    rw [← nearPatch_pole]
    exact metric_near F (e : Ambient d) (norm_pole i) hu₂ Su
  have hlo : collar F a ∩ Gl.image ⊆ thickening (2*a) (F.lowerPatch i) := by
    rw [← nearPatch_neg_pole]
    exact metric_near F (-(e : Ambient d)) (norm_neg_pole i) hl₂ Sl
  have hsupp : q.support = (F.configuration i a).support := armConfiguration_support F i cover
  have hcollar : collar F a ⊆ q.support := by
    rw [hsupp, F.configuration_support i a]
    exact subset_union_right
  have hclosed : cthickening a (range F.boundaryMap) ⊆ closure q.support := by
    rw [← closure_thickening ha]
    exact closure_mono hcollar
  have hintu : interior Gu.image ⊆ collar F a :=
    interior_metric_subset_collar F (e : Ambient d) (norm_pole i) normal hTube ha haR Su
  have hintl : interior Gl.image ⊆ collar F a :=
    interior_metric_subset_collar F (-(e : Ambient d)) (norm_neg_pole i) normal hTube ha haR Sl
  refine ⟨q,?_⟩
  exact {
    core := rfl
    support := hsupp
    stronger := armConfiguration_stronger F i cover (by linarith) hup hlo
    separated := hsep
    occupied := hcut
    overlap := hcut.closed_overlap (by positivity) (fun x hx y hy => by
      have h := hsep x hx y hy
      linarith)
    upper_trace := (armConfiguration_discardedSide F i cover).symm
    lower_trace := (armConfiguration_input F i cover).symm
    upper_hole := (metric_subset_cthickening F (e : Ambient d) Su).trans hclosed
    lower_hole := (metric_subset_cthickening F (-(e : Ambient d)) Sl).trans hclosed
    upper_interior := hintu.trans hcollar
    lower_interior := hintl.trans hcollar
    lower_arm := fun Y hY => completedArm_lower F i cover hintu hY
    upper_arm := fun Y hY => completedArm_upper F i cover hintl hY }

end Assembly

section PatchWall
variable {S : Set (Ambient d)} {c : ℝ}

/-- The wall function of radius `c` about a set: squared distance minus
`c^2`. -/
def patchWall (S : Set (Ambient d)) (c : ℝ) (x : Ambient d) : ℝ := infDist x S ^ 2 - c ^ 2

theorem patchWall_nonpos_iff (hc : 0 ≤ c) (x : Ambient d) :
    patchWall S c x ≤ 0 ↔ infDist x S ≤ c := by
  unfold patchWall
  rw [sub_nonpos, sq_le_sq₀ infDist_nonneg hc]

theorem patchWall_eq_zero_iff (hc : 0 ≤ c) (x : Ambient d) :
    patchWall S c x = 0 ↔ infDist x S = c := by
  unfold patchWall
  rw [sub_eq_zero, sq_eq_sq₀ infDist_nonneg hc]

/-- The sharp hole is cut out of the closed slab by the sublevel of the
wall function. -/
theorem metricHole_eq_sublevel (n : Ambient d) (a : ℝ) (hc : 0 ≤ c) :
    metricHole F n a c =
      cthickening a (range F.boundaryMap) ∩ {x | patchWall (nearPatch F n) c x ≤ 0} := by
  ext x
  change _ ∧ infDist x (nearPatch F n) ≤ c ↔ _ ∧ patchWall (nearPatch F n) c x ≤ 0
  rw [patchWall_nonpos_iff hc]

/-- The closed slab is the sublevel of the wall function of the boundary. -/
theorem slab_eq_sublevel (n : Ambient d) (hn : ‖n‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    cthickening a (range F.boundaryMap) = {x | patchWall (range F.boundaryMap) a x ≤ 0} := by
  have hne : (range F.boundaryMap).Nonempty :=
    (nearPatch_nonempty F n hn).mono (nearPatch_subset F n)
  ext x
  change _ ↔ patchWall (range F.boundaryMap) a x ≤ 0
  rw [patchWall_nonpos_iff ha]
  constructor
  · exact infDist_le_of_mem_cthickening F ha
  · intro h
    obtain ⟨y,hy,hxy⟩ := (isCompact_range F.boundaryMap.contMDiff.continuous).exists_infDist_eq_dist
      hne x
    exact mem_cthickening_of_dist_le x y a _ hy (hxy ▸ h)

/-- On a sublevel of the distance the wall function is Lipschitz. -/
theorem patchWall_lipschitzOn (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith ⟨2*r,by positivity⟩ (patchWall S c) {x | infDist x S ≤ r} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : infDist x S ≤ r := hx
  have hy' : infDist y S ≤ r := hy
  have h1 : |infDist x S - infDist y S| ≤ dist x y := by
    rw [abs_le]
    constructor
    · have := infDist_le_infDist_add_dist (s := S) (x := y) (y := x)
      rw [dist_comm y x] at this
      linarith
    · have := infDist_le_infDist_add_dist (s := S) (x := x) (y := y)
      linarith
  have h2 : |infDist x S + infDist y S| ≤ 2*r := by
    rw [abs_of_nonneg (add_nonneg infDist_nonneg infDist_nonneg)]
    linarith
  rw [Real.dist_eq]
  change |infDist x S ^ 2 - c ^ 2 - (infDist y S ^ 2 - c ^ 2)| ≤ 2*r * dist x y
  rw [show infDist x S ^ 2 - c ^ 2 - (infDist y S ^ 2 - c ^ 2) =
    (infDist x S + infDist y S) * (infDist x S - infDist y S) by ring, abs_mul]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

variable (hS : IsCompact S) {R : ℝ} (hreach : HasReach S R)

include hS hreach in
/-- The derivative of the wall function is twice the inner product with
the displacement from the nearest point. -/
theorem patchWall_hasFDerivAt (c : ℝ) {x : Ambient d} (hx : x ∈ thickening R S) :
    HasFDerivAt (patchWall S c)
      ((2:ℝ) • innerSL ℝ (x - (NearestPoint.map hS R ⟨x,hx⟩).val)) x :=
  (NearestPoint.hasFDerivAt_infDist_sq hS R hreach hx).sub_const (c^2)

include hS hreach in
theorem patchWall_fderiv_eq (c : ℝ) (x : Ambient d) :
    fderiv ℝ (patchWall S c) x = fderiv ℝ (fun z : Ambient d => infDist z S ^ 2) x :=
  fderiv_sub_const (c^2)

include hS hreach in
/-- The gradient of the wall function has norm twice the distance. -/
theorem patchWall_norm_fderiv (c : ℝ) {x : Ambient d} (hx : x ∈ thickening R S) :
    ‖fderiv ℝ (patchWall S c) x‖ = 2 * infDist x S := by
  rw [patchWall_fderiv_eq hS hreach]
  exact NearestPoint.norm_fderiv_infDist_sq hS R hreach hx

include hS hreach in
/-- On the wall the gradient has norm `2c`. -/
theorem patchWall_norm_fderiv_level (hc : 0 ≤ c) {x : Ambient d} (hx : x ∈ thickening R S)
    (h0 : patchWall S c x = 0) : ‖fderiv ℝ (patchWall S c) x‖ = 2 * c := by
  rw [patchWall_norm_fderiv hS hreach c hx, (patchWall_eq_zero_iff hc x).mp h0]

include hS hreach in
/-- The derivative of the wall function is `2`-Lipschitz on the closed tube
of half the reach. -/
theorem patchWall_fderiv_lipschitzOn (c : ℝ) (hR : 0 < R) :
    LipschitzOnWith 2 (fderiv ℝ (patchWall S c)) (cthickening (R/2) S) := by
  have h := NearestPoint.lipschitzOnWith_fderiv_infDist_sq hS R hR hreach
  have he : fderiv ℝ (patchWall S c) = fderiv ℝ (fun z : Ambient d => infDist z S ^ 2) :=
    funext (patchWall_fderiv_eq hS hreach c)
  rwa [he]

include hS hreach in
/-- The reach inequality for two displacements from a point of the tube:
one to its nearest point `y` and one to any other point `q` of the set. -/
theorem inner_displacements_ge (hR : 0 < R) {x y q : Ambient d} (hx : x ∈ thickening R S)
    (hy : y ∈ S) (hxy : dist x y = infDist x S) (hq : q ∈ S) :
    dist x y ^ 2 - dist x y / (2*R) * (dist x q + dist x y)^2 ≤ ⟪x - q, x - y⟫_ℝ := by
  have h := NearestPoint.proximal_inequality_of_reach hS R hR hreach hx hy hxy hq
  have hn : ‖q - y‖ ≤ dist x q + dist x y := by
    rw [← dist_eq_norm]
    exact dist_triangle_left q y x
  have hn2 : ‖q - y‖^2 ≤ (dist x q + dist x y)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcoef : 0 ≤ dist x y / (2*R) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hn2 hcoef
  have he : ⟪x - q, x - y⟫_ℝ = dist x y ^ 2 - ⟪x - y, q - y⟫_ℝ := by
    rw [show x - q = (x - y) - (q - y) by abel, inner_sub_left, real_inner_self_eq_norm_sq,
      dist_eq_norm, real_inner_comm (x - y) (q - y)]
  rw [he]
  linarith

end PatchWall

section Equator
variable (i : Fin d) {R : ℝ}

theorem lowerPatch_nonempty : (F.lowerPatch i).Nonempty := by
  rw [← nearPatch_neg_pole]
  exact nearPatch_nonempty F _ (norm_neg_pole i)

theorem upperPatch_nonempty : (F.upperPatch i).Nonempty := by
  rw [← nearPatch_pole]
  exact nearPatch_nonempty F _ (norm_pole i)

/-- Below the equator the distance to the upper patch is the distance to
the equator. -/
theorem infDist_equator_eq_upper (htame : F.IsTameBoundary R) {x : Ambient d}
    (hl : infDist x (F.lowerPatch i) ≤ infDist x (F.upperPatch i))
    (hu : infDist x (F.upperPatch i) < R) :
    infDist x (F.equator i) = infDist x (F.upperPatch i) := by
  have hxU : x ∈ thickening R (F.upperPatch i) :=
    (mem_thickening_iff_infDist_lt (upperPatch_nonempty F i)).mpr hu
  have hxL : x ∈ thickening R (F.lowerPatch i) :=
    (mem_thickening_iff_infDist_lt (lowerPatch_nonempty F i)).mpr (hl.trans_lt hu)
  rw [F.infDist_equator_eq_max i htame ⟨hxL,hxU⟩, max_eq_right hl]

/-- Below the equator the nearest point of the upper patch lies on the
equator. -/
theorem nearest_upper_mem_equator (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {x q : Ambient d} (hl : infDist x (F.lowerPatch i) ≤ infDist x (F.upperPatch i))
    (hu : infDist x (F.upperPatch i) < R) (hq : q ∈ F.upperPatch i)
    (hxq : dist x q = infDist x (F.upperPatch i)) : q ∈ F.equator i := by
  have hxU : x ∈ thickening R (F.upperPatch i) :=
    (mem_thickening_iff_infDist_lt (upperPatch_nonempty F i)).mpr hu
  have hxL : x ∈ thickening R (F.lowerPatch i) :=
    (mem_thickening_iff_infDist_lt (lowerPatch_nonempty F i)).mpr (hl.trans_lt hu)
  have hmax := infDist_equator_eq_upper F i htame hl hu
  have hxE : x ∈ thickening R (F.equator i) := by
    rw [← F.thickening_lowerPatch_inter_upperPatch i htame le_rfl]
    exact ⟨hxL,hxU⟩
  obtain ⟨z,hz,_⟩ := mem_thickening_iff.mp hxE
  obtain ⟨q',hq',hd⟩ := (F.isCompact_equator i).exists_infDist_eq_dist ⟨z,hz⟩ x
  have huniq := F.upperPatch_hasReach i htame hΓ x hxU
  have he : q = q' := huniq.unique ⟨hq,hxq⟩
    ⟨F.equator_subset_upperPatch i hq',by rw [← hd, hmax]⟩
  exact he ▸ hq'

/-- Inside the open slab of thickness `a ≤ c`, the wall of radius `c` about
the upper patch lies on the level `c` of the distance to the equator. -/
theorem wall_subset_equator_level (htame : F.IsTameBoundary R) {a c : ℝ} (hac : a ≤ c)
    (hcR : c < R) {x : Ambient d} (hx : x ∈ collar F a)
    (hU : infDist x (F.upperPatch i) = c) : infDist x (F.equator i) = c := by
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  rw [← F.lowerPatch_union_upperPatch i] at hy
  have hl : infDist x (F.lowerPatch i) < a := by
    rcases hy with h | h
    · exact (infDist_le_dist_of_mem h).trans_lt hxy
    · have := infDist_le_dist_of_mem (x := x) h
      linarith
  rw [infDist_equator_eq_upper F i htame (by linarith) (by linarith), hU]

/-- The common ascent direction of the wall and of the lower face of the
slab. At a point below the equator at distance `t` from the lower patch,
with `9a/16 ≤ t ≤ a` and distance at most `2a` from the upper patch, some
direction of norm at most one increases the wall function at rate
`dist(x,upper patch)` and the squared distance to the lower patch at rate
`t`. -/
theorem exists_common_ascent (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {a c s : ℝ} (ha : 0 < a) (h8 : 8*a ≤ R) {x : Ambient d}
    (hlo : 9/16*a ≤ infDist x (F.lowerPatch i)) (hla : infDist x (F.lowerPatch i) ≤ a)
    (hlu : infDist x (F.lowerPatch i) ≤ infDist x (F.upperPatch i))
    (hu2 : infDist x (F.upperPatch i) ≤ 2*a) :
    ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      infDist x (F.upperPatch i) ≤ fderiv ℝ (patchWall (F.upperPatch i) c) x u ∧
      infDist x (F.lowerPatch i) ≤ fderiv ℝ (patchWall (F.lowerPatch i) s) x u := by
  have hR : 0 < R := by linarith
  set t := infDist x (F.lowerPatch i) with ht
  set D := infDist x (F.upperPatch i) with hD
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) hlo
  have hD0 : 0 < D := ht0.trans_le hlu
  have hreachL := F.lowerPatch_hasReach i htame hΓ
  have hreachU := F.upperPatch_hasReach i htame hΓ
  have hxU : x ∈ thickening R (F.upperPatch i) :=
    (mem_thickening_iff_infDist_lt (upperPatch_nonempty F i)).mpr (by linarith)
  have hxL : x ∈ thickening R (F.lowerPatch i) :=
    (mem_thickening_iff_infDist_lt (lowerPatch_nonempty F i)).mpr (by linarith)
  set y := (NearestPoint.map (F.isCompact_lowerPatch i) R ⟨x,hxL⟩).val with hy
  set q := (NearestPoint.map (F.isCompact_upperPatch i) R ⟨x,hxU⟩).val with hq
  have hyS : y ∈ F.lowerPatch i := (NearestPoint.map (F.isCompact_lowerPatch i) R ⟨x,hxL⟩).property
  have hqS : q ∈ F.upperPatch i := (NearestPoint.map (F.isCompact_upperPatch i) R ⟨x,hxU⟩).property
  have hxy : dist x y = t := NearestPoint.map_dist (F.isCompact_lowerPatch i) R ⟨x,hxL⟩
  have hxq : dist x q = D := NearestPoint.map_dist (F.isCompact_upperPatch i) R ⟨x,hxU⟩
  have hqE : q ∈ F.equator i :=
    nearest_upper_mem_equator F i htame hΓ hlu (by linarith) hqS hxq
  have hinner := inner_displacements_ge (F.isCompact_lowerPatch i) hreachL hR hxL hyS hxy
    (F.equator_subset_lowerPatch i hqE)
  rw [hxy, hxq] at hinner
  have hpos : 0 ≤ ⟪x - q, x - y⟫_ℝ := by
    have h1 : (D + t)^2 ≤ (3*a)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : t/(2*R) ≤ t/(16*a) := div_le_div_of_nonneg_left ht0.le (by positivity) (by linarith)
    have h3 : t/(2*R)*(D + t)^2 ≤ t/(16*a)*(3*a)^2 :=
      mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : t/(16*a)*(3*a)^2 = t*(9/16*a) := by field_simp; ring
    nlinarith
  have hnq : ‖x - q‖ = D := by rw [← dist_eq_norm, hxq]
  have hny : ‖x - y‖ = t := by rw [← dist_eq_norm, hxy]
  refine ⟨(1/2:ℝ) • (D⁻¹ • (x - q) + t⁻¹ • (x - y)),?_,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h1 : ‖D⁻¹ • (x - q)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD0), hnq, inv_mul_cancel₀ hD0.ne']
    have h2 : ‖t⁻¹ • (x - y)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), hny, inv_mul_cancel₀ ht0.ne']
    have h3 := norm_add_le (D⁻¹ • (x - q)) (t⁻¹ • (x - y))
    linarith
  · rw [(patchWall_hasFDerivAt (F.isCompact_upperPatch i) hreachU c hxU).fderiv]
    change D ≤ 2 * ⟪x - q, (1/2:ℝ) • (D⁻¹ • (x - q) + t⁻¹ • (x - y))⟫_ℝ
    rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hnq]
    have h1 : D⁻¹ * D^2 = D := by field_simp
    have h2 : 0 ≤ t⁻¹ * ⟪x - q, x - y⟫_ℝ := mul_nonneg (inv_nonneg.mpr ht0.le) hpos
    rw [h1]
    linarith
  · rw [(patchWall_hasFDerivAt (F.isCompact_lowerPatch i) hreachL s hxL).fderiv]
    change t ≤ 2 * ⟪x - y, (1/2:ℝ) • (D⁻¹ • (x - q) + t⁻¹ • (x - y))⟫_ℝ
    rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hny, real_inner_comm (x - q) (x - y)]
    have h1 : t⁻¹ * t^2 = t := by field_simp
    have h2 : 0 ≤ D⁻¹ * ⟪x - q, x - y⟫_ℝ := mul_nonneg (inv_nonneg.mpr hD0.le) hpos
    rw [h1]
    linarith

end Equator

section Rounding
variable (n : Ambient d) (hn : ‖n‖ = 1)

/-- The zero sublevel of the smooth maximum of the wall function of radius
`c` and of a slab function is an admissible hole between the wall radii
`sqrt(c^2 - 3η/2)` and `c`. -/
theorem roundedMax_sandwich {η a c : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hηc : 3/2*η ≤ c^2)
    {V : Ambient d → ℝ} (hV : {x | V x ≤ 0} = cthickening a (range F.boundaryMap)) :
    MetricSandwich F n a (Real.sqrt (c^2 - 3/2*η)) c
      {x | roundedMax η (patchWall (nearPatch F n) c) V x ≤ 0} := by
  constructor
  · rintro x ⟨hxa,hxc⟩
    have hVx : V x ≤ 0 := by
      have : x ∈ {x | V x ≤ 0} := by rw [hV]; exact hxa
      exact this
    have hW : patchWall (nearPatch F n) c x ≤ -(3/2*η) := by
      have hxc' : infDist x (nearPatch F n) ≤ Real.sqrt (c^2 - 3/2*η) := hxc
      have h := pow_le_pow_left₀ infDist_nonneg hxc' 2
      rw [Real.sq_sqrt (by linarith)] at h
      unfold patchWall
      linarith
    change smoothMaximum η (patchWall (nearPatch F n) c x) (V x) ≤ 0
    by_cases h : η ≤ |patchWall (nearPatch F n) c x - V x|
    · rw [smoothMaximum_eq_max hη h]
      exact max_le (by linarith) hVx
    · have h2 := smoothMaximum_le_max_add hη (patchWall (nearPatch F n) c x) (V x)
      have h3 := abs_lt.mp (not_le.mp h)
      have hm : max (patchWall (nearPatch F n) c x) (V x) ≤ -(η/2) :=
        max_le (by linarith) (by linarith [h3.1])
      linarith
  · intro x hx
    have hx' : smoothMaximum η (patchWall (nearPatch F n) c x) (V x) ≤ 0 := hx
    have hmax := max_le_smoothMaximum hη (patchWall (nearPatch F n) c x) (V x)
    have hVx : V x ≤ 0 := (le_max_right _ _).trans (hmax.trans hx')
    have hWx : patchWall (nearPatch F n) c x ≤ 0 := (le_max_left _ _).trans (hmax.trans hx')
    refine ⟨?_,(patchWall_nonpos_iff hc x).mp hWx⟩
    rw [← hV]
    exact hVx

end Rounding

end ExtendibilityPaper.SectionNine.ReverseArmHeightWall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.metric_gap,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.metric_near,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.interior_metric_subset_collar,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.completedArms_of_metricSandwich,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.metricHole_eq_sublevel,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.slab_eq_sublevel,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.patchWall_lipschitzOn,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.patchWall_hasFDerivAt,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.patchWall_norm_fderiv_level,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.patchWall_fderiv_lipschitzOn,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.inner_displacements_ge,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.nearest_upper_mem_equator,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.wall_subset_equator_level,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.exists_common_ascent,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.roundedMax_sandwich] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.completedArms_of_metricSandwich
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.exists_common_ascent
