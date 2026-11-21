import ExtendibilityPaper.SectionNine.MergingPhysicalRimWindow

/-! # Uniform neighborhoods of the physical cap-side rounding strip -/

noncomputable section
open Set Metric
open scoped ContDiff Manifold InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

omit [NeZero d] in
private theorem distance_change (S : Set (Ambient d)) (x y : Ambient d) :
    |infDist y S - infDist x S| ≤ dist y x := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (lipschitz_infDist_pt S).dist_le_mul y x

/-- A closed ball of radius b/512 around any cap-side point of the two-sided
transition strip stays in the chart for the physical fillet. -/
theorem closedBall_subset_rimWindow {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool)
    {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (top : |n-b/2| ≤ b/64)
    (wall : |seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (WorkingCollar.normalTube F.toImmersedRegion outN (q,n))| ≤ b/64) :
    closedBall (WorkingCollar.normalTube F.toImmersedRegion outN (q,n)) (b/512) ⊆
      rimWindow F i ν hs tube j b := by
  let x := WorkingCollar.normalTube F.toImmersedRegion outN (q,n)
  let Γ := F.boundaryMap '' rim i j
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨nlo,nhi⟩ := abs_le.mp top
  have npos : 0 < n := by linarith
  have ns : |n| < s := by rw [abs_of_pos npos]; linarith
  have height : F.signedNormalHeight outN outTube x = n :=
    F.signedNormalHeight_normalTube outN outTube q n ns
  have dx : infDist x F.image = n := (F.infDist_image_normalRay ν hs tube q n ns).trans
    (max_eq_right npos.le)
  have wx : |seamWall F outN outTube Γ b x| ≤ b/64 := wall
  have hi := (abs_le.mp wx).2
  have lo := (abs_le.mp wx).1
  have foot := rim_distance_of_seamWall_le F i outN outTube hs j (physical_rim_nonempty F i H.dim j)
    hb hbs q (top.trans (by linarith)) (hi.trans (by linarith))
  have margin := margin_of_rim F i outN outTube j (half_pos hb) hs (by linarith) hq
    (by linarith : 5*(b/2)/16 ≤ _) (n := n) (by rw [abs_of_pos npos]; linarith)
  change infDist x _ + (b/2)/32 ≤ infDist x _ at margin
  unfold seamWall trenchFunction at hi lo
  rw [height,le_div_iff₀ hb] at lo
  rw [height,div_le_iff₀ hb] at hi
  have rx : infDist x Γ ≤ 5*b/8 := by
    by_contra! bad
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 5*b/8) bad,
      mul_le_mul_of_nonneg_left nhi hb.le, sq_pos_of_pos hb]
  intro y hy
  have close : dist y x ≤ b/512 := hy
  have change (S : Set (Ambient d)) := abs_le.mp ((distance_change S x y).trans close)
  have cap := change (capImage F i j)
  have rest := change (coCapImage F i j)
  have rim := change Γ
  have near : infDist y Γ < 3*b/4 := by linarith [rim.2]
  have inTube : y ∈ thickening s (range F.boundaryMap) :=
    thickening_subset_of_subset s (image_subset_range _ _)
      (mem_rim_tube_of_near F i ν H (j:=j) near)
  have fy := change F.image
  rw [dx] at fy
  have pos : 0 < infDist y F.image := by linarith [fy.1]
  have dy := F.infDist_image_eq_max_outwardSignedDistance ν hs tube inTube
  change infDist y F.image = max 0 (F.signedNormalHeight outN outTube y) at dy
  have ypos : 0 < F.signedNormalHeight outN outTube y := by
    by_contra! neg
    rw [max_eq_left neg] at dy
    linarith
  rw [max_eq_right ypos.le] at dy
  rw [dy] at fy
  refine ⟨⟨by linarith [cap.2,rest.1], abs_lt.mpr ⟨?_,?_⟩, ?_⟩,near⟩
  · unfold seamTop
    linarith [fy.1]
  · unfold seamTop
    linarith [fy.2]
  · change (b^2/16 - (infDist y Γ ^ 2 - b*F.signedNormalHeight outN outTube y + b^2/4))/b < b/32
    rw [div_lt_iff₀ hb]
    have sum : infDist x Γ + infDist y Γ ≤ 2*b := by linarith [rim.2]
    have dSq : infDist x Γ ^ 2 - infDist y Γ ^ 2 ≤ (b/512)*(2*b) := by
      calc
        _ = (infDist x Γ - infDist y Γ)*(infDist x Γ + infDist y Γ) := by ring
        _ ≤ (b/512)*(2*b) := mul_le_mul (by linarith [rim.1]) sum
          (add_nonneg infDist_nonneg infDist_nonneg) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left fy.2 hb.le, sq_pos_of_pos hb]

/-- On the cap-side seam the two-sided normal collar reads the actual filleted
material. Negative offsets belong to that sheet and every positive offset misses it. -/
theorem physical_fillet_offset_mem_iff {a b c ρ : ℝ} (H : TubeData F i ν s b c)
    (j : Bool) (fit : b ≤ a) (small : c ≤ 1/64) (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384)
    {D : Set (Ambient d)} (buffer : cthickening b (capImage F i j) ⊆ D)
    (level : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {x | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ x = b/2})
    {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ} (top : |n-b/2| ≤ b/64)
    (wall : |seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (WorkingCollar.normalTube F.toImmersedRegion outN (q,n))| ≤ b/64)
    {t : ℝ} (ht : |t| < c*b/400) :
    let x := WorkingCollar.normalTube F.toImmersedRegion outN (q,n)
    let g := reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c
    let U := rimWindow F i ν hs tube j b
    let A := D \ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    let T := roundedTubeBody F i ν hs tube b c
    g x = 0 → (x + t • SmoothLevel.normal g x ∈ A ∪ T ∪ {y | g y ≤ 0} ∩ U ↔ t ≤ 0) := by
  intro x g U A T edge
  have hb := H.hb
  have strip := closedBall_subset_rimWindow F i ν hs tube H j hq top wall
  have inU : x ∈ U := strip (mem_closedBall_self (by positivity))
  have patch : x ∈ reentrantTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c :=
    ⟨edge,inU.2⟩
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have grad := reentrant_trench_gradient F outN outTube (isCompact_rimImage F i j)
    (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curv
    H.hb H.hbs H.hc0 small patch
  have unit := SmoothLevel.norm_normal g (lt_of_lt_of_le (by norm_num) grad)
  have atOffset : x + t • SmoothLevel.normal g x ∈ U := by
    apply strip
    change dist (x + t • SmoothLevel.normal g x) x ≤ b/512
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, unit, mul_one]
    nlinarith [mul_le_mul_of_nonneg_right small hb.le]
  obtain ⟨agree,_⟩ := physical_rim_fill F i ν hs tube H j fit small hρ hρw buffer level
  have mem := Set.ext_iff.mp agree (x + t • SmoothLevel.normal g x)
  change ((_ ∧ _ ∈ U) ↔ (_ ∧ _ ∈ U)) at mem
  simp only [atOffset, and_true] at mem
  rw [mem]
  change g (x + t • SmoothLevel.normal g x) ≤ 0 ↔ t ≤ 0
  have signs := reentrant_trench_collar_sign F outN outTube (isCompact_rimImage F i j)
    (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curv
    H.hb H.hbs H.hc0 small patch ht
  rcases lt_trichotomy t 0 with neg | zero | pos
  · exact iff_of_true (signs.2 neg).le neg.le
  · simp only [zero, zero_smul, add_zero, edge, le_refl]
  · exact iff_of_false (not_le.mpr (signs.1 pos)) (not_le.mpr pos)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
