import ExtendibilityPaper.SectionNine.MergingPhysicalRimBuffer

/-!
# The cap-side window of the merging bridge and its closed core

The cap-side window `faceWindow` is the open set of points with foot in the cap, outward
height within `b/32` of the top height `b/2`, and scaled wall function below `b/32`. It
has no restriction on the distance to the rim, so it contains the whole attaching disk.

Its closed core `windowCore` is cut out by the same strict cap-side condition and the
closed bounds `b/64`. The core is closed, bounded, and every closed ball of radius
`b/512` centred on it lies in the window: this is the metric buffer with which every
point of the material near the seam is admitted to the window.

On the window the three pieces of the bridge are exact scalar sets:

* the annulus `D \ interior (inner disk)` is `{0 ≤ seamTop}`,
* the tube is `{roundedTrench ≤ 0}` for the rim of this cap alone,
* both lie in the reentrant model `{reentrantTrench ≤ 0}`, which is covered by the
  annulus, the tube and the core, and the annulus and the tube meet only in the core.

The last three statements are the hypotheses under which the tube sheet and the annulus
sheet are one sheet over the core and two sheets elsewhere.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The closed core of the cap-side window. -/
def windowCore (j : Bool) (b : ℝ) : Set (Ambient d) :=
  {x | infDist x (capImage F i j) < infDist x (coCapImage F i j) ∧
    |seamTop F outN outTube b x| ≤ b/64 ∧
    seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ b/64}

theorem windowCore_subset_faceWindow (j : Bool) {b : ℝ} (hb : 0 < b) :
    windowCore F i ν hs tube j b ⊆ faceWindow F i ν hs tube j b :=
  fun _ hx => ⟨hx.1, lt_of_le_of_lt hx.2.1 (by linarith), lt_of_le_of_lt hx.2.2 (by linarith)⟩

/-- A window point lies in the normal tube of the sphere, over a foot in the cap. -/
theorem faceWindow_foot (j : Bool) {b : ℝ} (hb : 0 < b) {x : Ambient d}
    (hx : x ∈ faceWindow F i ν hs tube j b) :
    x ∈ thickening s (range F.boundaryMap) ∧ ∃ q ∈ cap i j, ∃ n : ℝ, |n| < s ∧
      WorkingCollar.normalTube F.toImmersedRegion outN (q,n) = x ∧
      F.signedNormalHeight outN outTube x = n := by
  obtain ⟨hlt, htop, _⟩ := hx
  have hxT : x ∈ thickening s (range F.boundaryMap) := by
    by_contra hnot
    have h0 : F.signedNormalHeight outN outTube x = 0 := by
      simp [SmoothDiskEmbedding.signedNormalHeight, hnot]
    rw [seamTop, h0, zero_sub, abs_neg, abs_of_pos (half_pos hb)] at htop
    linarith
  obtain ⟨q, hq, n, hn, hqx, hheight⟩ := exists_cap_foot F i j outN outTube hxT hlt
  exact ⟨hxT, q, hq, n, hn, hqx, hheight⟩

/-- The window lies within `b` of its cap. -/
theorem faceWindow_subset_thickening (j : Bool) {b : ℝ} (hb : 0 < b) :
    faceWindow F i ν hs tube j b ⊆ thickening b (capImage F i j) := by
  intro x hx
  obtain ⟨_, q, hq, n, hn, hqx, hheight⟩ := faceWindow_foot F i ν hs tube j hb hx
  have htop := hx.2.1
  rw [seamTop, hheight] at htop
  obtain ⟨lo, hi⟩ := abs_lt.mp htop
  refine mem_thickening_iff.mpr ⟨F.boundaryMap q, ⟨q, hq, rfl⟩, ?_⟩
  rw [← hqx, show dist (WorkingCollar.normalTube F.toImmersedRegion outN (q,n)) (F.boundaryMap q) = |n| from F.toImmersedRegion.normalTube_dist outN q n, abs_of_pos (by linarith)]
  linarith

omit [NeZero d] in
private theorem distance_change (S : Set (Ambient d)) (x y : Ambient d) :
    |infDist y S - infDist x S| ≤ dist y x := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (lipschitz_infDist_pt S).dist_le_mul y x

variable {b c : ℝ} (H : TubeData F i ν s b c)

include H in
/-- **The metric buffer of the window.** A closed ball of radius `b/512` around any
cap-side point with height within `b/64` of the top and wall function at most `b/64`
lies in the window. There is no lower bound on the wall function: the centre may be
anywhere on the attaching disk. -/
theorem closedBall_subset_faceWindow (j : Bool) {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (top : |n-b/2| ≤ b/64)
    (wall : seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (WorkingCollar.normalTube F.toImmersedRegion outN (q,n)) ≤ b/64) :
    closedBall (WorkingCollar.normalTube F.toImmersedRegion outN (q,n)) (b/512) ⊆
      faceWindow F i ν hs tube j b := by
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
  have hi : seamWall F outN outTube Γ b x ≤ b/64 := wall
  have foot := rim_distance_of_seamWall_le F i outN outTube hs j (physical_rim_nonempty F i H.dim j)
    hb hbs q (top.trans (by linarith)) (hi.trans (by linarith))
  have margin := margin_of_rim F i outN outTube j (half_pos hb) hs (by linarith) hq
    (by linarith : 5*(b/2)/16 ≤ _) (n := n) (by rw [abs_of_pos npos]; linarith)
  change infDist x _ + (b/2)/32 ≤ infDist x _ at margin
  unfold seamWall trenchFunction at hi
  rw [height,div_le_iff₀ hb] at hi
  intro y hy
  have close : dist y x ≤ b/512 := hy
  have change (S : Set (Ambient d)) := abs_le.mp ((distance_change S x y).trans close)
  have cap := change (capImage F i j)
  have rest := change (coCapImage F i j)
  have rim := change Γ
  have inTube : y ∈ thickening s (range F.boundaryMap) := by
    refine mem_thickening_iff.mpr ⟨F.boundaryMap q, ⟨q,rfl⟩, ?_⟩
    have hd : dist x (F.boundaryMap q) = |n| := F.toImmersedRegion.normalTube_dist outN q n
    rw [abs_of_pos npos] at hd
    linarith [dist_triangle y x (F.boundaryMap q)]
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
  refine ⟨by linarith [cap.2,rest.1], abs_lt.mpr ⟨?_,?_⟩, ?_⟩
  · unfold seamTop
    linarith [fy.1]
  · unfold seamTop
    linarith [fy.2]
  · change (b^2/16 - (infDist y Γ ^ 2 - b*F.signedNormalHeight outN outTube y + b^2/4))/b < b/32
    rw [div_lt_iff₀ hb]
    by_cases rx : infDist x Γ ≤ 5*b/8
    · have sum : infDist x Γ + infDist y Γ ≤ 2*b := by linarith [rim.2]
      have dSq : infDist x Γ ^ 2 - infDist y Γ ^ 2 ≤ (b/512)*(2*b) := by
        calc
          _ = (infDist x Γ - infDist y Γ)*(infDist x Γ + infDist y Γ) := by ring
          _ ≤ (b/512)*(2*b) := mul_le_mul (by linarith [rim.1]) sum
            (add_nonneg infDist_nonneg infDist_nonneg) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left fy.2 hb.le, sq_pos_of_pos hb]
    · have far : 319*b/512 ≤ infDist y Γ := by linarith [rim.1, not_le.mp rx]
      have sq := mul_self_le_mul_self (by positivity : 0 ≤ 319*b/512) far
      nlinarith [mul_le_mul_of_nonneg_left fy.2 hb.le, sq_pos_of_pos hb]

include H in
/-- Every point of the core has the `b/512` buffer inside the window. -/
theorem windowCore_buffer (j : Bool) {z : Ambient d} (hz : z ∈ windowCore F i ν hs tube j b) :
    closedBall z (b/512) ⊆ faceWindow F i ν hs tube j b := by
  obtain ⟨_, q, hq, n, hn, hqx, hheight⟩ := faceWindow_foot F i ν hs tube j H.hb
    (windowCore_subset_faceWindow F i ν hs tube j H.hb hz)
  have top : |n - b/2| ≤ b/64 := by
    have h := hz.2.1
    rwa [seamTop, hheight] at h
  have wall := hz.2.2
  rw [← hqx] at wall ⊢
  exact closedBall_subset_faceWindow F i ν hs tube H j hq top wall

include H in
/-- The two seam coordinates are continuous at every point of the normal tube. -/
theorem continuousAt_seam (j : Bool) {x : Ambient d}
    (hx : x ∈ thickening s (range F.boundaryMap)) :
    ContinuousAt (seamTop F outN outTube b) x ∧
      ContinuousAt (seamWall F outN outTube (F.boundaryMap '' rim i j) b) x := by
  have height := (F.contDiffAt_signedNormalHeight outN outTube
    (F.outwardNormal_curvatureBound ν hs tube H.curv) hx).continuousAt
  refine ⟨height.sub continuousAt_const, ?_⟩
  unfold seamWall trenchFunction
  fun_prop (disch := assumption)

include H in
/-- The reentrant function is continuous at every point of the normal tube. -/
theorem continuousAt_reentrantTrench (j : Bool) {x : Ambient d}
    (hx : x ∈ thickening s (range F.boundaryMap)) :
    ContinuousAt (reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c) x := by
  obtain ⟨ctop, cwall⟩ := continuousAt_seam F i ν hs tube H j hx
  have e : reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c =
      fun z => -smoothMax (c*b) (seamTop F outN outTube b z)
        (-seamWall F outN outTube (F.boundaryMap '' rim i j) b z) :=
    funext fun z => reentrantTrench_eq_neg_smoothMax F outN outTube _ b c z
  rw [e]
  exact ((contDiff_smoothMax (c*b)).continuous.continuousAt.comp (ctop.prodMk cwall.neg)).neg

include H in
/-- The core of the window is closed. -/
theorem isClosed_windowCore (j : Bool) : IsClosed (windowCore F i ν hs tube j b) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hb := H.hb
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hx (b/512) (by positivity)
  have hfw : x ∈ faceWindow F i ν hs tube j b :=
    windowCore_buffer F i ν hs tube H j hz (mem_closedBall.mpr hxz.le)
  obtain ⟨hxT, -⟩ := faceWindow_foot F i ν hs tube j hb hfw
  obtain ⟨ctop, cwall⟩ := continuousAt_seam F i ν hs tube H j hxT
  have fr := mem_closure_iff_frequently.mp hx
  refine ⟨hfw.1, ?_, ?_⟩
  · by_contra hgt
    have ev := ctop.abs.eventually (eventually_gt_nhds (not_le.mp hgt))
    obtain ⟨y, hy, hlt⟩ := (fr.and_eventually ev).exists
    exact absurd hy.2.1 (not_le.mpr hlt)
  · by_contra hgt
    have ev := cwall.eventually (eventually_gt_nhds (not_le.mp hgt))
    obtain ⟨y, hy, hlt⟩ := (fr.and_eventually ev).exists
    exact absurd hy.2.2 (not_le.mpr hlt)

include H in
/-- The core of the window is compact. -/
theorem isCompact_windowCore (j : Bool) : IsCompact (windowCore F i ν hs tube j b) :=
  (isCompact_capImage F i j).cthickening.of_isClosed_subset (isClosed_windowCore F i ν hs tube H j)
    fun _ hx => thickening_subset_cthickening _ _
      (faceWindow_subset_thickening F i ν hs tube j H.hb
        (windowCore_subset_faceWindow F i ν hs tube j H.hb hx))

include H in
/-- The reentrant material over the core is compact. -/
theorem isCompact_reentrant_inter_windowCore (j : Bool) :
    IsCompact ({x | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0} ∩
      windowCore F i ν hs tube j b) := by
  apply (isCompact_windowCore F i ν hs tube H j).of_isClosed_subset _ inter_subset_right
  apply isClosed_of_closure_subset
  intro x hx
  have hcore : x ∈ windowCore F i ν hs tube j b :=
    (isClosed_windowCore F i ν hs tube H j).closure_subset (closure_mono inter_subset_right hx)
  refine ⟨?_, hcore⟩
  obtain ⟨hxT, -⟩ := faceWindow_foot F i ν hs tube j H.hb
    (windowCore_subset_faceWindow F i ν hs tube j H.hb hcore)
  have cont := continuousAt_reentrantTrench F i ν hs tube H j (c := c) hxT
  by_contra hgt
  have ev := cont.eventually (eventually_gt_nhds (not_le.mp hgt))
  obtain ⟨y, hy, hlt⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually ev).exists
  exact absurd hy.1 (not_le.mpr hlt)

/-! ### The three pieces on the window -/

include H in
/-- **The annulus on the window.** A window point belongs to the annulus exactly when it
is on or above the top face. -/
theorem mem_annulus_iff_of_faceWindow (j : Bool) {ρ : ℝ} (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384)
    {D : Set (Ambient d)} (buffer : cthickening b (capImage F i j) ⊆ D)
    (level : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {x | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ x = b/2})
    {x : Ambient d} (hx : x ∈ faceWindow F i ν hs tube j b) :
    x ∈ D \ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) ↔
      0 ≤ seamTop F outN outTube b x := by
  obtain ⟨body, fn⟩ := faceBody_inter_faceWindow F i ν hs tube H.dim j H.hb H.hbs hρ hρw
  have hf := fn x hx
  have inD : x ∈ D := buffer (thickening_subset_cthickening _ _
    (faceWindow_subset_thickening F i ν hs tube j H.hb hx))
  have memb : x ∈ faceBody F i j (b/2) ρ (half_pos H.hb) hρ ↔ seamTop F outN outTube b x ≤ 0 := by
    have h := Set.ext_iff.mp body x
    constructor
    · intro hm
      exact (h.mp ⟨hm, hx⟩).1
    · intro hm
      exact (h.mpr ⟨hm, hx⟩).1
  constructor
  · rintro ⟨_, hout⟩
    by_contra! neg
    have edge : x ∈ frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) :=
      ⟨subset_closure (memb.mpr neg.le), hout⟩
    rw [level] at edge
    change faceFunction _ _ _ _ _ _ _ x = _ at edge
    rw [hf] at edge
    unfold seamTop at neg
    linarith
  · intro pos
    refine ⟨inD, fun inside => ?_⟩
    have nonpos := memb.mp (interior_subset inside)
    have edge : x ∈ frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) := by
      rw [level]
      change faceFunction _ _ _ _ _ _ _ x = _
      rw [hf]
      unfold seamTop at pos nonpos
      linarith
    exact edge.2 inside

include H in
/-- A window point is far from the rim of the other cap. -/
theorem faceWindow_far_other_rim (j : Bool) {x : Ambient d}
    (hx : x ∈ faceWindow F i ν hs tube j b) :
    5*b/8 ≤ infDist x (F.boundaryMap '' rim i (!j)) := by
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨_, q, hq, n, hn, hqx, hheight⟩ := faceWindow_foot F i ν hs tube j hb hx
  have htop := hx.2.1
  rw [seamTop, hheight] at htop
  obtain ⟨lo, hi⟩ := abs_lt.mp htop
  have hd : dist x (F.boundaryMap q) = n := by
    rw [← hqx, show dist (WorkingCollar.normalTube F.toImmersedRegion outN (q,n)) (F.boundaryMap q) = |n| from F.toImmersedRegion.normalTube_dist outN q n, abs_of_pos (by linarith)]
  apply (le_infDist (physical_rim_nonempty F i H.dim (!j))).mpr
  intro y hy
  have hycap := rimImage_subset_capImage F i (!j) hy
  have hsep : s ≤ dist (F.boundaryMap q) y := by
    cases j
    · exact H.sep _ ⟨q, hq, rfl⟩ _ hycap
    · rw [dist_comm]
      exact H.sep _ hycap _ ⟨q, hq, rfl⟩
  have tri := dist_triangle (F.boundaryMap q) x y
  rw [dist_comm (F.boundaryMap q) x, hd] at tri
  linarith

include H in
/-- **The tube on the window.** A window point belongs to the tube exactly when the
rounded trench function of this cap's rim is nonpositive. -/
theorem mem_tube_iff_of_faceWindow (j : Bool) {x : Ambient d}
    (hx : x ∈ faceWindow F i ν hs tube j b) :
    x ∈ roundedTubeBody F i ν hs tube b c ↔
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0 := by
  obtain ⟨hxT, -⟩ := faceWindow_foot F i ν hs tube j H.hb hx
  rw [mem_roundedTubeBody_iff_of_tube F i ν hs tube H hxT, wholeTrench_le_zero_iff]
  have other := roundedTrench_eq_seamTop_of_far F outN outTube H.hb H.hc0 H.hc1
    (faceWindow_far_other_rim F i ν hs tube H j hx) (c := c)
  have le : seamTop F outN outTube b x ≤
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x :=
    le_smoothMax_left (mul_pos H.hc0 H.hb) _ _
  constructor
  · exact fun h => h j
  · intro h k
    by_cases hk : k = j
    · rw [hk]; exact h
    · have hk' : k = !j := by cases k <;> cases j <;> simp_all
      rw [hk', other]
      exact le.trans h

include H in
/-- **Both pieces lie in the reentrant model on the window.** -/
theorem reentrant_nonpos_of_faceWindow (j : Bool) {ρ : ℝ} (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384)
    {D : Set (Ambient d)} (buffer : cthickening b (capImage F i j) ⊆ D)
    (level : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {x | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ x = b/2})
    {x : Ambient d} (hx : x ∈ faceWindow F i ν hs tube j b)
    (hmat : x ∈ D \ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) ∨
      x ∈ roundedTubeBody F i ν hs tube b c) :
    reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0 := by
  rcases hmat with hA | hT
  · exact reentrantTrench_nonpos_of_unrounded F outN outTube H.hb H.hc0
      (Or.inl ((mem_annulus_iff_of_faceWindow F i ν hs tube H j hρ hρw buffer level hx).mp hA))
  · exact reentrantTrench_nonpos_of_roundedTrench_nonpos F outN outTube H.hb H.hc0
      ((mem_tube_iff_of_faceWindow F i ν hs tube H j hx).mp hT)

include H in
/-- **The reentrant model on the window is covered by the annulus, the tube and the
core.** The points outside both pieces are the fillet, which lies in the core. -/
theorem reentrant_cover_of_faceWindow (small : c ≤ 1/128) (j : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (hρw : ρ ≤ b/2/16384) {D : Set (Ambient d)} (buffer : cthickening b (capImage F i j) ⊆ D)
    (level : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {x | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ x = b/2})
    {x : Ambient d} (hx : x ∈ faceWindow F i ν hs tube j b)
    (mat : reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0) :
    x ∈ D \ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) ∨
      x ∈ roundedTubeBody F i ν hs tube b c ∨ x ∈ windowCore F i ν hs tube j b := by
  have hb := H.hb
  have hε : 0 < c*b := mul_pos H.hc0 hb
  have hεb : 2*(c*b) ≤ b/64 := by nlinarith
  by_cases hu : 0 ≤ seamTop F outN outTube b x
  · exact Or.inl ((mem_annulus_iff_of_faceWindow F i ν hs tube H j hρ hρw buffer level hx).mpr hu)
  by_cases hr : roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0
  · exact Or.inr (Or.inl ((mem_tube_iff_of_faceWindow F i ν hs tube H j hx).mpr hr))
  right; right
  have below : seamTop F outN outTube b x < 0 := not_le.mp hu
  have cut : 0 < roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x := not_le.mp hr
  have vlow : -(c*b) < seamWall F outN outTube (F.boundaryMap '' rim i j) b x := by
    by_contra! hv
    by_cases dom : seamWall F outN outTube (F.boundaryMap '' rim i j) b x + c*b ≤
        seamTop F outN outTube b x
    · have e := roundedTrench_eq_seamTop F outN outTube hb H.hc0 dom
      linarith
    · have e := smoothMax_le_add hε (le_of_not_ge dom)
      change roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ _ at e
      linarith
  have bounds : -(2*(c*b)) < seamTop F outN outTube b x ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ c*b := by
    by_cases inside : 0 < seamWall F outN outTube (F.boundaryMap '' rim i j) b x
    · exact reentrant_added_bounds F outN outTube hb H.hc0 mat below inside
    · refine ⟨?_, by linarith [not_lt.mp inside]⟩
      by_contra! hlow
      have e := roundedTrench_eq_seamWall F outN outTube hb H.hc0
        (show seamTop F outN outTube b x + c*b ≤
          seamWall F outN outTube (F.boundaryMap '' rim i j) b x by linarith)
      linarith [not_lt.mp inside]
  exact ⟨hx.1, abs_le.mpr ⟨by linarith [bounds.1], by linarith⟩, by linarith [bounds.2]⟩

include H in
/-- **On the window the annulus and the tube meet only in the core.** Their common
points are on the top face, on the cap side of the wall. -/
theorem annulus_inter_tube_subset_core (j : Bool) {ρ : ℝ} (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384)
    {D : Set (Ambient d)} (buffer : cthickening b (capImage F i j) ⊆ D)
    (level : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {x | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ x = b/2})
    {x : Ambient d} (hx : x ∈ faceWindow F i ν hs tube j b)
    (hA : x ∈ D \ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ))
    (hT : x ∈ roundedTubeBody F i ν hs tube b c) :
    x ∈ windowCore F i ν hs tube j b ∧ seamTop F outN outTube b x = 0 ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ 0 := by
  have hb := H.hb
  have hε : 0 < c*b := mul_pos H.hc0 hb
  have up := (mem_annulus_iff_of_faceWindow F i ν hs tube H j hρ hρw buffer level hx).mp hA
  have rd := (mem_tube_iff_of_faceWindow F i ν hs tube H j hx).mp hT
  have le1 : seamTop F outN outTube b x ≤
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x := le_smoothMax_left hε _ _
  have le2 : seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x := le_smoothMax_right hε _ _
  have zero : seamTop F outN outTube b x = 0 := le_antisymm (le1.trans rd) up
  refine ⟨⟨hx.1, ?_, by linarith⟩, zero, le2.trans rd⟩
  rw [zero, abs_zero]
  positivity

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
