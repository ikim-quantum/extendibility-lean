import ExtendibilityPaper.SectionNine.MergingReentrantRim
import ExtendibilityPaper.SectionNine.MergingRoundedTubeBody

/-!
# Physical support of the reentrant rounding

The rounded reentrant material `reentrantTrench ≤ 0` contains the unrounded
corner `{0 ≤ u} ∪ {v ≤ 0}` and the convex-rounded tube `roundedTrench ≤ 0`.
What it adds lies strictly below the top face, within `2ca` of it, and in the
shell `a/2 < dist(·, rim) < 5a/8`. For a physical rim of the merging
configuration this shell is inside the erased region `E` and misses `C`.

The reentrant level and the convex-rounded level are different surfaces. They
meet only along the unrounded flank. Elsewhere the convex level is strictly
inside the reentrant material and the reentrant level is strictly inside the
removed trench.

All statements concern the two scalar functions on the ambient space. The
attached material is not a subset of the ambient space with a single sheet, so
the comparison with an actual material union is stated for one sheet at a
time: any set that agrees with the scalar sublevel on an open window has the
reentrant patch as its frontier there.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

section Scalar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-! ### The rounding only adds material -/

/-- The unrounded reentrant corner is contained in the rounded material. -/
theorem reentrantTrench_nonpos_of_unrounded {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d}
    (h : 0 ≤ seamTop F ν tube a x ∨ seamWall F ν tube rim a x ≤ 0) :
    reentrantTrench F ν tube rim a c x ≤ 0 := by
  apply smoothMin_nonpos_of_min_nonpos (mul_pos hc0 ha)
  rcases h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans h

/-- The convex-rounded tube is contained in the rounded reentrant material. -/
theorem reentrantTrench_nonpos_of_roundedTrench_nonpos {rim : Set (Ambient d)} {a c : ℝ}
    (ha : 0 < a) (hc0 : 0 < c) {x : Ambient d} (h : roundedTrench F ν tube rim a c x ≤ 0) :
    reentrantTrench F ν tube rim a c x ≤ 0 :=
  reentrantTrench_nonpos_of_unrounded F ν tube ha hc0
    (Or.inr ((le_smoothMax_right (mul_pos hc0 ha) _ _).trans h))

/-- A point added to the unrounded corner is strictly below the top face,
strictly inside the trench, and both scaled coordinates are of the order of
the transition width. -/
theorem reentrant_added_bounds {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a) (hc0 : 0 < c)
    {x : Ambient d} (mat : reentrantTrench F ν tube rim a c x ≤ 0)
    (below : seamTop F ν tube a x < 0) (inside : 0 < seamWall F ν tube rim a x) :
    -(2*(c*a)) < seamTop F ν tube a x ∧ seamWall F ν tube rim a x ≤ c*a := by
  obtain ⟨-,-,h1,h2⟩ := smoothMin_nonpos_of_pos_bounds (mul_pos hc0 ha) mat
    (show 0 < -seamTop F ν tube a x by linarith) inside
  exact ⟨by linarith,h2⟩

/-! ### Localization in a shell around the rim -/

/-- The squared distance to the rim in the two scaled coordinates. -/
theorem infDist_sq_eq_seam (rim : Set (Ambient d)) {a : ℝ} (ha : a ≠ 0) (x : Ambient d) :
    infDist x rim ^ 2 =
      5*a^2/16 + a * seamTop F ν tube a x - a * seamWall F ν tube rim a x := by
  rw [seamTop,seamWall,trenchFunction]
  field_simp
  ring

/-- Scaled coordinates of the order of the transition width place the point in
a thin shell around the rim. -/
theorem infDist_shell_of_seam_bounds {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) (hc1 : c ≤ 1/64) {x : Ambient d}
    (ulow : -(2*(c*a)) < seamTop F ν tube a x) (uhigh : seamTop F ν tube a x < 0)
    (vlow : -(c*a) < seamWall F ν tube rim a x) (vhigh : seamWall F ν tube rim a x ≤ c*a) :
    a/2 < infDist x rim ∧ infDist x rim < 5*a/8 := by
  have sq := infDist_sq_eq_seam F ν tube rim ha.ne' x
  have nonneg := infDist_nonneg (x := x) (s := rim)
  have hca : c*a ≤ a/64 := by nlinarith
  have lower : a^2/4 < infDist x rim ^ 2 := by
    nlinarith [mul_pos ha (sub_pos.mpr ulow), mul_nonneg ha.le (sub_nonneg.mpr vhigh),
      mul_nonneg ha.le (sub_nonneg.mpr hca)]
  have upper : infDist x rim ^ 2 < 25*a^2/64 := by
    nlinarith [mul_pos ha (sub_pos.mpr uhigh), mul_pos ha (sub_pos.mpr vlow),
      mul_nonneg ha.le (sub_nonneg.mpr hca)]
  constructor
  · by_contra! le
    nlinarith
  · by_contra! ge
    nlinarith

/-- Every point of the rounded reentrant material that is strictly below the
top face and outside the convex-rounded tube lies in the shell. This covers
the fillet added to the unrounded corner and the sliver that the convex
rounding had removed. -/
theorem reentrant_fill_localizes {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a) (hc0 : 0 < c)
    (hc1 : c ≤ 1/64) {x : Ambient d} (mat : reentrantTrench F ν tube rim a c x ≤ 0)
    (below : seamTop F ν tube a x < 0) (cut : 0 < roundedTrench F ν tube rim a c x) :
    a/2 < infDist x rim ∧ infDist x rim < 5*a/8 := by
  have hε := mul_pos hc0 ha
  rcases le_or_gt (seamWall F ν tube rim a x) 0 with out | inside
  · change 0 < smoothMax (c*a) (seamTop F ν tube a x) (seamWall F ν tube rim a x) at cut
    have h1 : seamTop F ν tube a x < seamWall F ν tube rim a x + c*a := by
      by_contra! far
      rw [smoothMax_of_le hε far] at cut
      linarith
    have h2 : seamWall F ν tube rim a x < seamTop F ν tube a x + c*a := by
      by_contra! far
      rw [smoothMax_of_ge hε far] at cut
      linarith
    have h3 := smoothMax_le_add hε h1.le
    exact infDist_shell_of_seam_bounds F ν tube ha hc0 hc1 (by linarith) below (by linarith)
      (by linarith)
  · obtain ⟨ulow,vhigh⟩ := reentrant_added_bounds F ν tube ha hc0 mat below inside
    exact infDist_shell_of_seam_bounds F ν tube ha hc0 hc1 ulow below (by linarith) vhigh

/-- The same localization for the material added to the unrounded corner. -/
theorem reentrant_added_localizes {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a) (hc0 : 0 < c)
    (hc1 : c ≤ 1/64) {x : Ambient d} (mat : reentrantTrench F ν tube rim a c x ≤ 0)
    (below : seamTop F ν tube a x < 0) (inside : 0 < seamWall F ν tube rim a x) :
    a/2 < infDist x rim ∧ infDist x rim < 5*a/8 :=
  reentrant_fill_localizes F ν tube ha hc0 hc1 mat below
    (inside.trans_le (le_smoothMax_right (mul_pos hc0 ha) _ _))

/-! ### The reentrant level and the convex-rounded level are different surfaces -/

/-- Strictly outside the trench the reentrant function is negative. In
particular the free top collar of the convex-rounded tube is interior to the
reentrant material. -/
theorem reentrantTrench_neg_of_seamWall_neg {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (h : seamWall F ν tube rim a x < 0) :
    reentrantTrench F ν tube rim a c x < 0 :=
  (smoothMin_le_right (mul_pos hc0 ha) _ _).trans_lt h

/-- Strictly inside the trench the convex-rounded function is positive. In
particular the reentrant fillet and the top face inside the trench are
outside the convex-rounded tube. -/
theorem roundedTrench_pos_of_seamWall_pos {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (h : 0 < seamWall F ν tube rim a x) :
    0 < roundedTrench F ν tube rim a c x :=
  h.trans_le (le_smoothMax_right (mul_pos hc0 ha) _ _)

/-- The convex-rounded patch lies in the reentrant material, and off the
trench level it is strictly inside. -/
theorem roundedTrenchPatch_reentrant_side {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ roundedTrenchPatch F ν tube rim a c) :
    reentrantTrench F ν tube rim a c x ≤ 0 ∧
      (seamWall F ν tube rim a x ≠ 0 → reentrantTrench F ν tube rim a c x < 0) := by
  have hv : seamWall F ν tube rim a x ≤ 0 := hx.1 ▸ le_smoothMax_right (mul_pos hc0 ha) _ _
  exact ⟨reentrantTrench_nonpos_of_unrounded F ν tube ha hc0 (Or.inr hv),
    fun ne => reentrantTrench_neg_of_seamWall_neg F ν tube ha hc0 (lt_of_le_of_ne hv ne)⟩

/-- The reentrant patch lies in the closed complement of the convex-rounded
tube, and off the trench level it is strictly outside. -/
theorem reentrantTrenchPatch_rounded_side {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ reentrantTrenchPatch F ν tube rim a c) :
    0 ≤ roundedTrench F ν tube rim a c x ∧
      (seamWall F ν tube rim a x ≠ 0 → 0 < roundedTrench F ν tube rim a c x) := by
  have hv := (reentrantTrench_level_signs F ν tube ha hc0 hx.1).2
  exact ⟨hv.trans (le_smoothMax_right (mul_pos hc0 ha) _ _),
    fun ne => roundedTrench_pos_of_seamWall_pos F ν tube ha hc0 (lt_of_le_of_ne hv (Ne.symm ne))⟩

/-- The two rounded patches meet only along the unrounded flank. -/
theorem reentrantTrenchPatch_inter_roundedTrenchPatch_subset {rim : Set (Ambient d)}
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) {a c : ℝ} (ha : 0 < a)
    (hs : a ≤ s/4) (hc0 : 0 < c) :
    reentrantTrenchPatch F ν tube rim a c ∩ roundedTrenchPatch F ν tube rim a c ⊆
      trenchFlank F ν tube rim a := by
  rintro x ⟨hr,hk⟩
  obtain ⟨hu,hv⟩ := reentrantTrench_level_signs F ν tube ha hc0 hr.1
  have hv' : seamWall F ν tube rim a x ≤ 0 := hk.1 ▸ le_smoothMax_right (mul_pos hc0 ha) _ _
  have zero : seamWall F ν tube rim a x = 0 := le_antisymm hv' hv
  refine mem_trenchFlank_of_near F ν tube hrim hsub (by linarith [hr.2]) ?_ ?_
  · rw [seamWall,div_eq_zero_iff] at zero
    rcases zero with z | z
    · linarith
    · exact absurd z ha.ne'
  · rw [seamTop] at hu
    linarith

/-! ### One sheet at a time -/

/-- A set that agrees with the rounded reentrant material on an open window
has the reentrant patch as its frontier there, within `3a/4` of the rim. The
set may be one sheet of a material union with several sheets over the same
points. -/
theorem frontier_sheet_inter_window {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/64)
    {M U : Set (Ambient d)} (hU : IsOpen U)
    (agree : M ∩ U = {x | reentrantTrench F ν tube rim a c x ≤ 0} ∩ U) :
    frontier M ∩ U ∩ {x | infDist x rim < 3*a/4} = reentrantTrenchPatch F ν tube rim a c ∩ U := by
  rw [← frontier_inter_open_inter hU,agree,frontier_inter_open_inter hU,inter_right_comm,
    frontier_reentrantTrench_inter F ν tube hc hne hsub reach curv ha hs hc0 hc1]

/-- On a window where the attached piece is the closed half-space above the
top face and the tube is the convex-rounded sublevel, adding the rounded
reentrant material of the window produces a set that agrees with the reentrant
sublevel there, and every added point lies in the shell around the rim. -/
theorem reentrant_window_fill {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a) (hc0 : 0 < c)
    (hc1 : c ≤ 1/64) {U A T : Set (Ambient d)}
    (hA : A ∩ U = {x | 0 ≤ seamTop F ν tube a x} ∩ U)
    (hT : T ∩ U = {x | roundedTrench F ν tube rim a c x ≤ 0} ∩ U) :
    let R := {x | reentrantTrench F ν tube rim a c x ≤ 0}
    (A ∪ T ∪ R ∩ U) ∩ U = R ∩ U ∧
      (A ∪ T ∪ R ∩ U) \ (A ∪ T) ⊆ {x | a/2 < infDist x rim ∧ infDist x rim < 5*a/8} := by
  intro R
  constructor
  · ext x
    constructor
    · rintro ⟨(inA | inT) | inR,inU⟩
      · have : x ∈ {x | 0 ≤ seamTop F ν tube a x} ∩ U := hA ▸ ⟨inA,inU⟩
        exact ⟨reentrantTrench_nonpos_of_unrounded F ν tube ha hc0 (Or.inl this.1),inU⟩
      · have : x ∈ {x | roundedTrench F ν tube rim a c x ≤ 0} ∩ U := hT ▸ ⟨inT,inU⟩
        exact ⟨reentrantTrench_nonpos_of_roundedTrench_nonpos F ν tube ha hc0 this.1,inU⟩
      · exact inR
    · exact fun h => ⟨Or.inr h,h.2⟩
  · rintro x ⟨(inAT | ⟨inR,inU⟩),out⟩
    · exact absurd inAT out
    · have notA : ¬ 0 ≤ seamTop F ν tube a x := fun h =>
        out (Or.inl ((hA ▸ (⟨h,inU⟩ : x ∈ {x | 0 ≤ seamTop F ν tube a x} ∩ U) : x ∈ A ∩ U).1))
      have notT : ¬ roundedTrench F ν tube rim a c x ≤ 0 := fun h =>
        out (Or.inr ((hT ▸ (⟨h,inU⟩ : x ∈ {x | roundedTrench F ν tube rim a c x ≤ 0} ∩ U) :
          x ∈ T ∩ U).1))
      exact reentrant_fill_localizes F ν tube ha hc0 hc1 inR (not_le.mp notA) (not_le.mp notT)

end Scalar

/-! ### The added material in the merging configuration -/

section Physical
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The shell around either physical rim of a trench of width `b ≤ a` lies in
the erased region and misses the core. -/
theorem rim_shell_subset_erased (j : Bool) {a b : ℝ} (hb : 0 < b) (fit : b ≤ a) {x : Ambient d}
    (low : b/2 < infDist x (F.boundaryMap '' rim i j))
    (high : infDist x (F.boundaryMap '' rim i j) < 5*b/8) :
    x ∈ (configuration F i a).E ∧ x ∉ (configuration F i a).C := by
  have hne : (F.boundaryMap '' rim i j).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,infDist_empty] at low
    linarith
  have mem : x ∈ cthickening (5*b/8) (F.boundaryMap '' rim i j) :=
    thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hne).mpr high)
  have inE := rim_buffer_subset_erased F i j (hb.trans_le fit) (by linarith : 5*b/8 < a) mem
  exact ⟨inE,fun inC => (configuration F i a).disjoint_CE.le_bot ⟨inC,inE⟩⟩

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- At either physical rim, every point of the rounded reentrant material that
is strictly below the top face and outside the convex-rounded tube lies in
the erased region and misses the core. The orientation of the normal is
arbitrary. -/
theorem reentrant_fill_subset_erased (j : Bool) {a b c : ℝ} (hb : 0 < b) (fit : b ≤ a)
    (hc0 : 0 < c) (hc1 : c ≤ 1/64) {x : Ambient d}
    (mat : reentrantTrench F ν tube (F.boundaryMap '' rim i j) b c x ≤ 0)
    (below : seamTop F ν tube b x < 0)
    (cut : 0 < roundedTrench F ν tube (F.boundaryMap '' rim i j) b c x) :
    x ∈ (configuration F i a).E ∧ x ∉ (configuration F i a).C := by
  obtain ⟨low,high⟩ := reentrant_fill_localizes F ν tube hb hc0 hc1 mat below cut
  exact rim_shell_subset_erased F i j hb fit low high

/-- The material added to the unrounded reentrant corner at either physical
rim lies in the erased region and misses the core. -/
theorem reentrant_added_subset_erased (j : Bool) {a b c : ℝ} (hb : 0 < b) (fit : b ≤ a)
    (hc0 : 0 < c) (hc1 : c ≤ 1/64) :
    {x | reentrantTrench F ν tube (F.boundaryMap '' rim i j) b c x ≤ 0} \
        ({x | 0 ≤ seamTop F ν tube b x} ∪
          {x | seamWall F ν tube (F.boundaryMap '' rim i j) b x ≤ 0}) ⊆
      (configuration F i a).E \ (configuration F i a).C := by
  rintro x ⟨mat,out⟩
  obtain ⟨low,high⟩ := reentrant_added_localizes F ν tube hb hc0 hc1 mat
    (not_le.mp fun h => out (Or.inl h)) (not_le.mp fun h => out (Or.inr h))
  exact rim_shell_subset_erased F i j hb fit low high

/-- The window statement at a physical rim: the material added to the attached
piece and the convex-rounded tube lies in the erased region and misses the
core. -/
theorem reentrant_window_fill_erased (j : Bool) {a b c : ℝ} (hb : 0 < b) (fit : b ≤ a)
    (hc0 : 0 < c) (hc1 : c ≤ 1/64) {U A T : Set (Ambient d)}
    (hA : A ∩ U = {x | 0 ≤ seamTop F ν tube b x} ∩ U)
    (hT : T ∩ U = {x | roundedTrench F ν tube (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ U) :
    let R := {x | reentrantTrench F ν tube (F.boundaryMap '' rim i j) b c x ≤ 0}
    (A ∪ T ∪ R ∩ U) ∩ U = R ∩ U ∧
      (A ∪ T ∪ R ∩ U) \ (A ∪ T) ⊆ (configuration F i a).E \ (configuration F i a).C := by
  intro R
  obtain ⟨agree,shell⟩ := reentrant_window_fill F ν tube hb hc0 hc1 hA hT
  exact ⟨agree,fun x hx => rim_shell_subset_erased F i j hb fit (shell hx).1 (shell hx).2⟩

/-- The actual two-trench tube lies in the rounded reentrant material of
either rim, with the normal height measured in the outward orientation. -/
theorem roundedTubeBody_subset_reentrant (hs : 0 < s) (j : Bool) {b c : ℝ} (hb : 0 < b)
    (hc0 : 0 < c) :
    roundedTubeBody F i ν hs tube b c ⊆
      {x | reentrantTrench F (F.outwardNormal ν hs tube) (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} :=
  fun _ hx => reentrantTrench_nonpos_of_roundedTrench_nonpos F _ _ hb hc0 (hx.2 j)

end Physical

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrench_nonpos_of_unrounded,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrench_nonpos_of_roundedTrench_nonpos,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_added_bounds,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_fill_localizes,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_added_localizes,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrenchPatch_reentrant_side,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrenchPatch_rounded_side,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrenchPatch_inter_roundedTrenchPatch_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.frontier_sheet_inter_window,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_window_fill,
      ``ExtendibilityPaper.SectionNine.StandardMerging.rim_shell_subset_erased,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_fill_subset_erased,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_added_subset_erased,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_window_fill_erased,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTubeBody_subset_reentrant] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
