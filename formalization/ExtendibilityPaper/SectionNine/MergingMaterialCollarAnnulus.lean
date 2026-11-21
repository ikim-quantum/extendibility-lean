import ExtendibilityPaper.SectionNine.MergingMaterialCollarSheets
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-!
# The annular shells as a model with a normal collar

A shell is a tame outer disk with the interior of a tame inner disk removed, the inner
disk having a metric buffer `g` inside the outer one. Its frontier is the union of the
two boundary spheres. At a point of the outer sphere the outward normal of the shell is
the outward normal of the outer disk, and at a point of the inner sphere it is minus the
outward normal of the inner disk. The inward normal translations of depth below `ε` are
injective on the whole frontier as soon as `ε` is at most both tame radii and `2ε ≤ g`:
two feet on the same sphere are separated by the normal tube of that sphere, and feet on
different spheres are farther apart than `2ε`.

Two shells whose outer disks are farther apart than `g` form one model with the same
properties.
-/

noncomputable section
open Set Metric Topology Filter

namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry

variable {d : ℕ} [NeZero d]

/-- The shell between an outer and an inner disk. -/
def shell (D I : SmoothDiskEmbedding d) : Set (Ambient d) := D.image \ interior I.image

theorem isCompact_shell (D I : SmoothDiskEmbedding d) : IsCompact (shell D I) :=
  D.isCompact_image.diff isOpen_interior

theorem isClosed_shell (D I : SmoothDiskEmbedding d) : IsClosed (shell D I) :=
  (isCompact_shell D I).isClosed

/-- Membership in the frontier only depends on the germ of the set. -/
theorem mem_frontier_congr {X : Type*} [TopologicalSpace X] {S S' : Set X} {x : X}
    (h : ∀ᶠ z in 𝓝 x, (z ∈ S ↔ z ∈ S')) (hx : x ∈ frontier S) : x ∈ frontier S' := by
  refine ⟨?_, ?_⟩
  · exact mem_closure_iff_frequently.mpr
      ((mem_closure_iff_frequently.mp hx.1).mp (h.mono fun z hz => hz.mp))
  · intro hi
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h, mem_interior_iff_mem_nhds.mp hi] with z hz hz'
    exact hz.mpr hz'

/-- Two feet whose inward unit translations of depth below `ε` coincide are closer
than `2ε`. -/
theorem dist_feet_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y n n' : E}
    {t t' ε : ℝ} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (ht : t ∈ Ico 0 ε) (ht' : t' ∈ Ico 0 ε)
    (heq : x - t • n = y - t' • n') : dist x y < 2*ε := by
  have hx : x = y - t' • n' + t • n := eq_add_of_sub_eq heq
  have he : x - y = t • n - t' • n' := by rw [hx]; abel
  have h1 : ‖t • n - t' • n'‖ ≤ t + t' := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, hn, hn', Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht.1, abs_of_nonneg ht'.1, mul_one, mul_one]
  rw [dist_eq_norm, he]
  linarith [ht.2, ht'.2]

section Disk

variable (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))

include hR in
theorem boundary_mem_tube (q : RoundBall.Boundary d) :
    F.boundaryMap q ∈ thickening R (range F.boundaryMap) :=
  self_subset_thickening hR _ ⟨q, rfl⟩

theorem outwardSignedDistance_boundary (q : RoundBall.Boundary d) :
    F.outwardSignedDistance ν hR tube (F.boundaryMap q) = 0 := by
  have h := F.outwardSignedDistance_normalRay ν hR tube q 0 (by simpa using hR)
  rwa [F.normalRay_zero] at h

theorem hasFDerivAt_outwardSignedDistance_boundary
    (hc : F.toImmersedRegion.CurvatureBound ν R) (q : RoundBall.Boundary d) :
    HasFDerivAt (F.outwardSignedDistance ν hR tube)
      (innerSL ℝ ((F.outwardNormal ν hR tube).map q)) (F.boundaryMap q) := by
  have h := F.hasFDerivAt_signedNormalHeight_normalTube (F.outwardNormal ν hR tube)
    (F.outwardNormal_normalTube_injOn ν hR tube) (F.outwardNormal_curvatureBound ν hR tube hc)
    q 0 (by simpa using hR)
  have e : WorkingCollar.normalTube F.toImmersedRegion (F.outwardNormal ν hR tube) (q,0) =
      F.boundaryMap q := F.normalRay_zero _ q
  rw [e] at h
  exact h

/-- The outward normal of a tame disk at a boundary point. -/
theorem disk_isOutwardNormal (hc : F.toImmersedRegion.CurvatureBound ν R)
    (q : RoundBall.Boundary d) :
    IsOutwardNormal F.image (F.boundaryMap q) ((F.outwardNormal ν hR tube).map q) := by
  refine ⟨(F.outwardNormal ν hR tube).norm_one q, F.outwardSignedDistance ν hR tube, 1, one_pos,
    ?_, outwardSignedDistance_boundary F ν hR tube q, ?_⟩
  · rw [one_smul]
    exact hasFDerivAt_outwardSignedDistance_boundary F ν hR tube hc q
  · filter_upwards [isOpen_thickening.mem_nhds (boundary_mem_tube F hR q)] with z hz
    exact F.mem_image_iff_outwardSignedDistance_nonpos ν hR tube hz

/-- The outward normal of the complement of the open disk at a boundary point. -/
theorem disk_compl_isOutwardNormal (hc : F.toImmersedRegion.CurvatureBound ν R)
    (q : RoundBall.Boundary d) :
    IsOutwardNormal (interior F.image)ᶜ (F.boundaryMap q)
      (-(F.outwardNormal ν hR tube).map q) := by
  refine ⟨?_, fun z => -F.outwardSignedDistance ν hR tube z, 1, one_pos, ?_, ?_, ?_⟩
  · rw [norm_neg]
    exact (F.outwardNormal ν hR tube).norm_one q
  · rw [one_smul, map_neg]
    exact (hasFDerivAt_outwardSignedDistance_boundary F ν hR tube hc q).neg
  · simp only [outwardSignedDistance_boundary F ν hR tube q, neg_zero]
  · filter_upwards [isOpen_thickening.mem_nhds (boundary_mem_tube F hR q)] with z hz
    rw [mem_compl_iff, F.mem_interior_iff_outwardSignedDistance_neg ν hR tube hz]
    constructor <;> intro h <;> linarith

end Disk

variable {D I : SmoothDiskEmbedding d} {RD RI g : ℝ}

theorem inner_subset_interior (hg : 0 < g) (buf : thickening g I.image ⊆ D.image) :
    I.image ⊆ interior D.image :=
  (self_subset_thickening hg _).trans (interior_maximal buf isOpen_thickening)

/-- A point of the outer sphere is at distance at least `g` from the inner disk. -/
theorem le_dist_of_frontier (buf : thickening g I.image ⊆ D.image) {x y : Ambient d}
    (hx : x ∈ frontier D.image) (hy : y ∈ I.image) : g ≤ dist x y := by
  by_contra h
  have hlt : dist x y < g := lt_of_not_ge h
  have hmem : x ∈ thickening g I.image := mem_thickening_iff.mpr ⟨y, hy, hlt⟩
  exact hx.2 (interior_maximal buf isOpen_thickening hmem)

/-- Near a point of the outer sphere the shell is the outer disk. -/
theorem shell_eventually_outer (hg : 0 < g) (buf : thickening g I.image ⊆ D.image)
    {x : Ambient d} (hx : x ∈ frontier D.image) :
    ∀ᶠ z in 𝓝 x, (z ∈ D.image ↔ z ∈ shell D I) := by
  have hxI : x ∉ I.image := fun h => hx.2 (inner_subset_interior hg buf h)
  filter_upwards [I.isClosed_image.isOpen_compl.mem_nhds hxI] with z hz
  exact ⟨fun h => ⟨h, fun hi => hz (interior_subset hi)⟩, fun h => h.1⟩

/-- Near a point of the inner disk the shell is the complement of the open inner disk. -/
theorem shell_eventually_inner (hg : 0 < g) (buf : thickening g I.image ⊆ D.image)
    {x : Ambient d} (hx : x ∈ I.image) :
    ∀ᶠ z in 𝓝 x, (z ∈ (interior I.image)ᶜ ↔ z ∈ shell D I) := by
  filter_upwards [isOpen_interior.mem_nhds (inner_subset_interior hg buf hx)] with z hz
  exact ⟨fun h => ⟨interior_subset hz, h⟩, fun h => h.2⟩

/-- The frontier of a shell consists of points of the two boundary spheres. -/
theorem frontier_shell_subset (hg : 0 < g) (buf : thickening g I.image ⊆ D.image) :
    frontier (shell D I) ⊆ frontier D.image ∪ frontier I.image := by
  intro x hx
  have hxs : x ∈ shell D I := (isClosed_shell D I).frontier_subset hx
  by_cases hxD : x ∈ interior D.image
  · by_cases hxI : x ∈ I.image
    · exact Or.inr ⟨subset_closure hxI, hxs.2⟩
    · exfalso
      have hopen : IsOpen (interior D.image ∩ I.imageᶜ) :=
        isOpen_interior.inter I.isClosed_image.isOpen_compl
      have hsub : interior D.image ∩ I.imageᶜ ⊆ shell D I :=
        fun z hz => ⟨interior_subset hz.1, fun hi => hz.2 (interior_subset hi)⟩
      exact hx.2 (interior_maximal hsub hopen ⟨hxD, hxI⟩)
  · exact Or.inl ⟨subset_closure hxs.1, hxD⟩

section Normals

variable (νD : D.toImmersedRegion.UnitNormal) (hRD : 0 < RD)
  (tubeD : InjOn (WorkingCollar.normalTube D.toImmersedRegion νD) (univ ×ˢ Ioo (-RD) RD))
  (νI : I.toImmersedRegion.UnitNormal) (hRI : 0 < RI)
  (tubeI : InjOn (WorkingCollar.normalTube I.toImmersedRegion νI) (univ ×ˢ Ioo (-RI) RI))

/-- At a point of the outer sphere the shell has the outward normal of the outer disk. -/
theorem shell_normal_outer (hc : D.toImmersedRegion.CurvatureBound νD RD) (hg : 0 < g)
    (buf : thickening g I.image ⊆ D.image) (q : RoundBall.Boundary d) :
    IsOutwardNormal (shell D I) (D.boundaryMap q) ((D.outwardNormal νD hRD tubeD).map q) := by
  have hq : D.boundaryMap q ∈ frontier D.image := by
    rw [← D.boundaryMap_range_eq_frontier]
    exact ⟨q, rfl⟩
  exact (disk_isOutwardNormal D νD hRD tubeD hc q).congr_set (shell_eventually_outer hg buf hq)

/-- At a point of the inner sphere the shell has minus the outward normal of the inner
disk. -/
theorem shell_normal_inner (hc : I.toImmersedRegion.CurvatureBound νI RI) (hg : 0 < g)
    (buf : thickening g I.image ⊆ D.image) (q : RoundBall.Boundary d) :
    IsOutwardNormal (shell D I) (I.boundaryMap q) (-(I.outwardNormal νI hRI tubeI).map q) :=
  (disk_compl_isOutwardNormal I νI hRI tubeI hc q).congr_set
    (shell_eventually_inner hg buf (I.boundary_subset_image ⟨q, rfl⟩))

theorem shell_normal_outer_eq (hc : D.toImmersedRegion.CurvatureBound νD RD) (hg : 0 < g)
    (buf : thickening g I.image ⊆ D.image) {x n : Ambient d}
    (hn : IsOutwardNormal (shell D I) x n) (hx : x ∈ frontier D.image) :
    ∃ q, x = D.boundaryMap q ∧ n = (D.outwardNormal νD hRD tubeD).map q := by
  rw [← D.boundaryMap_range_eq_frontier] at hx
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, rfl, hn.unique (shell_normal_outer νD hRD tubeD hc hg buf q)⟩

theorem shell_normal_inner_eq (hc : I.toImmersedRegion.CurvatureBound νI RI) (hg : 0 < g)
    (buf : thickening g I.image ⊆ D.image) {x n : Ambient d}
    (hn : IsOutwardNormal (shell D I) x n) (hx : x ∈ frontier I.image) :
    ∃ q, x = I.boundaryMap q ∧ n = -(I.outwardNormal νI hRI tubeI).map q := by
  rw [← I.boundaryMap_range_eq_frontier] at hx
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, rfl, hn.unique (shell_normal_inner νI hRI tubeI hc hg buf q)⟩

end Normals

/-- Every frontier point of a shell has an outward unit normal. -/
theorem shell_normal_exists (hD : D.IsTameBoundary RD) (hI : I.IsTameBoundary RI) (hg : 0 < g)
    (buf : thickening g I.image ⊆ D.image) :
    ∀ x ∈ frontier (shell D I), ∃ n, IsOutwardNormal (shell D I) x n := by
  obtain ⟨hRD, νD, hcD, tubeD⟩ := hD
  obtain ⟨hRI, νI, hcI, tubeI⟩ := hI
  intro x hx
  rcases frontier_shell_subset hg buf hx with h | h
  · rw [← D.boundaryMap_range_eq_frontier] at h
    obtain ⟨q, rfl⟩ := h
    exact ⟨_, shell_normal_outer νD hRD tubeD hcD hg buf q⟩
  · rw [← I.boundaryMap_range_eq_frontier] at h
    obtain ⟨q, rfl⟩ := h
    exact ⟨_, shell_normal_inner νI hRI tubeI hcI hg buf q⟩

/-- The inward normal collar of a shell is injective through depth `ε`. -/
theorem shell_collarInj (hD : D.IsTameBoundary RD) (hI : I.IsTameBoundary RI) (hg : 0 < g)
    (buf : thickening g I.image ⊆ D.image) {ε : ℝ} (hεD : ε ≤ RD) (hεI : ε ≤ RI)
    (hεg : 2*ε ≤ g) : CollarInj (shell D I) univ ε := by
  obtain ⟨hRD, νD, hcD, tubeD⟩ := hD
  obtain ⟨hRI, νI, hcI, tubeI⟩ := hI
  intro x y n n' t t' _ _ hn hn' ht ht' heq
  have hdist : dist x y < g := (dist_feet_lt hn.1 hn'.1 ht ht' heq).trans_le hεg
  rcases frontier_shell_subset hg buf hn.mem_frontier with hx | hx <;>
    rcases frontier_shell_subset hg buf hn'.mem_frontier with hy | hy
  · obtain ⟨q, rfl, rfl⟩ := shell_normal_outer_eq νD hRD tubeD hcD hg buf hn hx
    obtain ⟨q', rfl, rfl⟩ := shell_normal_outer_eq νD hRD tubeD hcD hg buf hn' hy
    have hmem : ∀ (p : RoundBall.Boundary d) {s : ℝ}, s ∈ Ico 0 ε →
        (p, -s) ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-RD) RD := fun p s hs =>
      ⟨mem_univ _, by linarith [hs.2], by linarith [hs.1]⟩
    have he : WorkingCollar.normalTube D.toImmersedRegion (D.outwardNormal νD hRD tubeD) (q, -t) =
        WorkingCollar.normalTube D.toImmersedRegion (D.outwardNormal νD hRD tubeD) (q', -t') := by
      change D.boundaryMap q + (-t) • (D.outwardNormal νD hRD tubeD).map q =
        D.boundaryMap q' + (-t') • (D.outwardNormal νD hRD tubeD).map q'
      rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
      exact heq
    have hinj := D.outwardNormal_normalTube_injOn νD hRD tubeD (hmem q ht) (hmem q' ht') he
    have h1 : q = q' := congrArg Prod.fst hinj
    have h2 : -t = -t' := congrArg Prod.snd hinj
    exact ⟨by rw [h1], neg_injective h2⟩
  · exact absurd hdist (not_lt.mpr
      (le_dist_of_frontier buf hx (I.isClosed_image.frontier_subset hy)))
  · rw [dist_comm] at hdist
    exact absurd hdist (not_lt.mpr
      (le_dist_of_frontier buf hy (I.isClosed_image.frontier_subset hx)))
  · obtain ⟨q, rfl, rfl⟩ := shell_normal_inner_eq νI hRI tubeI hcI hg buf hn hx
    obtain ⟨q', rfl, rfl⟩ := shell_normal_inner_eq νI hRI tubeI hcI hg buf hn' hy
    have hmem : ∀ (p : RoundBall.Boundary d) {s : ℝ}, s ∈ Ico 0 ε →
        (p, s) ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-RI) RI := fun p s hs =>
      ⟨mem_univ _, by linarith [hs.1], by linarith [hs.2]⟩
    have he : WorkingCollar.normalTube I.toImmersedRegion (I.outwardNormal νI hRI tubeI) (q, t) =
        WorkingCollar.normalTube I.toImmersedRegion (I.outwardNormal νI hRI tubeI) (q', t') := by
      change I.boundaryMap q + t • (I.outwardNormal νI hRI tubeI).map q =
        I.boundaryMap q' + t' • (I.outwardNormal νI hRI tubeI).map q'
      rw [smul_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add] at heq
      exact heq
    have hinj := I.outwardNormal_normalTube_injOn νI hRI tubeI (hmem q ht) (hmem q' ht') he
    have h1 : q = q' := congrArg Prod.fst hinj
    have h2 : t = t' := congrArg Prod.snd hinj
    exact ⟨by rw [h1], h2⟩

/-- The two shells of the bridge. -/
def shells (D I : Bool → SmoothDiskEmbedding d) : Set (Ambient d) :=
  shell (D false) (I false) ∪ shell (D true) (I true)

variable {Ds Is : Bool → SmoothDiskEmbedding d}

theorem isCompact_shells (Ds Is : Bool → SmoothDiskEmbedding d) : IsCompact (shells Ds Is) :=
  (isCompact_shell _ _).union (isCompact_shell _ _)

/-- Near a point of one outer disk the pair of shells is that disk's shell. -/
theorem shells_eventually_eq (hg : 0 < g)
    (sep : ∀ x ∈ (Ds false).image, ∀ y ∈ (Ds true).image, g < dist x y) (j : Bool)
    {x : Ambient d} (hx : x ∈ (Ds j).image) :
    ∀ᶠ z in 𝓝 x, (z ∈ shells Ds Is ↔ z ∈ shell (Ds j) (Is j)) := by
  have hne : ∀ a ∈ (Ds false).image, a ∉ (Ds true).image := fun a ha ha' => by
    have h := sep a ha a ha'
    rw [dist_self] at h
    exact lt_asymm hg h
  cases j
  · filter_upwards [(Ds true).isClosed_image.isOpen_compl.mem_nhds (hne x hx)] with z hz
    exact ⟨fun h => h.resolve_right fun h' => hz h'.1, Or.inl⟩
  · filter_upwards [(Ds false).isClosed_image.isOpen_compl.mem_nhds
      (fun h => hne x h hx)] with z hz
    exact ⟨fun h => h.resolve_left fun h' => hz h'.1, Or.inr⟩

/-- A point of the pair of shells lies in one of the outer disks. -/
theorem exists_mem_outer_of_mem_shells {x : Ambient d} (hx : x ∈ shells Ds Is) :
    ∃ j, x ∈ (Ds j).image := by
  rcases hx with h | h
  · exact ⟨false, h.1⟩
  · exact ⟨true, h.1⟩

theorem shells_normal_exists (hD : ∀ j, (Ds j).IsTameBoundary RD)
    (hI : ∀ j, (Is j).IsTameBoundary RI) (hg : 0 < g)
    (buf : ∀ j, thickening g (Is j).image ⊆ (Ds j).image)
    (sep : ∀ x ∈ (Ds false).image, ∀ y ∈ (Ds true).image, g < dist x y) :
    ∀ x ∈ frontier (shells Ds Is), ∃ n, IsOutwardNormal (shells Ds Is) x n := by
  intro x hx
  obtain ⟨j, hj⟩ := exists_mem_outer_of_mem_shells
    ((isCompact_shells Ds Is).isClosed.frontier_subset hx)
  have hev := shells_eventually_eq (Is := Is) hg sep j hj
  obtain ⟨n, hn⟩ := shell_normal_exists (hD j) (hI j) hg (buf j) x (mem_frontier_congr hev hx)
  exact ⟨n, hn.congr_set (hev.mono fun z hz => hz.symm)⟩

theorem shells_collarInj (hD : ∀ j, (Ds j).IsTameBoundary RD)
    (hI : ∀ j, (Is j).IsTameBoundary RI) (hg : 0 < g)
    (buf : ∀ j, thickening g (Is j).image ⊆ (Ds j).image)
    (sep : ∀ x ∈ (Ds false).image, ∀ y ∈ (Ds true).image, g < dist x y)
    {ε : ℝ} (hεD : ε ≤ RD) (hεI : ε ≤ RI) (hεg : 2*ε ≤ g) :
    CollarInj (shells Ds Is) univ ε := by
  intro x y n n' t t' hxU hyU hn hn' ht ht' heq
  have hdist : dist x y < g := (dist_feet_lt hn.1 hn'.1 ht ht' heq).trans_le hεg
  have hclosed : IsClosed (shells Ds Is) := (isCompact_shells Ds Is).isClosed
  obtain ⟨j, hj⟩ := exists_mem_outer_of_mem_shells (hclosed.frontier_subset hn.mem_frontier)
  obtain ⟨k, hk⟩ := exists_mem_outer_of_mem_shells (hclosed.frontier_subset hn'.mem_frontier)
  have hjk : j = k := by
    by_contra hne
    cases j <;> cases k
    · exact hne rfl
    · exact lt_asymm hdist (sep x hj y hk)
    · rw [dist_comm] at hdist
      exact lt_asymm hdist (sep y hk x hj)
    · exact hne rfl
  subst hjk
  exact shell_collarInj (hD j) (hI j) hg (buf j) hεD hεI hεg x y n n' t t' hxU hyU
    (hn.congr_set (shells_eventually_eq (Is := Is) hg sep j hj))
    (hn'.congr_set (shells_eventually_eq (Is := Is) hg sep j hk)) ht ht' heq

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.shells_normal_exists,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.shells_collarInj,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.shells_eventually_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
