import ExtendibilityPaper.Geometry.WorkingCollarCircuit
import ExtendibilityPaper.Geometry.WorkingCollarRestriction

/-! Negative cuts remove the actual shallow inward collar. They are
independent of the width of the attached exterior strip, and strict depth
separation provides an open margin between compact cuts. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

theorem outwardPlacement_image_gt_neg (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) :
    outwardPlacement u a b '' {p | -k < p.2.val} = openBand u a k := by
  rw [← signedChart_image_lt u a b k ha hk hkb]
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨outwardToSigned a b p,?_,rfl⟩
    change -p.2.val < k
    change -k < p.2.val at hp
    linarith
  · rintro ⟨p,hp,rfl⟩
    refine ⟨(outwardToSigned a b).symm p,?_,?_⟩
    · change -k < -p.2.val
      exact neg_lt_neg hp
    · simp only [outwardPlacement,Equiv.apply_symm_apply]

/-- A negative cut is exactly the complement of the shallow inward band,
including the removal of the entire attached exterior collar. -/
theorem cutRegion_neg_eq_compl_openBand (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) :
    cutRegion u a b (-k) = (openBand u a k)ᶜ := by
  rw [← outwardPlacement_image_gt_neg u a b k ha hk hkb]
  have hinj := outwardPlacement_injective u a b (hk.le.trans hkb) hbR
  ext z
  constructor
  · rintro (hz | ⟨p,hp,rfl⟩) ⟨q,hq,heq⟩
    · exact hz ⟨q,heq⟩
    · have hqp := hinj heq
      subst q
      change p.2.val ≤ -k at hp
      change -k < p.2.val at hq
      exact (not_lt_of_ge hp) hq
  · intro hz
    by_cases hrange : z ∈ range (outwardPlacement u a b)
    · obtain ⟨p,rfl⟩ := hrange
      right
      refine ⟨p,?_,rfl⟩
      change p.2.val ≤ -k
      exact le_of_not_gt (fun hp => hz ⟨p,hp,rfl⟩)
    · exact Or.inl hrange

/-- The source-space description does not refer to a working width. -/
def deepOriginal (u : f.InnerNormalCollar normal R) (k : ℝ) : Set M :=
  (u.chart '' {p | ImmersedRegion.collarParameter p < k})ᶜ

/-- A real-coordinate form for comparing transported shallow collars. -/
theorem mem_deepOriginal_iff (u : f.InnerNormalCollar normal R) (k : ℝ) (x : M) :
    x ∈ deepOriginal u k ↔
      ∀ n t, 0 ≤ t → t < k → u.chart (n,inwardHalf t) ≠ x := by
  constructor
  · intro hx n t ht htk heq
    apply hx
    refine ⟨(n,inwardHalf t),?_,heq⟩
    change max 0 t < k
    rwa [max_eq_right ht]
  · intro hx ⟨p,hp,heq⟩
    apply hx p.1 (p.2.val 0) p.2.property hp
    rwa [inwardHalf_of_half]

theorem isClosed_deepOriginal (u : f.InnerNormalCollar normal R)
    (k : ℝ) (hkR : k ≤ R) : IsClosed (deepOriginal u k) := by
  exact (isOpen_openBand u 0 k hkR).isClosed_compl.preimage
    (continuous_original f.boundary 0)

theorem isCompact_deepOriginal [CompactSpace M] (u : f.InnerNormalCollar normal R)
    (k : ℝ) (hkR : k ≤ R) : IsCompact (deepOriginal u k) :=
  (isClosed_deepOriginal u k hkR).isCompact

theorem original_mem_cutRegion_neg_iff (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) (x : M) :
    original f.boundary a x ∈ cutRegion u a b (-k) ↔ x ∈ deepOriginal u k := by
  rw [cutRegion_neg_eq_compl_openBand u a b k ha hk hkb hbR]
  rfl

theorem cutRegion_neg_eq_original_image (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) :
    cutRegion u a b (-k) = original f.boundary a '' deepOriginal u k := by
  ext z
  constructor
  · intro hz
    have hvisible := (cutRegion_mono u a b (by linarith : -k ≤ 0)) hz
    rw [cutRegion_zero u a b (hk.le.trans hkb),mem_visibleRegion] at hvisible
    have he : original f.boundary a z.val.1 = z :=
      Subtype.ext (Prod.ext rfl hvisible.symm)
    refine ⟨z.val.1,?_,he⟩
    apply (original_mem_cutRegion_neg_iff u a b k ha hk hkb hbR _).mp
    rwa [he]
  · rintro ⟨x,hx,rfl⟩
    exact (original_mem_cutRegion_neg_iff u a b k ha hk hkb hbR x).mpr hx

/-- Changing the attached working width only reindexes the same original
source points in a negative cut. -/
theorem inclusion_image_cutRegion_neg (u : f.InnerNormalCollar normal R)
    {a c : ℝ} (hac : a ≤ c) (b k : ℝ)
    (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) :
    inclusion hac '' cutRegion u a b (-k) = cutRegion u c b (-k) := by
  rw [cutRegion_neg_eq_original_image u a b k ha hk hkb hbR,
    cutRegion_neg_eq_original_image u c b k (ha.trans hac) hk hkb hbR,
    image_image]
  congr 1

theorem inclusion_four_eight_image_cutRegion_neg (u : f.InnerNormalCollar normal R)
    {r : ℝ} (hr : 0 < r) (b k : ℝ) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) :
    inclusion (by linarith : 4*r ≤ 8*r) '' cutRegion u (4*r) b (-k) =
      cutRegion u (8*r) b (-k) :=
  inclusion_image_cutRegion_neg u (by linarith) b k (by positivity) hk hkb hbR

/-- The artificial endpoint chosen for the coordinate band does not
affect a cut above that endpoint. -/
theorem cutRegion_neg_independent_innerWidth (u : f.InnerNormalCollar normal R)
    (a b c k : ℝ) (ha : 0 ≤ a) (hk : 0 < k)
    (hkb : k ≤ b) (hkc : k ≤ c) (hbR : b < R) (hcR : c < R) :
    cutRegion u a b (-k) = cutRegion u a c (-k) := by
  rw [cutRegion_neg_eq_compl_openBand u a b k ha hk hkb hbR,
    cutRegion_neg_eq_compl_openBand u a c k ha hk hkc hcR]

theorem isClosed_cutRegion_neg (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) :
    IsClosed (cutRegion u a b (-k)) := by
  rw [cutRegion_neg_eq_compl_openBand u a b k ha hk hkb hbR]
  exact (isOpen_openBand u a k (hkb.trans hbR.le)).isClosed_compl

theorem isCompact_cutRegion_neg [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) :
    IsCompact (cutRegion u a b (-k)) :=
  (isClosed_cutRegion_neg u a b k ha hk hkb hbR).isCompact

/-- A positive gap in inward depth places the deeper compact cut in the
interior of the shallower cut. The open margin is the complement of an
actual closed collar band. -/
theorem cutRegion_neg_subset_interior [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b k₀ k₁ : ℝ) (ha : 0 ≤ a) (hk₀ : 0 < k₀) (hk : k₀ < k₁)
    (hk₁b : k₁ ≤ b) (hbR : b < R) :
    cutRegion u a b (-k₁) ⊆ interior (cutRegion u a b (-k₀)) := by
  have hk₀b : k₀ ≤ b := hk.le.trans hk₁b
  have hopen : IsOpen (range (signedChart u a k₀))ᶜ :=
    (signedChart_isClosedEmbedding u a k₀ hk₀.le (hk₀b.trans_lt hbR)).isClosed_range.isOpen_compl
  have hsmall : (range (signedChart u a k₀))ᶜ ⊆ cutRegion u a b (-k₀) := by
    rw [cutRegion_neg_eq_compl_openBand u a b k₀ ha hk₀ hk₀b hbR]
    apply compl_subset_compl.mpr
    rw [← signedChart_image_lt u a k₀ k₀ ha hk₀ le_rfl]
    exact image_subset_range _ _
  apply Subset.trans _ (hopen.subset_interior_iff.mpr hsmall)
  rw [cutRegion_neg_eq_compl_openBand u a b k₁ ha (hk₀.trans hk) hk₁b hbR]
  apply compl_subset_compl.mpr
  rintro z ⟨p,rfl⟩
  exact ⟨(p.1,inwardHalf p.2.val),max_lt (hk₀.trans hk) (p.2.property.2.trans_lt hk),rfl⟩

theorem deepCut_five_compact_and_subset_interior_three
    [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
    (u : f.InnerNormalCollar normal R) (a b : ℝ) {r : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hb : 5*r ≤ b) (hbR : b < R) :
    IsCompact (cutRegion u a b (-(5*r))) ∧
      cutRegion u a b (-(5*r)) ⊆ interior (cutRegion u a b (-(3*r))) :=
  ⟨isCompact_cutRegion_neg u a b (5*r) ha (by positivity) hb hbR,
    cutRegion_neg_subset_interior u a b (3*r) (5*r) ha (by positivity) (by linarith) hb hbR⟩

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_neg_eq_compl_openBand,
      ``ExtendibilityPaper.Geometry.WorkingCollar.mem_deepOriginal_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.isCompact_deepOriginal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_neg_eq_original_image,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_four_eight_image_cutRegion_neg,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_neg_independent_innerWidth,
      ``ExtendibilityPaper.Geometry.WorkingCollar.deepCut_five_compact_and_subset_interior_three] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
