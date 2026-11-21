import ExtendibilityPaper.Geometry.TameGrowthReconstructionCompletion

/-!
# Completing a whole inward round-enclosure branch

A branch may extend much further inward than the width of the attached
outer collar. Its strict signed strip is placed into the genuine completion
without clipping, retaining its open embedding, physical right inverse,
and full range inside the strict witness. The inward width is independent
of the outward width; the round-enclosure specialization uses `R/4` inward
and `8*r` outward.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Place a whole strict-strip source branch in the actual completion.
The inward band width `b` is independent of the attached outer width `a`. -/
def completeStrictSourceBranch (u : f.InnerNormalCollar normal R) (a b : ℝ)
    {w : ℝ} (hwa : w ≤ a) {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) : V → Completion f.boundary a :=
  completeSourceBranch u a b branch (fun z => ⟨(hstrip z).1.le,(hstrip z).2.le.trans hwa⟩)

/-- Completion retains the exact physical section on the whole domain. -/
theorem completeStrictSourceBranch_rightInverse (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) {w : ℝ} (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val) (z : V) :
    extendedMap f normal a (completeStrictSourceBranch u a b hwa branch hstrip z) = z.val :=
  completeSourceBranch_rightInverse u a b hb hbR branch _ hright z

/-- Strict inward placement is open across the original source seam. -/
theorem completeStrictSourceBranch_isOpenEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 < b) (hbR : b < R) {w : ℝ} (hw : 0 < w) (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) (hopen : IsOpenEmbedding branch) :
    IsOpenEmbedding (completeStrictSourceBranch u a b hwa branch hstrip) :=
  completeSourceBranch_isOpenEmbedding u a b (hw.le.trans hwa) hb hbR branch _
    (fun z => (hstrip z).1) hopen

/-- Every point of the completed branch, including points away from any
gate support, lies inside the strict outer witness. -/
theorem completeStrictSourceBranch_range_subset_witnessRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ) {w : ℝ} (hw : 0 < w) (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) :
    Set.range (completeStrictSourceBranch u a b hwa branch hstrip) ⊆
      witnessRegion f.boundary a w :=
  completeSourceBranch_range_subset_witnessRegion u a b hw branch _ (fun z => (hstrip z).2)

/-- The full source-branch range is transferred literally, without loss at
any inward depth allowed by the strict band. -/
theorem completeStrictSourceBranch_range (u : f.InnerNormalCollar normal R)
    (a b : ℝ) {w : ℝ} (hwa : w ≤ a) {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) :
    Set.range (completeStrictSourceBranch u a b hwa branch hstrip) =
      outwardPlacement u a b '' (bandProjection a b ⁻¹' Set.range branch) := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨((branch z).1,⟨(branch z).2,(hstrip z).1.le,(hstrip z).2.le.trans hwa⟩),?_,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨q,⟨z,hz⟩,rfl⟩
    refine ⟨z,?_⟩
    apply congrArg (outwardPlacement u a b)
    apply bandProjection_injective a b
    exact hz

/-- Any source set lying on the selected branch remains on that same
completed branch after band placement. -/
theorem completeStrictSourceBranch_contains_transfer (u : f.InnerNormalCollar normal R)
    (a b : ℝ) {w : ℝ} (hwa : w ≤ a) {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) {A : Set (N × ℝ)}
    (hA : A ⊆ Set.range branch) :
    outwardPlacement u a b '' (bandProjection a b ⁻¹' A) ⊆
      Set.range (completeStrictSourceBranch u a b hwa branch hstrip) := by
  rw [completeStrictSourceBranch_range]
  exact Set.image_mono (Set.preimage_mono hA)

/-- The completed branch contains the entire transferred gate support. -/
theorem completeStrictSourceBranch_contains_gate (u : f.InnerNormalCollar normal R)
    (a b : ℝ) {w : ℝ} (hwa : w ≤ a) {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) {gate : Gate (N × ℝ)}
    (hsupport : gate.support ⊆ Set.range branch) :
    (transferGate u a b gate).support ⊆
      Set.range (completeStrictSourceBranch u a b hwa branch hstrip) :=
  completeStrictSourceBranch_contains_transfer u a b hwa branch hstrip hsupport

/-- The source gate is not clipped, and all three transferred gate sets
are the exact physical preimages on the completed branch. -/
theorem completeStrictSourceBranch_gate_exact (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) {w : ℝ} (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val)
    {gate : Gate (N × ℝ)} {physicalGate : Gate (Ambient d)}
    (hsupport : gate.support ⊆ Set.range branch)
    (himage : gate.image (f.sourceOffsetMap normal) = physicalGate) :
    let B := completeStrictSourceBranch u a b hwa branch hstrip
    let G := transferGate u a b gate
    G.image (extendedMap f normal a) = physicalGate ∧
      Set.InjOn (extendedMap f normal a) G.support ∧
      G.support = Set.range B ∩ extendedMap f normal a ⁻¹' physicalGate.support ∧
      G.input = Set.range B ∩ extendedMap f normal a ⁻¹' physicalGate.input ∧
      G.output = Set.range B ∩ extendedMap f normal a ⁻¹' physicalGate.output := by
  dsimp only
  have hband : gate.support ⊆ sourceBand a b := by
    intro p hp
    obtain ⟨z,rfl⟩ := hsupport hp
    exact ⟨(hstrip z).1.le,(hstrip z).2.le.trans hwa⟩
  have him := (transferGate_physical_image_unclipped u a b hb hbR gate hband).trans himage
  have hc := completeStrictSourceBranch_contains_gate u a b hwa branch hstrip hsupport
  have hr := completeStrictSourceBranch_rightInverse u a b hb hbR hwa branch hstrip hright
  exact ⟨him,(injOn_range_section _ _ hr).mono hc,
    Gate.sets_eq_branch_preimage _ _ hr hc him⟩

/-- A generic complete ball or enclosure branch, with strict witness
containment and an adapter for every source set on that branch. -/
theorem exists_completeSourceBranch_in_witness [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 < b) (hbR : b < R) {w : ℝ} (hw : 0 < w) (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hopen : IsOpenEmbedding branch)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) :
    ∃ B : V → Completion f.boundary a,
      IsOpenEmbedding B ∧ (∀ z, extendedMap f normal a (B z) = z.val) ∧
      Set.range B ⊆ witnessRegion f.boundary a w ∧
      (∀ A : Set (N × ℝ), A ⊆ Set.range branch →
        outwardPlacement u a b '' (bandProjection a b ⁻¹' A) ⊆ Set.range B) ∧
      (∀ gate : Gate (N × ℝ), gate.support ⊆ Set.range branch →
        (transferGate u a b gate).support ⊆ Set.range B) := by
  exact ⟨completeStrictSourceBranch u a b hwa branch hstrip,
    completeStrictSourceBranch_isOpenEmbedding u a b hb hbR hw hwa branch hstrip hopen,
    completeStrictSourceBranch_rightInverse u a b hb.le hbR hwa branch hstrip hright,
    completeStrictSourceBranch_range_subset_witnessRegion u a b hw hwa branch hstrip,
    fun _ hA => completeStrictSourceBranch_contains_transfer u a b hwa branch hstrip hA,
    fun _ hG => completeStrictSourceBranch_contains_gate u a b hwa branch hstrip hG⟩

/-- The round enclosure may reach depth `R/4` inward while the actual
completion adds only `8*r` outward. Its whole branch lies in the strict
height-`2*r` witness, with no requirement that inward depths exceed `-8*r`. -/
theorem exists_roundEnclosure_completion_branch [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) {r : ℝ} (hr : 0 < r) {V : Set (Ambient d)}
    (branch : V → N × ℝ) (hopen : IsOpenEmbedding branch)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-(R/4)) (2*r)) :
    ∃ B : V → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧ (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ witnessRegion f.boundary (8*r) (2*r) ∧
      (∀ A : Set (N × ℝ), A ⊆ Set.range branch →
        outwardPlacement u (8*r) (R/4) '' (bandProjection (8*r) (R/4) ⁻¹' A) ⊆ Set.range B) ∧
      (∀ gate : Gate (N × ℝ), gate.support ⊆ Set.range branch →
        (transferGate u (8*r) (R/4) gate).support ⊆ Set.range B) :=
  exists_completeSourceBranch_in_witness u (8*r) (R/4) (by positivity) (by linarith)
    (by positivity : 0 < 2*r) (by linarith) branch hopen hright hstrip

/-- Outward placement depends on the actual source point and signed height,
not on the auxiliary inward band used to type that point. -/
theorem outwardPlacement_eq_of_projection_eq (u : f.InnerNormalCollar normal R)
    (a b₀ b : ℝ) (p₀ : OutwardBand N a b₀) (p : OutwardBand N a b)
    (h : bandProjection a b₀ p₀ = bandProjection a b p) :
    outwardPlacement u a b₀ p₀ = outwardPlacement u a b p := by
  have hn := congrArg (fun z : N × ℝ => z.1) h
  have ht := congrArg (fun z : N × ℝ => z.2) h
  apply Subtype.ext
  change (u.chart (p₀.1,inwardHalf (-p₀.2.val)),min (-p₀.2.val) 0) =
    (u.chart (p.1,inwardHalf (-p.2.val)),min (-p.2.val) 0)
  change p₀.1 = p.1 at hn
  change p₀.2.val = p.2.val at ht
  rw [hn,ht]

/-- Any source set on the selected branch has its placement in that same
completed branch, regardless of the inward depth used for the source set. -/
theorem completeStrictSourceBranch_contains_transfer_any_depth
    (u : f.InnerNormalCollar normal R) (a b₀ b : ℝ) {w : ℝ} (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) {A : Set (N × ℝ)}
    (hA : A ⊆ Set.range branch) :
    outwardPlacement u a b₀ '' (bandProjection a b₀ ⁻¹' A) ⊆
      Set.range (completeStrictSourceBranch u a b hwa branch hstrip) := by
  rintro p ⟨q,hq,rfl⟩
  obtain ⟨z,hz⟩ := hA hq
  refine ⟨z,?_⟩
  exact outwardPlacement_eq_of_projection_eq u a b b₀
    ((branch z).1,⟨(branch z).2,(hstrip z).1.le,(hstrip z).2.le.trans hwa⟩) q hz

/-- Complete gate support transferred through any inward band remains on
the deeper completed enclosure branch. -/
theorem completeStrictSourceBranch_contains_gate_any_depth
    (u : f.InnerNormalCollar normal R) (a b₀ b : ℝ) {w : ℝ} (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) {gate : Gate (N × ℝ)}
    (hsupport : gate.support ⊆ Set.range branch) :
    (transferGate u a b₀ gate).support ⊆
      Set.range (completeStrictSourceBranch u a b hwa branch hstrip) :=
  completeStrictSourceBranch_contains_transfer_any_depth u a b₀ b hwa branch hstrip hsupport

/-- Moving an admitted source set to another inward band changes no
completed points. Only membership in the receiving band is required. -/
theorem outwardPlacement_image_subset_of_subset_band
    (u : f.InnerNormalCollar normal R) (a b₀ b : ℝ) {A : Set (N × ℝ)}
    (hA : A ⊆ sourceBand a b) :
    outwardPlacement u a b₀ '' (bandProjection a b₀ ⁻¹' A) ⊆
      outwardPlacement u a b '' (bandProjection a b ⁻¹' A) := by
  rintro p ⟨q,hq,rfl⟩
  refine ⟨(q.1,⟨q.2.val,hA hq⟩),hq,?_⟩
  exact outwardPlacement_eq_of_projection_eq u a b b₀ _ q rfl

/-- Two band transfers are exactly the same gate whenever neither clips
its support. Input and output equality follow from their support inclusion. -/
theorem transferGate_eq_of_support_bands (u : f.InnerNormalCollar normal R)
    (a b₀ b : ℝ) (gate : Gate (N × ℝ))
    (h₀ : gate.support ⊆ sourceBand a b₀) (h : gate.support ⊆ sourceBand a b) :
    transferGate u a b₀ gate = transferGate u a b gate := by
  have heq (A : Set (N × ℝ)) (hA : A ⊆ gate.support) :
      outwardPlacement u a b₀ '' (bandProjection a b₀ ⁻¹' A) =
        outwardPlacement u a b '' (bandProjection a b ⁻¹' A) :=
    Set.Subset.antisymm
      (outwardPlacement_image_subset_of_subset_band u a b₀ b (hA.trans h))
      (outwardPlacement_image_subset_of_subset_band u a b b₀ (hA.trans h₀))
  have hs := heq gate.support (Subset.refl _)
  have hi := heq gate.input gate.input_subset
  have ho := heq gate.output gate.output_subset
  cases gate
  unfold transferGate Gate.image Gate.pullback
  congr 1

/-- The full physical image and all branch-restricted gate sets remain exact
when the gate uses one inward band and its enclosure branch uses another.
The support bound in the gate's own band is precisely the no-clipping condition. -/
theorem completeStrictSourceBranch_gate_exact_any_depth
    (u : f.InnerNormalCollar normal R) (a b₀ b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    {w : ℝ} (hwa : w ≤ a) {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val)
    {gate : Gate (N × ℝ)} {physicalGate : Gate (Ambient d)}
    (hband₀ : gate.support ⊆ sourceBand a b₀)
    (hsupport : gate.support ⊆ Set.range branch)
    (himage : gate.image (f.sourceOffsetMap normal) = physicalGate) :
    let B := completeStrictSourceBranch u a b hwa branch hstrip
    let G := transferGate u a b₀ gate
    G.image (extendedMap f normal a) = physicalGate ∧
      Set.InjOn (extendedMap f normal a) G.support ∧
      G.support = Set.range B ∩ extendedMap f normal a ⁻¹' physicalGate.support ∧
      G.input = Set.range B ∩ extendedMap f normal a ⁻¹' physicalGate.input ∧
      G.output = Set.range B ∩ extendedMap f normal a ⁻¹' physicalGate.output := by
  have hband : gate.support ⊆ sourceBand a b := by
    intro p hp
    obtain ⟨z,rfl⟩ := hsupport hp
    exact ⟨(hstrip z).1.le,(hstrip z).2.le.trans hwa⟩
  dsimp only
  rw [transferGate_eq_of_support_bands u a b₀ b gate hband₀ hband]
  exact completeStrictSourceBranch_gate_exact u a b hb hbR hwa branch hstrip hright hsupport himage

/-- The round-enclosure branch admits sets and gates transferred at any
inward depth, in particular the macro circuit's depth `8*r`. -/
theorem exists_roundEnclosure_completion_branch_any_depth [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) {r : ℝ} (hr : 0 < r) {V : Set (Ambient d)}
    (branch : V → N × ℝ) (hopen : IsOpenEmbedding branch)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-(R/4)) (2*r)) :
    ∃ B : V → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧ (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ witnessRegion f.boundary (8*r) (2*r) ∧
      (∀ b₀ : ℝ, ∀ A : Set (N × ℝ), A ⊆ Set.range branch →
        outwardPlacement u (8*r) b₀ '' (bandProjection (8*r) b₀ ⁻¹' A) ⊆ Set.range B) ∧
      (∀ b₀ : ℝ, ∀ gate : Gate (N × ℝ), gate.support ⊆ Set.range branch →
        (transferGate u (8*r) b₀ gate).support ⊆ Set.range B) := by
  have hwa : 2*r ≤ 8*r := by linarith
  exact ⟨completeStrictSourceBranch u (8*r) (R/4) hwa branch hstrip,
    completeStrictSourceBranch_isOpenEmbedding u (8*r) (R/4) (by positivity) (by linarith)
      (by positivity) hwa branch hstrip hopen,
    completeStrictSourceBranch_rightInverse u (8*r) (R/4) (by positivity) (by linarith)
      hwa branch hstrip hright,
    completeStrictSourceBranch_range_subset_witnessRegion u (8*r) (R/4) (by positivity)
      hwa branch hstrip,
    fun b₀ _ hA => completeStrictSourceBranch_contains_transfer_any_depth u (8*r) b₀ (R/4)
      hwa branch hstrip hA,
    fun b₀ _ hG => completeStrictSourceBranch_contains_gate_any_depth u (8*r) b₀ (R/4)
      hwa branch hstrip hG⟩

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_range,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_gate_exact,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_completeSourceBranch_in_witness,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_roundEnclosure_completion_branch,
      ``ExtendibilityPaper.Geometry.WorkingCollar.outwardPlacement_eq_of_projection_eq,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_contains_transfer_any_depth,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_eq_of_support_bands,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_gate_exact_any_depth,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_roundEnclosure_completion_branch_any_depth] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
