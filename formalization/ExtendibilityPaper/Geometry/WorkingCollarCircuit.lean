import ExtendibilityPaper.Geometry.CircuitTransfer
import ExtendibilityPaper.Geometry.WorkingCollarChart
import ExtendibilityPaper.Geometry.WorkingCollarRegions

/-!
# Actual source circuits in the attached working collar

The source tube is restricted to a closed outward-coordinate band and placed
in the completion by reversing the signed collar coordinate. The complement
of that band is the untouched original core. Restriction and placement retain
the original parallel indexing, and physical formulas agree literally.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

abbrev OutwardBand (N : Type*) (a b : ℝ) := N × Icc (-b) a

def bandProjection (a b : ℝ) (p : OutwardBand N a b) : N × ℝ := (p.1, p.2.val)

omit [TopologicalSpace N] in
theorem bandProjection_injective (a b : ℝ) :
    Function.Injective (bandProjection (N := N) a b) := by
  intro p q h
  exact Prod.ext (congrArg (fun p : N × ℝ => p.1) h)
    (Subtype.ext (congrArg (fun p : N × ℝ => p.2) h))

/-- Outward and inward signed depths differ by a sign. -/
def outwardToSigned (a b : ℝ) : OutwardBand N a b ≃ N × Icc (-a) b where
  toFun p := (p.1, ⟨-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
  invFun p := (p.1, ⟨-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def outwardPlacement (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (p : OutwardBand N a b) : Completion f.boundary a :=
  signedChart u a b (outwardToSigned a b p)

@[simp] theorem outwardPlacement_height (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (p : OutwardBand N a b) :
    (outwardPlacement u a b p).val.2 = min (-p.2.val) 0 := rfl

theorem outwardPlacement_injective (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) :
    Function.Injective (outwardPlacement u a b) :=
  (signedChart_injective u a b hb hbR).comp (outwardToSigned a b).injective

theorem continuous_outwardPlacement (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) :
    Continuous (outwardPlacement u a b) := by
  apply (continuous_signedChart u a b hb hbR).comp
  exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

theorem outwardPlacement_isClosedEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) :
    IsClosedEmbedding (outwardPlacement u a b) := by
  let : CompactSpace N := f.boundary.compactSpace
  exact (continuous_outwardPlacement u a b hb hbR).isClosedEmbedding
    (outwardPlacement_injective u a b hb hbR)

theorem extendedMap_outwardPlacement (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (p : OutwardBand N a b) :
    extendedMap f normal a (outwardPlacement u a b p) =
      f.sourceOffsetMap normal (bandProjection a b p) := by
  rw [outwardPlacement, extendedMap_signedChart u a b hb hbR]
  simp only [outwardToSigned, Equiv.coe_fn_mk, bandProjection,
    ImmersedRegion.sourceOffsetMap, neg_smul, sub_neg_eq_add]

theorem outer_mem_range_outwardPlacement (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (p : N × Icc (-a) 0) :
    outer f.boundary a p ∈ range (outwardPlacement u a b) := by
  let q : OutwardBand N a b :=
    (p.1, ⟨-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
  refine ⟨q, ?_⟩
  rw [outwardPlacement, signedChart_of_nonpos u a b _ (by
    change -(-p.2.val) ≤ 0
    simpa only [neg_neg] using p.2.property.2)]
  apply congrArg (outer f.boundary a)
  exact Prod.ext rfl (Subtype.ext (neg_neg _))

/-- Every point outside the placed band belongs to the unchanged original source. -/
theorem outside_outwardPlacement_height (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) {z : Completion f.boundary a}
    (hz : z ∉ range (outwardPlacement u a b)) : z.val.2 = 0 := by
  rcases z.property with ht | ⟨⟨n, hn⟩, ht⟩
  · exact ht
  · have he : outer f.boundary a (n, ⟨z.val.2, ht⟩) = z :=
      Subtype.ext (Prod.ext hn rfl)
    exact (hz (he ▸ outer_mem_range_outwardPlacement u a b hb (n, ⟨z.val.2, ht⟩))).elim

def untouchedCore (u : f.InnerNormalCollar normal R) (a b : ℝ) :
    Set (Completion f.boundary a) := (range (outwardPlacement u a b))ᶜ

def cutRegion (u : f.InnerNormalCollar normal R) (a b s : ℝ) :
    Set (Completion f.boundary a) :=
  untouchedCore u a b ∪ outwardPlacement u a b '' {p | p.2.val ≤ s}

theorem cutRegion_mono (u : f.InnerNormalCollar normal R) (a b : ℝ) :
    Monotone (cutRegion u a b) := by
  intro s t hst
  exact union_subset_union_right _ (image_mono (fun _ hp => hp.trans hst))

/-- For nonnegative cutoffs this is the literal closed outer-depth cutoff. -/
theorem mem_cutRegion_iff (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s) (z : Completion f.boundary a) :
    z ∈ cutRegion u a b s ↔ -s ≤ z.val.2 := by
  constructor
  · rintro (hz | ⟨p, hp, rfl⟩)
    · rw [outside_outwardPlacement_height u a b hb hz]
      exact neg_nonpos.mpr hs
    · rw [outwardPlacement_height]
      exact le_min (neg_le_neg hp) (neg_nonpos.mpr hs)
  · intro hz
    by_cases hr : z ∈ range (outwardPlacement u a b)
    · obtain ⟨p, rfl⟩ := hr
      right
      refine ⟨p, ?_, rfl⟩
      have hh := hz.trans (min_le_left (-p.2.val) 0)
      exact neg_le_neg_iff.mp hh
    · exact Or.inl hr

theorem cutRegion_eq_height (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    cutRegion u a b s = {z | -s ≤ z.val.2} :=
  Set.ext (mem_cutRegion_iff u a b hb hs)

theorem cutRegion_zero (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) :
    cutRegion u a b 0 = visibleRegion f.boundary a := by
  ext z
  rw [mem_cutRegion_iff u a b hb le_rfl, mem_visibleRegion, neg_zero]
  have hz : z.val.2 ≤ 0 := z.property.elim (fun h => h.le) (fun h => h.2.2)
  exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩

theorem cutRegion_subset_witnessRegion (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) {s w : ℝ} (hs : 0 ≤ s) (hsw : s < w) :
    cutRegion u a b s ⊆ witnessRegion f.boundary a w := by
  intro z hz
  exact (neg_lt_neg hsw).trans_le ((mem_cutRegion_iff u a b hb hs z).mp hz)

/-- The actual source circuit, restricted to the band and faithfully placed. -/
def transferCircuit (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (C : Circuit (N × ℝ)) :
    Circuit (Completion f.boundary a) :=
  (C.pullback (bandProjection a b)).image (outwardPlacement u a b)
    (outwardPlacement_injective u a b hb hbR)

@[simp] theorem transferCircuit_length (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (C : Circuit (N × ℝ)) :
    (transferCircuit u a b hb hbR C).length = C.length := by
  simp only [transferCircuit, Circuit.image_length, Circuit.pullback_length]

theorem transferCircuit_counts (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (C : Circuit (N × ℝ)) :
    (transferCircuit u a b hb hbR C).map Layer.count = C.map Layer.count := by
  rw [transferCircuit, Circuit.image_counts, Circuit.pullback_counts]

/-- Restricting the tube run and retaining the original core gives an actual
run on the completion, even before support containment in the band is known. -/
theorem transferCircuit_transforms (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) {C : Circuit (N × ℝ)} {s t : ℝ}
    (h : C.Transforms {p | p.2 ≤ s} {p | p.2 ≤ t}) :
    (transferCircuit u a b hb hbR C).Transforms
      (cutRegion u a b s) (cutRegion u a b t) := by
  have ht := (h.pullback (bandProjection a b)).image_union_untouched
    (outwardPlacement u a b) (outwardPlacement_injective u a b hb hbR)
    (K := untouchedCore u a b) (by
      intro L hL i
      apply Set.disjoint_left.mpr
      rintro z hz ⟨p, hp, rfl⟩
      exact hz ⟨p, rfl⟩)
  simpa only [transferCircuit, cutRegion, union_comm, Set.preimage_ofPred_eq,
    bandProjection] using ht

def sourceBand (a b : ℝ) : Set (N × ℝ) := {p | p.2 ∈ Icc (-b) a}

omit [TopologicalSpace N] in
theorem bandProjection_image_preimage (a b : ℝ) (S : Set (N × ℝ)) :
    bandProjection a b '' (bandProjection a b ⁻¹' S) = S ∩ sourceBand a b := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, q.2.property⟩
  · rintro ⟨hp, hb⟩
    exact ⟨(p.1, ⟨p.2, hb⟩), hp, rfl⟩

omit [TopologicalSpace N] in
theorem bandProjection_image_preimage_of_subset (a b : ℝ) {S : Set (N × ℝ)}
    (hS : S ⊆ sourceBand a b) :
    bandProjection a b '' (bandProjection a b ⁻¹' S) = S := by
  rw [bandProjection_image_preimage, inter_eq_left.mpr hS]

omit [TopologicalSpace N] in
/-- The original gate is recovered exactly when its support lies in the band.
This records that restriction has not clipped input, output, or support. -/
theorem gate_restriction_unclipped (a b : ℝ) (g : Gate (N × ℝ))
    (hg : g.support ⊆ sourceBand a b) :
    (g.pullback (bandProjection a b)).image (bandProjection a b) = g := by
  have hs := bandProjection_image_preimage_of_subset a b hg
  have hi := bandProjection_image_preimage_of_subset a b (g.input_subset.trans hg)
  have ho := bandProjection_image_preimage_of_subset a b (g.output_subset.trans hg)
  cases g
  unfold Gate.image Gate.pullback
  congr 1

def transferGate (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (g : Gate (N × ℝ)) : Gate (Completion f.boundary a) :=
  (g.pullback (bandProjection a b)).image (outwardPlacement u a b)

theorem transferGate_support (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (g : Gate (N × ℝ)) :
    (transferGate u a b g).support =
      outwardPlacement u a b '' (bandProjection a b ⁻¹' g.support) := rfl

theorem transferGate_physical_support (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (g : Gate (N × ℝ)) :
    extendedMap f normal a '' (transferGate u a b g).support =
      f.sourceOffsetMap normal '' (g.support ∩ sourceBand a b) := by
  ext y
  constructor
  · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨bandProjection a b p, ⟨hp, p.2.property⟩,
      (extendedMap_outwardPlacement u a b hb hbR p).symm⟩
  · rintro ⟨p, ⟨hp, hband⟩, rfl⟩
    let q : OutwardBand N a b := (p.1, ⟨p.2, hband⟩)
    exact ⟨outwardPlacement u a b q, ⟨q, hp, rfl⟩,
      extendedMap_outwardPlacement u a b hb hbR q⟩

theorem transferGate_physical_support_unclipped (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (g : Gate (N × ℝ))
    (hg : g.support ⊆ sourceBand a b) :
    extendedMap f normal a '' (transferGate u a b g).support =
      f.sourceOffsetMap normal '' g.support := by
  rw [transferGate_physical_support u a b hb hbR, inter_eq_left.mpr hg]

theorem transferGate_physical_injOn (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (g : Gate (N × ℝ))
    (hg : InjOn (f.sourceOffsetMap normal) g.support) :
    InjOn (extendedMap f normal a) (transferGate u a b g).support := by
  rintro z ⟨p, hp, rfl⟩ w ⟨q, hq, rfl⟩ hpq
  rw [extendedMap_outwardPlacement u a b hb hbR,
    extendedMap_outwardPlacement u a b hb hbR] at hpq
  exact congrArg (outwardPlacement u a b)
    (bandProjection_injective a b (hg hp hq hpq))

/-- Every placed gate retains its original source gate and parallel index. -/
theorem transferCircuit_gate_provenance (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (C : Circuit (N × ℝ))
    {L : Layer (Completion f.boundary a)} (hL : L ∈ transferCircuit u a b hb hbR C) :
    ∃ L₀ ∈ C, L = (L₀.pullback (bandProjection a b)).image (outwardPlacement u a b)
      (outwardPlacement_injective u a b hb hbR) := by
  obtain ⟨L₁, hL₁, rfl⟩ := List.mem_map.mp hL
  obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL₁
  exact ⟨L₀, hL₀, rfl⟩

theorem transferCircuit_physical_injOn (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (C : Circuit (N × ℝ))
    (hC : ∀ L ∈ C, ∀ i, InjOn (f.sourceOffsetMap normal) (L.gate i).support) :
    ∀ L ∈ transferCircuit u a b hb hbR C, ∀ i,
      InjOn (extendedMap f normal a) (L.gate i).support := by
  intro L hL i
  obtain ⟨L₀, hL₀, rfl⟩ := transferCircuit_gate_provenance u a b hb hbR C hL
  exact transferGate_physical_injOn u a b hb hbR _ (hC L₀ hL₀ i)

/-- The exact signed physical formula transfers the original support matching. -/
theorem transferCircuit_supportsMap (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    {C : Circuit (N × ℝ)} {P : Circuit (Ambient d)}
    (h : Circuit.SupportsMap (f.sourceOffsetMap normal) C P) :
    Circuit.SupportsMap (extendedMap f normal a) (transferCircuit u a b hb hbR C) P :=
  (h.pullback (bandProjection a b)).image (outwardPlacement u a b)
    (outwardPlacement_injective u a b hb hbR) (extendedMap_outwardPlacement u a b hb hbR)

/-- Any later localization proof may use the already constructed physical
circuit's cone; the source transfer adds no depth factor. -/
theorem transferCircuit_physical_cone_subset (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    {C : Circuit (N × ℝ)} {P : Circuit (Ambient d)}
    (h : Circuit.SupportsMap (f.sourceOffsetMap normal) C P)
    {Q : Set (Completion f.boundary a)} {S : Set (Ambient d)}
    (hQ : Q ⊆ extendedMap f normal a ⁻¹' S) :
    (transferCircuit u a b hb hbR C).cone Q ⊆ extendedMap f normal a ⁻¹' P.cone S :=
  (transferCircuit_supportsMap u a b hb hbR h).cone_subset hQ

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.outwardPlacement_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_outwardPlacement,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_zero,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_eq_height,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_subset_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_transforms,
      ``ExtendibilityPaper.Geometry.WorkingCollar.gate_restriction_unclipped,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_physical_support_unclipped,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_physical_injOn,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_supportsMap,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_physical_cone_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
