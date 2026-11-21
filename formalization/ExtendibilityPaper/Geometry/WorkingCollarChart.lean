import ExtendibilityPaper.Geometry.WorkingCollar

/-!
# Signed collar coordinates on the actual attached source

The coordinate map uses the inward collar at depth `max 0 t` and the
attached strip at height `min t 0`. These continuous formulas agree at the
seam and preserve every boundary source point separately.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A real signed depth clipped into the inward half-line. -/
def inwardHalf (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 (fun _ => max 0 t), le_max_left _ _⟩

@[simp] theorem inwardHalf_coord (t : ℝ) : (inwardHalf t).val 0 = max 0 t := rfl

theorem inwardHalf_eq_zero {t : ℝ} (ht : t ≤ 0) : inwardHalf t = 0 := by
  apply Subtype.ext
  ext i
  change max 0 t = 0
  exact max_eq_left ht

@[simp] theorem inwardHalf_of_half (t : EuclideanHalfSpace 1) : inwardHalf (t.val 0) = t := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  exact max_eq_right t.property

theorem continuous_inwardHalf : Continuous inwardHalf := by
  unfold inwardHalf
  fun_prop

/-- The closed signed band in the completion, with positive depth inward. -/
def signedChart (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (p : N × Icc (-a) b) : Completion f.boundary a :=
  ⟨(u.chart (p.1, inwardHalf p.2.val), min p.2.val 0), by
    by_cases ht : p.2.val ≤ 0
    · right
      refine ⟨?_, ?_⟩
      · rw [inwardHalf_eq_zero ht, u.boundary_eq]
        exact ⟨p.1, rfl⟩
      · rw [min_eq_left ht]
        exact ⟨p.2.property.1, ht⟩
    · exact Or.inl (min_eq_right (le_of_not_ge ht))⟩

@[simp] theorem signedChart_val (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (p : N × Icc (-a) b) :
    (signedChart u a b p).val =
      (u.chart (p.1, inwardHalf p.2.val), min p.2.val 0) := rfl

theorem signedChart_of_nonpos (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (p : N × Icc (-a) b) (ht : p.2.val ≤ 0) :
    signedChart u a b p = outer f.boundary a (p.1, ⟨p.2.val, p.2.property.1, ht⟩) := by
  apply Subtype.ext
  simp only [signedChart_val, outer_val, inwardHalf_eq_zero ht, u.boundary_eq,
    min_eq_left ht]

theorem signedChart_of_nonneg (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (p : N × Icc (-a) b) (ht : 0 ≤ p.2.val) :
    signedChart u a b p = original f.boundary a (u.chart (p.1, inwardHalf p.2.val)) := by
  apply Subtype.ext
  simp only [signedChart_val, original_val, min_eq_right ht]

theorem inward_mem_source (u : f.InnerNormalCollar normal R) {a b : ℝ}
    (hb : 0 ≤ b) (hbR : b < R) (p : N × Icc (-a) b) :
    (p.1, inwardHalf p.2.val) ∈ u.chart.source := by
  rw [u.source_eq]
  exact (max_le hb p.2.property.2).trans_lt hbR

theorem continuous_signedChart (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) : Continuous (signedChart u a b) := by
  have hi : Continuous (fun p : N × Icc (-a) b => (p.1, inwardHalf p.2.val)) :=
    continuous_fst.prodMk (continuous_inwardHalf.comp
      (continuous_subtype_val.comp continuous_snd))
  have hc := u.chart.continuousOn.comp_continuous hi (inward_mem_source u hb hbR)
  exact (hc.prodMk ((continuous_subtype_val.comp continuous_snd).min continuous_const)).subtype_mk _

theorem signedChart_injective (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) : Function.Injective (signedChart u a b) := by
  intro p q hpq
  have hi := u.chart.injOn (inward_mem_source u hb hbR p) (inward_mem_source u hb hbR q)
    (congrArg (fun z : Completion f.boundary a => z.val.1) hpq)
  have hmax : max 0 p.2.val = max 0 q.2.val :=
    congrArg (fun z : N × EuclideanHalfSpace 1 => z.2.val 0) hi
  have hmin : min p.2.val 0 = min q.2.val 0 :=
    congrArg (fun z : Completion f.boundary a => z.val.2) hpq
  refine Prod.ext ?_ ?_
  · exact congrArg (fun z : N × EuclideanHalfSpace 1 => z.1) hi
  apply Subtype.ext
  have hp := min_add_max p.2.val 0
  have hq := min_add_max q.2.val 0
  rw [max_comm p.2.val 0] at hp
  rw [max_comm q.2.val 0] at hq
  linarith

theorem signedChart_isClosedEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M]
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) :
    IsClosedEmbedding (signedChart u a b) := by
  let : CompactSpace N := f.boundary.compactSpace
  exact (continuous_signedChart u a b hb hbR).isClosedEmbedding
    (signedChart_injective u a b hb hbR)

/-- The attached and original pieces satisfy one literal signed normal formula. -/
theorem extendedMap_signedChart (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (p : N × Icc (-a) b) :
    extendedMap f normal a (signedChart u a b p) =
      f.boundaryMap p.1 - p.2.val • normal.map p.1 := by
  by_cases ht : p.2.val ≤ 0
  · rw [signedChart_of_nonpos u a b p ht, extendedMap_outer]
  · rw [signedChart_of_nonneg u a b p (le_of_not_ge ht), extendedMap_original,
      u.normal_formula _ (inward_mem_source u hb hbR p)]
    simp only [ImmersedRegion.collarParameter, inwardHalf_coord, max_eq_right (le_of_not_ge ht)]

/-- A neighborhood containing the full exterior strip and an open inward
band. It is relative-open at the new outer boundary. -/
def openBand (u : f.InnerNormalCollar normal R) (a c : ℝ) :
    Set (Completion f.boundary a) :=
  {z | z.val.1 ∈ u.chart '' {p | ImmersedRegion.collarParameter p < c}}

theorem outer_mem_openBand (u : f.InnerNormalCollar normal R) (a c : ℝ)
    (hc : 0 < c) (p : N × Icc (-a) 0) : outer f.boundary a p ∈ openBand u a c := by
  exact ⟨(p.1, 0), hc, u.boundary_eq p.1⟩

theorem original_boundary_mem_openBand (u : f.InnerNormalCollar normal R) (a c : ℝ)
    (hc : 0 < c) (n : N) : original f.boundary a (f.boundary.inclusion n) ∈ openBand u a c := by
  exact ⟨(n, 0), hc, u.boundary_eq n⟩

theorem isOpen_openBand (u : f.InnerNormalCollar normal R) (a c : ℝ) (hcR : c ≤ R) :
    IsOpen (openBand u a c) := by
  have hs : IsOpen {p : N × EuclideanHalfSpace 1 | ImmersedRegion.collarParameter p < c} := by
    apply isOpen_lt _ continuous_const
    unfold ImmersedRegion.collarParameter
    fun_prop
  have hsource : {p : N × EuclideanHalfSpace 1 | ImmersedRegion.collarParameter p < c} ⊆
      u.chart.source := by
    intro p hp
    rw [u.source_eq]
    exact hp.trans_le hcR
  exact (u.chart.isOpen_image_of_subset_source hs hsource).preimage
    (continuous_fst.comp continuous_subtype_val)

/-- The coordinate image of a smaller, half-open band is exactly the open
collar neighborhood in the completion. -/
theorem signedChart_image_lt (u : f.InnerNormalCollar normal R) (a b c : ℝ)
    (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) :
    signedChart u a b '' {p | p.2.val < c} = openBand u a c := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, inwardHalf p.2.val), max_lt hc hp, rfl⟩
  · intro hz
    rcases z.property with ht | ⟨⟨n, hn⟩, ht⟩
    · obtain ⟨p, hp, he⟩ := hz
      have hp0 : 0 ≤ ImmersedRegion.collarParameter p := ImmersedRegion.collarParameter_nonneg p
      let q : N × Icc (-a) b :=
        (p.1, ⟨ImmersedRegion.collarParameter p, (neg_nonpos.mpr ha).trans hp0,
          hp.le.trans hcb⟩)
      refine ⟨q, hp, ?_⟩
      rw [signedChart_of_nonneg u a b q hp0]
      apply Subtype.ext
      refine Prod.ext ?_ ht.symm
      change u.chart (p.1, inwardHalf (p.2.val 0)) = z.val.1
      rw [inwardHalf_of_half]
      exact he
    · let q : N × Icc (-a) b := (n, ⟨z.val.2, ht.1, ht.2.trans (hc.le.trans hcb)⟩)
      refine ⟨q, ht.2.trans_lt hc, ?_⟩
      rw [signedChart_of_nonpos u a b q ht.2]
      exact Subtype.ext (Prod.ext hn rfl)

theorem isOpen_signedChart_image_lt (u : f.InnerNormalCollar normal R) (a b c : ℝ)
    (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) (hcR : c ≤ R) :
    IsOpen (signedChart u a b '' {p | p.2.val < c}) := by
  rw [signedChart_image_lt u a b c ha hc hcb]
  exact isOpen_openBand u a c hcR

/-- Restriction of the signed collar to a relative-open band, including
the new closed exterior boundary. -/
def openSignedChart (u : f.InnerNormalCollar normal R) (a b c : ℝ)
    (p : {p : N × Icc (-a) b // p.2.val < c}) : Completion f.boundary a :=
  signedChart u a b p.val

theorem openSignedChart_isOpenEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M]
    (u : f.InnerNormalCollar normal R) (a b c : ℝ)
    (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) (hbR : b < R) :
    IsOpenEmbedding (openSignedChart u a b c) := by
  refine ⟨(signedChart_isClosedEmbedding u a b (hc.le.trans hcb) hbR).isEmbedding.comp
    IsEmbedding.subtypeVal, ?_⟩
  change IsOpen (range (signedChart u a b ∘ Subtype.val))
  have hr : range (Subtype.val : {p : N × Icc (-a) b // p.2.val < c} → N × Icc (-a) b) =
      {p | p.2.val < c} := by ext p; simp
  rw [range_comp, hr]
  exact isOpen_signedChart_image_lt u a b c ha hc hcb (hcb.trans hbR.le)

@[simp] theorem extendedMap_openSignedChart (u : f.InnerNormalCollar normal R) (a b c : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (p : {p : N × Icc (-a) b // p.2.val < c}) :
    extendedMap f normal a (openSignedChart u a b c p) =
      f.boundaryMap p.val.1 - p.val.2.val • normal.map p.val.1 :=
  extendedMap_signedChart u a b hb hbR p.val

/-- Away from the old seam, the original interior is open in the completion. -/
theorem original_interior_image (a : ℝ) :
    original f.boundary a '' (range f.boundary.inclusion)ᶜ =
      {z : Completion f.boundary a | z.val.1 ∉ range f.boundary.inclusion} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    have ht : z.val.2 = 0 := z.property.resolve_right (fun h => hz h.1)
    exact ⟨z.val.1, hz, Subtype.ext (Prod.ext rfl ht.symm)⟩

theorem isOpen_original_interior [IsManifold (𝓡∂ d) ∞ M] (a : ℝ) :
    IsOpen (original f.boundary a '' (range f.boundary.inclusion)ᶜ) := by
  rw [original_interior_image]
  exact f.boundary.isClosedEmbedding.isClosed_range.isOpen_compl.preimage
    (continuous_fst.comp continuous_subtype_val)

/-- Every point lies in either the signed collar neighborhood or the
unchanged source interior. This is the open cover used for local proofs. -/
theorem openBand_union_original_interior (u : f.InnerNormalCollar normal R) (a c : ℝ)
    (hc : 0 < c) :
    openBand u a c ∪ original f.boundary a '' (range f.boundary.inclusion)ᶜ = univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases hz : z.val.1 ∈ range f.boundary.inclusion
  · left
    obtain ⟨n, hn⟩ := hz
    exact ⟨(n, 0), hc, (u.boundary_eq n).trans hn⟩
  · right
    rw [original_interior_image]
    exact hz

end ExtendibilityPaper.Geometry.WorkingCollar
