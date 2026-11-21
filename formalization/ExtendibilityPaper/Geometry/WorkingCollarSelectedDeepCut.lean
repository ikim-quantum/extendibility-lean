import ExtendibilityPaper.Geometry.WorkingCollarSelectedCut
import ExtendibilityPaper.Geometry.WorkingCollarDeepCut
import Mathlib.Topology.Order.ProjIcc

/-! Negative selected cuts remove only the shallow collar over moving
boundary labels. Their original-source description is independent of the
bookkeeping completion width. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

def selectedDeepOriginal (u : f.InnerNormalCollar normal R) (K : Set N) (k : ℝ) :
    Set M := (u.chart '' {p | p.1 ∉ K ∧ ImmersedRegion.collarParameter p < k})ᶜ

theorem deepOriginal_subset_selectedDeepOriginal (u : f.InnerNormalCollar normal R)
    (K : Set N) (k : ℝ) : deepOriginal u k ⊆ selectedDeepOriginal u K k := by
  intro x hx ⟨p,hp,he⟩
  exact hx ⟨p,hp.2,he⟩

/-- Only the moving shallow collar is removed, an open original-source set
when the fixed boundary labels are closed. -/
theorem isClosed_selectedDeepOriginal (u : f.InnerNormalCollar normal R)
    (K : Set N) (hK : IsClosed K) (k : ℝ) (hkR : k ≤ R) :
    IsClosed (selectedDeepOriginal u K k) := by
  have hparam : Continuous (fun p : N × EuclideanHalfSpace 1 =>
      ImmersedRegion.collarParameter p) := by
    unfold ImmersedRegion.collarParameter
    fun_prop
  apply IsOpen.isClosed_compl
  apply u.chart.isOpen_image_of_subset_source
  · exact (hK.isOpen_compl.preimage continuous_fst).inter
      (isOpen_lt hparam continuous_const)
  · intro p hp
    rw [u.source_eq]
    exact hp.2.trans_le hkR

theorem isCompact_selectedDeepOriginal [CompactSpace M]
    (u : f.InnerNormalCollar normal R) (K : Set N) (hK : IsClosed K)
    (k : ℝ) (hkR : k ≤ R) : IsCompact (selectedDeepOriginal u K k) :=
  (isClosed_selectedDeepOriginal u K hK k hkR).isCompact

/-- Every actual inward point over a fixed label belongs to the relative
deep region, regardless of its depth compared with the moving cutoff. -/
theorem fixed_chart_mem_selectedDeepOriginal (u : f.InnerNormalCollar normal R)
    (K : Set N) (k : ℝ) (hkR : k ≤ R) (p : N × EuclideanHalfSpace 1)
    (hpK : p.1 ∈ K) (hpR : ImmersedRegion.collarParameter p < R) :
    u.chart p ∈ selectedDeepOriginal u K k := by
  rintro ⟨q,hq,he⟩
  have hqS : q ∈ u.chart.source := by
    rw [u.source_eq]
    exact hq.2.trans_le hkR
  have hpS : p ∈ u.chart.source := by
    rw [u.source_eq]
    exact hpR
  exact hq.1 ((u.chart.injOn hqS hpS he).symm ▸ hpK)

/-- A genuine continuous closed-radius collar over fixed labels stays
inside the protected relative deep region, including its endpoint at `R`.
Only agreement with the actual chart strictly below `R` is needed. -/
theorem closed_fixed_collar_subset_selectedDeepOriginal
    (u : f.InnerNormalCollar normal R) (K : Set N) (hK : IsClosed K)
    (hR : 0 < R) (k : ℝ) (hkR : k ≤ R)
    (c : K × Icc (0 : ℝ) R → M) (hc : Continuous c)
    (hchart : ∀ z, z.2.val < R → c z = u.chart (z.1.val,inwardHalf z.2.val)) :
    range c ⊆ selectedDeepOriginal u K k := by
  rintro _ ⟨⟨n,t⟩,rfl⟩
  let g : ℝ → M := fun s => c (n,projIcc 0 R hR.le s)
  have hg : Continuous g := hc.comp (continuous_const.prodMk continuous_projIcc)
  have hmaps : MapsTo g (Ico 0 R) (selectedDeepOriginal u K k) := by
    intro s hs
    have hs' : s ∈ Icc 0 R := ⟨hs.1,hs.2.le⟩
    change c (n,projIcc 0 R hR.le s) ∈ selectedDeepOriginal u K k
    rw [projIcc_of_mem hR.le hs', hchart _ hs.2]
    apply fixed_chart_mem_selectedDeepOriginal u K k hkR _ n.property
    change max 0 s < R
    simpa only [max_eq_right hs.1] using hs.2
  have ht : t.val ∈ closure (Ico (0 : ℝ) R) := by
    rw [closure_Ico (ne_of_lt hR)]
    exact t.property
  have hh := hmaps.closure_left hg (isClosed_selectedDeepOriginal u K hK k hkR) ht
  simpa only [g,projIcc_val] using hh

/-- The literal fixed band intersects the original source in the actual
closed inward collar over the fixed boundary labels. -/
theorem original_mem_fixedBand_iff (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (ha : 0 ≤ a) (K : Set N) (x : M) :
    original f.boundary a x ∈ fixedBand u a b K ↔
      ∃ p : N × EuclideanHalfSpace 1,
        p.1 ∈ K ∧ ImmersedRegion.collarParameter p ≤ b ∧ u.chart p = x := by
  constructor
  · rintro ⟨q,hq,he⟩
    have hcoord := congrArg (fun z : Completion f.boundary a => z.val.2) he
    change min (-q.2.val) 0 = 0 at hcoord
    have hqnonpos : q.2.val ≤ 0 := by
      have := min_le_left (-q.2.val) 0
      linarith
    refine ⟨(q.1,inwardHalf (-q.2.val)),hq,?_,?_⟩
    · change max 0 (-q.2.val) ≤ b
      rw [max_eq_right (neg_nonneg.mpr hqnonpos)]
      linarith [q.2.property.1]
    · exact congrArg (fun z : Completion f.boundary a => z.val.1) he
  · rintro ⟨p,hK,hb,rfl⟩
    let q : OutwardBand N a b :=
      (p.1,⟨-ImmersedRegion.collarParameter p,by
        constructor
        · linarith
        · exact (neg_nonpos.mpr (ImmersedRegion.collarParameter_nonneg p)).trans ha⟩)
    refine ⟨q,hK,?_⟩
    rw [outwardPlacement, signedChart_of_nonneg u a b _ (by
      change 0 ≤ -(-ImmersedRegion.collarParameter p)
      simpa only [neg_neg] using ImmersedRegion.collarParameter_nonneg p)]
    apply congrArg (original f.boundary a)
    change u.chart (p.1,inwardHalf (-(-p.2.val 0))) = u.chart p
    rw [neg_neg, inwardHalf_of_half]

theorem original_mem_selectedCut_neg_iff (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R)
    (K : Set N) (x : M) :
    original f.boundary a x ∈ selectedCut u a b K (-k) ↔
      x ∈ selectedDeepOriginal u K k := by
  have hbs : 0 ≤ b := hk.le.trans hkb
  constructor
  · rintro (⟨hx,_⟩ | ⟨_,hx⟩)
    · exact deepOriginal_subset_selectedDeepOriginal u K k
        ((original_mem_cutRegion_neg_iff u a b k ha hk hkb hbR x).mp hx)
    · obtain ⟨p,hp,hpb,hpx⟩ := (original_mem_fixedBand_iff u a b ha K x).mp hx
      rintro ⟨q,hq,hqx⟩
      have hpS : p ∈ u.chart.source := by
        rw [u.source_eq]
        exact hpb.trans_lt hbR
      have hqS : q ∈ u.chart.source := by
        rw [u.source_eq]
        exact hq.2.trans_le hkb |>.trans hbR
      have he := u.chart.injOn hpS hqS (hpx.trans hqx.symm)
      exact hq.1 (he ▸ hp)
  · intro hx
    by_cases hd : x ∈ deepOriginal u k
    · have hc := (original_mem_cutRegion_neg_iff u a b k ha hk hkb hbR x).mpr hd
      by_cases hf : original f.boundary a x ∈ fixedBand u a b K
      · exact Or.inr ⟨⟨x,rfl⟩,hf⟩
      · exact Or.inl ⟨hc,hf⟩
    · have he : x ∈ u.chart '' {p | ImmersedRegion.collarParameter p < k} :=
        Classical.not_not.mp hd
      obtain ⟨p,hp,rfl⟩ := he
      have hpK : p.1 ∈ K := by
        by_contra hn
        exact hx ⟨p,⟨hn,hp⟩,rfl⟩
      exact Or.inr ⟨⟨u.chart p,rfl⟩,
        (original_mem_fixedBand_iff u a b ha K _).mpr
          ⟨p,hpK,hp.le.trans hkb,rfl⟩⟩

theorem selectedCut_neg_eq_original_image (u : f.InnerNormalCollar normal R)
    (a b k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R)
    (K : Set N) :
    selectedCut u a b K (-k) = original f.boundary a '' selectedDeepOriginal u K k := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := selectedCut_subset_visibleRegion u a b (hk.le.trans hkb) K
      (neg_nonpos.mpr hk.le) hz
    exact ⟨x,(original_mem_selectedCut_neg_iff u a b k ha hk hkb hbR K x).mp hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (original_mem_selectedCut_neg_iff u a b k ha hk hkb hbR K x).mpr hx

theorem inclusion_image_selectedCut_neg (u : f.InnerNormalCollar normal R)
    {a c : ℝ} (hac : a ≤ c) (b k : ℝ) (ha : 0 ≤ a)
    (hk : 0 < k) (hkb : k ≤ b) (hbR : b < R) (K : Set N) :
    inclusion hac '' selectedCut u a b K (-k) = selectedCut u c b K (-k) := by
  rw [selectedCut_neg_eq_original_image u a b k ha hk hkb hbR K,
    selectedCut_neg_eq_original_image u c b k (ha.trans hac) hk hkb hbR K,
    image_image]
  congr 1

theorem selectedCut_neg_independent_innerWidth (u : f.InnerNormalCollar normal R)
    (a b c k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkb : k ≤ b) (hkc : k ≤ c)
    (hbR : b < R) (hcR : c < R) (K : Set N) :
    selectedCut u a b K (-k) = selectedCut u a c K (-k) := by
  rw [selectedCut_neg_eq_original_image u a b k ha hk hkb hbR K,
    selectedCut_neg_eq_original_image u a c k ha hk hkc hcR K]

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.original_mem_fixedBand_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.isClosed_selectedDeepOriginal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.fixed_chart_mem_selectedDeepOriginal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.closed_fixed_collar_subset_selectedDeepOriginal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_mem_selectedCut_neg_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_neg_eq_original_image,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_image_selectedCut_neg,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_neg_independent_innerWidth] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
