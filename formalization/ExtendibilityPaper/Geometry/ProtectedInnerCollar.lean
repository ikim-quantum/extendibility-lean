import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward
import ExtendibilityPaper.Geometry.OutwardNormalFamilyCollar

/-!
# Closed inward collars over arbitrary boundary subsets

The depth interval is closed; the boundary subset need not be closed or
clopen. Its points parameterize distinct source occurrences even if their
physical images overlap. Stationarity near the boundary fixes the outward
normal and therefore every physical normal ray. The corresponding original
source points are related by the actual collar coordinates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ProtectedInnerCollar

open TameParameterSpace WorkingCollar ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Boundary source point and actual closed inward depth. -/
abbrev Parameter (K : Set N) (w : ℝ) := K × Icc (0 : ℝ) w

def collarMap (p : Point b R) (K : Set N) (w : ℝ) (z : Parameter K w) : M :=
  p.inwardStrip w (z.1.val, z.2)

/-- The entire original-source collar, retaining both depth endpoints. -/
def region (p : Point b R) (K : Set N) (w : ℝ) : Set M :=
  range (collarMap p K w)

theorem mem_region_iff (p : Point b R) (K : Set N) (w : ℝ) (x : M) :
    x ∈ region p K w ↔ ∃ y ∈ K, ∃ t : Icc (0 : ℝ) w,
      p.inwardStrip w (y,t) = x := by
  constructor
  · rintro ⟨⟨y,t⟩,hx⟩
    exact ⟨y.val,y.property,t,hx⟩
  · rintro ⟨y,hy,t,hx⟩
    exact ⟨(⟨y,hy⟩,t),hx⟩

theorem region_eq_chart_image (p : Point b R) (K : Set N) (w : ℝ) :
    region p K w = p.collar.chart ''
      {z : N × EuclideanHalfSpace 1 | z.1 ∈ K ∧ collarParameter z ≤ w} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨y,t⟩,rfl⟩
    refine ⟨(y.val,inwardHalf t.val),⟨y.property,?_⟩,rfl⟩
    change max 0 t.val ≤ w
    simpa only [max_eq_right t.property.1] using t.property.2
  · rintro _ ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    refine ⟨(⟨y,hy⟩,⟨t.val 0,t.property,ht⟩),?_⟩
    change p.collar.chart (y,inwardHalf (t.val 0)) = p.collar.chart (y,t)
    rw [inwardHalf_of_half]

theorem collarMap_mem_source (p : Point b R) (K : Set N) {w : ℝ} (hwR : w < R)
    (z : Parameter K w) : (z.1.val,inwardHalf z.2.val) ∈ p.collar.chart.source := by
  rw [p.collar.source_eq]
  change max 0 z.2.val < R
  rw [max_eq_right z.2.property.1]
  exact z.2.property.2.trans_lt hwR

theorem collarMap_injective (p : Point b R) (K : Set N) {w : ℝ} (hwR : w < R) :
    Function.Injective (collarMap p K w) := by
  intro z z' he
  have h := p.collar.chart.injOn (collarMap_mem_source p K hwR z)
    (collarMap_mem_source p K hwR z') he
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h)
  · apply Subtype.ext
    have ht := congrArg (fun v : N × EuclideanHalfSpace 1 => v.2.val 0) h
    simpa only [inwardHalf_coord,max_eq_right z.2.property.1,
      max_eq_right z'.2.property.1] using ht

theorem continuous_collarMap (p : Point b R) (K : Set N) {w : ℝ} (hwR : w < R) :
    Continuous (collarMap p K w) :=
  (p.continuous_inwardStrip hwR).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem boundary_subset_region (p : Point b R) (K : Set N) {w : ℝ} (hw : 0 ≤ w) :
    b.inclusion '' K ⊆ region p K w := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨(⟨y,hy⟩,⟨0,le_rfl,hw⟩),p.inwardStrip_zero hw y⟩

theorem region_mono (p : Point b R) {K L : Set N} (hKL : K ⊆ L) (w : ℝ) :
    region p K w ⊆ region p L w := by
  rintro _ ⟨⟨y,t⟩,rfl⟩
  exact ⟨(⟨y.val,hKL y.property⟩,t),rfl⟩

/-- Exact original-source coordinates for the whole protected collar. -/
def parameterEquiv (p : Point b R) (K : Set N) {w : ℝ} (hwR : w < R) :
    Parameter K w ≃ region p K w :=
  Equiv.ofInjective (collarMap p K w) (collarMap_injective p K hwR)

@[simp] theorem parameterEquiv_apply (p : Point b R) (K : Set N) {w : ℝ}
    (hwR : w < R) (z : Parameter K w) :
    (parameterEquiv p K hwR z).val = collarMap p K w z := rfl

/-- Corresponding source points use the same boundary point and depth. -/
def regionEquiv (p q : Point b R) (K : Set N) {w : ℝ} (hwR : w < R) :
    region p K w ≃ region q K w :=
  (parameterEquiv p K hwR).symm.trans (parameterEquiv q K hwR)

@[simp] theorem regionEquiv_parameter (p q : Point b R) (K : Set N) {w : ℝ}
    (hwR : w < R) (z : Parameter K w) :
    regionEquiv p q K hwR (parameterEquiv p K hwR z) = parameterEquiv q K hwR z := by
  simp only [regionEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]

@[simp] theorem regionEquiv_refl (p : Point b R) (K : Set N) {w : ℝ} (hwR : w < R) :
    regionEquiv p p K hwR = Equiv.refl (region p K w) := by
  apply Equiv.ext
  intro x
  exact (parameterEquiv p K hwR).apply_symm_apply x

@[simp] theorem regionEquiv_trans (p q s : Point b R) (K : Set N) {w : ℝ}
    (hwR : w < R) :
    (regionEquiv p q K hwR).trans (regionEquiv q s K hwR) = regionEquiv p s K hwR := by
  ext x
  simp only [regionEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]

/-- A nearby source map respecting the actual collar parameters carries
the complete protected source region to the exact reference region. -/
theorem image_original_region_eq (p q : Point b R) (K : Set N) (w a c : ℝ)
    (E : Completion b c → Completion b a)
    (hE : ∀ z : Parameter K w,
      E (original b c (collarMap q K w z)) = original b a (collarMap p K w z)) :
    E '' (original b c '' region q K w) = original b a '' region p K w := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩
    exact ⟨collarMap p K w z,⟨z,rfl⟩,(hE z).symm⟩
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨original b c (collarMap q K w z),⟨_,⟨z,rfl⟩,rfl⟩,hE z⟩

theorem map_collarMap (p : Point b R) (K : Set N) {w : ℝ} (hwR : w < R)
    (z : Parameter K w) :
    p.f.map (collarMap p K w z) =
      p.f.map (b.inclusion z.1.val) - z.2.val • p.normal.map z.1.val :=
  p.map_inwardStrip hwR (z.1.val,z.2)

/-- Agreement on a genuine source neighborhood of a boundary point fixes
the outward normal there, including its sign. -/
theorem normal_eq_of_eqOn_open (p q : Point b R) {U : Set M} (hU : IsOpen U)
    (heq : EqOn p.f.map q.f.map U) {y : N} (hy : b.inclusion y ∈ U) :
    p.normal.map y = q.normal.map y := by
  have hboundary : p.f.boundary = q.f.boundary := p.boundary_eq.trans q.boundary_eq.symm
  have hpoint : p.collar.chart (y,0) = b.inclusion y :=
    (p.collar.boundary_eq y).trans (congrArg (fun z => z.inclusion y) p.boundary_eq)
  have hevent : (fun z => p.f.map (p.collar.chart z)) =ᶠ[𝓝 (y,0)]
      (fun z => q.f.map (p.collar.chart z)) := by
    have hpre := (p.collar.mdifferentiableAt_boundary p.positive y).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hpoint.symm ▸ hy))
    filter_upwards [hpre] with z hz
    exact heq hz
  have hD : p.collar.referenceDifferentialEquiv p.positive p.f y =
      p.collar.referenceDifferentialEquiv p.positive q.f y := by
    apply ContinuousLinearEquiv.ext
    funext v
    rw [p.collar.referenceDifferentialEquiv_apply,p.collar.referenceDifferentialEquiv_apply]
    exact congrArg (fun D : (Ambient (d-1) × Ambient 1) →L[ℝ] Ambient d => D v)
      (hevent.mfderiv_eq (I := (𝓡 (d-1)).prod (𝓡∂ 1)) (I' := 𝓡 d))
  rw [p.collar.normal_eq_referenceFormula p.positive rfl p.collar p.positive y,
    p.collar.normal_eq_referenceFormula p.positive hboundary q.collar q.positive y,hD]

theorem normal_eqOn_of_eqOn_open (p q : Point b R) (K : Set N) {U : Set M}
    (hU : IsOpen U) (hKU : b.inclusion '' K ⊆ U) (heq : EqOn p.f.map q.f.map U) :
    EqOn p.normal.map q.normal.map K := by
  intro y hy
  exact normal_eq_of_eqOn_open p q hU heq (hKU ⟨y,hy,rfl⟩)

/-- Stationarity near the boundary identifies every physical normal ray
through its full closed depth interval, without global injectivity. -/
theorem collarMap_physical_eq (p q : Point b R) (K : Set N) {w : ℝ}
    (hwR : w < R) {U : Set M} (hU : IsOpen U) (hKU : b.inclusion '' K ⊆ U)
    (heq : EqOn p.f.map q.f.map U) (z : Parameter K w) :
    p.f.map (collarMap p K w z) = q.f.map (collarMap q K w z) := by
  rw [map_collarMap p K hwR,map_collarMap q K hwR,
    heq (hKU ⟨z.1.val,z.1.property,rfl⟩),
    normal_eqOn_of_eqOn_open p q K hU hKU heq z.1.property]

/-- The canonical bijection of original collar source points preserves
physical positions, so it preserves each spin label and every occurrence. -/
theorem regionEquiv_physical (p q : Point b R) (K : Set N) {w : ℝ}
    (hwR : w < R) {U : Set M} (hU : IsOpen U) (hKU : b.inclusion '' K ⊆ U)
    (heq : EqOn p.f.map q.f.map U) (x : region p K w) :
    q.f.map (regionEquiv p q K hwR x).val = p.f.map x.val := by
  obtain ⟨z,rfl⟩ := (parameterEquiv p K hwR).surjective x
  rw [regionEquiv_parameter,parameterEquiv_apply,parameterEquiv_apply]
  exact (collarMap_physical_eq p q K hwR hU hKU heq z).symm

theorem physical_image_eq (p q : Point b R) (K : Set N) {w : ℝ}
    (hwR : w < R) {U : Set M} (hU : IsOpen U) (hKU : b.inclusion '' K ⊆ U)
    (heq : EqOn p.f.map q.f.map U) :
    p.f.map '' region p K w = q.f.map '' region q K w := by
  change p.f.map '' range (collarMap p K w) = q.f.map '' range (collarMap q K w)
  rw [← range_comp,← range_comp]
  congr 1
  funext z
  exact collarMap_physical_eq p q K hwR hU hKU heq z

end ExtendibilityPaper.Geometry.ProtectedInnerCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.region_eq_chart_image,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.collarMap_injective,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.parameterEquiv,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.regionEquiv_trans,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.image_original_region_eq,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.normal_eq_of_eqOn_open,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.regionEquiv_physical,
      ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.physical_image_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
