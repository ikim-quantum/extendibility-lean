import ExtendibilityPaper.Geometry.SmoothRegion
import ExtendibilityPaper.Geometry.CollarParameterScaling
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Splicing genuine normal collars on boundary components

Each branch is an actual smooth open partial homeomorphism, with a literal
component and depth source. Physically separated normal rays imply disjoint
source targets, so the branches assemble into one genuine inward collar.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- A genuine partial normal collar on specified boundary components. -/
structure ComponentNormalCollar (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (K : Set N) (R : ℝ) where
  chart : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) M
  source_eq : chart.source = {p | p.1 ∈ K ∧ collarParameter p < R}
  smooth : ContMDiffOn ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ chart chart.source
  smooth_symm : ContMDiffOn (𝓡∂ d) ((𝓡 (d - 1)).prod (𝓡∂ 1)) ∞ chart.symm chart.target
  boundary_eq : ∀ n ∈ K, chart (n,0) = f.boundary.inclusion n
  normal_formula : ∀ p ∈ chart.source,
    f.map (chart p) = f.boundaryMap p.1 - collarParameter p • normal.map p.1

namespace InnerNormalCollar
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Restrict an existing actual chart to the selected open boundary components. -/
def onComponents (u : f.InnerNormalCollar normal R) (K : Set N) (hK : IsOpen K) :
    f.ComponentNormalCollar normal K R where
  chart := u.chart.restrOpen (Prod.fst ⁻¹' K) (hK.preimage continuous_fst)
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source,u.source_eq]
    ext p
    simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage,and_comm]
  smooth := u.smooth.mono inter_subset_left
  smooth_symm := u.smooth_symm.mono inter_subset_left
  boundary_eq n _ := u.boundary_eq n
  normal_formula p hp := u.normal_formula p hp.1

@[simp] theorem onComponents_chart_apply (u : f.InnerNormalCollar normal R)
    (K : Set N) (hK : IsOpen K) (p : N × EuclideanHalfSpace 1) :
    (u.onComponents K hK).chart p = u.chart p := rfl

end InnerNormalCollar

namespace ComponentNormalCollar
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {K : Set N} {R Q : ℝ}

/-- Restrict depth while retaining the same actual branch and inverse. -/
def restrictScale (u : f.ComponentNormalCollar normal K R) (hQR : Q ≤ R) :
    f.ComponentNormalCollar normal K Q where
  chart := u.chart.restrOpen {p | collarParameter p < Q}
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const)
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source,u.source_eq]
    ext p
    change (p.1∈K ∧ collarParameter p<R) ∧ collarParameter p<Q ↔
      p.1∈K ∧ collarParameter p<Q
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hQR⟩,h.2⟩⟩
  smooth := u.smooth.mono inter_subset_left
  smooth_symm := u.smooth_symm.mono inter_subset_left
  boundary_eq n hn := u.boundary_eq n hn
  normal_formula p hp := u.normal_formula p hp.1

/-- Keep the actual chart and its smooth inverse, and verify its physical
formula for another immersion on the same source. -/
def changeImmersion (u : f.ComponentNormalCollar normal K R)
    (g : ImmersedRegion d M N) (ng : g.UnitNormal)
    (hboundary : ∀ n ∈ K, f.boundary.inclusion n = g.boundary.inclusion n)
    (hphysical : ∀ p ∈ u.chart.source,
      g.map (u.chart p) = g.boundaryMap p.1-collarParameter p • ng.map p.1) :
    g.ComponentNormalCollar ng K R where
  chart := u.chart
  source_eq := u.source_eq
  smooth := u.smooth
  smooth_symm := u.smooth_symm
  boundary_eq n hn := (u.boundary_eq n hn).trans (hboundary n hn)
  normal_formula := hphysical

/-- Inverse depth scaling gives a genuinely longer component collar whenever
the transformed physical segments have the corresponding exact formula. -/
def rescale (u : f.ComponentNormalCollar normal K R)
    (g : ImmersedRegion d M N) (ng : g.UnitNormal) (s : ℝ) (hs : 0 < s)
    (hboundary : ∀ n ∈ K, f.boundary.inclusion n = g.boundary.inclusion n)
    (hsegment : ∀ p ∈ u.chart.source,
      g.map (u.chart p) = g.boundaryMap p.1-(s*collarParameter p) • ng.map p.1) :
    g.ComponentNormalCollar ng K (s*R) where
  chart := (collarParameterDilation (d:=d) N s hs).symm.toHomeomorph.transOpenPartialHomeomorph u.chart
  source_eq := by
    change (collarParameterDilation (d:=d) N s hs).symm ⁻¹' u.chart.source = _
    rw [u.source_eq]
    ext p
    change p.1∈K ∧ s⁻¹*collarParameter p<R ↔ p.1∈K ∧ collarParameter p<s*R
    rw [mul_comm s⁻¹,← div_eq_mul_inv,div_lt_iff₀ hs,mul_comm R s]
  smooth := u.smooth.comp
    (collarParameterDilation (d:=d) N s hs).symm.contMDiff.contMDiffOn (fun _ h => h)
  smooth_symm := (collarParameterDilation (d:=d) N s hs).contMDiff.comp_contMDiffOn u.smooth_symm
  boundary_eq n hn := by
    change u.chart ((collarParameterDilation (d:=d) N s hs).symm (n,0)) = _
    have hz : (collarParameterDilation (d:=d) N s hs).symm (n,0) = (n,0) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact smul_zero _
    rw [hz,u.boundary_eq n hn,hboundary n hn]
  normal_formula p hp := by
    change g.map (u.chart ((collarParameterDilation (d:=d) N s hs).symm p)) = _
    have hp' : (collarParameterDilation (d:=d) N s hs).symm p ∈ u.chart.source := hp
    rw [hsegment _ hp']
    change g.boundaryMap p.1-(s*(s⁻¹*collarParameter p)) • ng.map p.1 = _
    rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]

@[simp] theorem rescale_chart_apply (u : f.ComponentNormalCollar normal K R)
    (g : ImmersedRegion d M N) (ng : g.UnitNormal) (s : ℝ) (hs : 0 < s)
    (hboundary : ∀ n ∈ K, f.boundary.inclusion n = g.boundary.inclusion n)
    (hsegment : ∀ p ∈ u.chart.source,
      g.map (u.chart p) = g.boundaryMap p.1-(s*collarParameter p) • ng.map p.1)
    (p : N × EuclideanHalfSpace 1) :
    (u.rescale g ng s hs hboundary hsegment).chart p =
      u.chart ((collarParameterDilation (d:=d) N s hs).symm p) := rfl

/-- Physical separation of the two actual inward ray families, up to the
specified depth. It may be proved by placing them in disjoint ambient sets. -/
def RaysSeparated (f : ImmersedRegion d M N) (normal : f.UnitNormal) (K : Set N) (Q : ℝ) : Prop :=
  ∀ n ∈ K, ∀ m ∉ K, ∀ t : ℝ, 0 ≤ t → t < Q → ∀ v : ℝ, 0 ≤ v → v < Q →
    f.boundaryMap n-t • normal.map n ≠ f.boundaryMap m-v • normal.map m

theorem disjoint_sources (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) : Disjoint u.chart.source v.chart.source := by
  rw [u.source_eq,v.source_eq]
  exact Set.disjoint_left.mpr (fun _ hu hv => hv.1 hu.1)

theorem disjoint_targets (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) (hsep : RaysSeparated f normal K Q) :
    Disjoint u.chart.target v.chart.target := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hu := u.chart.map_target hx
  have hv := v.chart.map_target hy
  have hu' := hu
  have hv' := hv
  rw [u.source_eq] at hu'
  rw [v.source_eq] at hv'
  apply hsep _ hu'.1 _ hv'.1 _ (collarParameter_nonneg _) hu'.2
    _ (collarParameter_nonneg _) hv'.2
  rw [← u.normal_formula _ hu,← v.normal_formula _ hv,u.chart.right_inv hx,v.chart.right_inv hy]

/-- Actual smooth collars on complementary components splice into one full
collar; their inverse charts are spliced on disjoint open targets. -/
def splice (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) (hQ : 0 < Q)
    (hsep : RaysSeparated f normal K Q) : f.InnerNormalCollar normal Q where
  chart := u.chart.disjointUnion v.chart (u.disjoint_sources v) (u.disjoint_targets v hsep)
  source_eq := by
    change u.chart.source ∪ v.chart.source = _
    rw [u.source_eq,v.source_eq]
    ext p
    by_cases hp : p.1∈K <;> simp [hp]
  smooth := by
    change ContMDiffOn _ _ ∞ _ (u.chart.source ∪ v.chart.source)
    apply ContMDiffOn.union_of_isOpen _ _ u.chart.open_source v.chart.open_source
    · apply u.smooth.congr
      intro p hp
      change (if p∈u.chart.source then u.chart p else v.chart p) = u.chart p
      exact ite_eq_left hp
    · apply v.smooth.congr
      intro p hp
      change (if p∈u.chart.source then u.chart p else v.chart p) = v.chart p
      exact ite_eq_right (fun hu => Set.disjoint_left.mp (u.disjoint_sources v) hu hp)
  smooth_symm := by
    change ContMDiffOn _ _ ∞ _ (u.chart.target ∪ v.chart.target)
    apply ContMDiffOn.union_of_isOpen _ _ u.chart.open_target v.chart.open_target
    · apply u.smooth_symm.congr
      intro x hx
      change (if x∈u.chart.target then u.chart.symm x else v.chart.symm x) = u.chart.symm x
      exact ite_eq_left hx
    · apply v.smooth_symm.congr
      intro x hx
      change (if x∈u.chart.target then u.chart.symm x else v.chart.symm x) = v.chart.symm x
      exact ite_eq_right (fun hu => Set.disjoint_left.mp (u.disjoint_targets v hsep) hu hx)
  boundary_eq n := by
    change (if (n,0)∈u.chart.source then u.chart (n,0) else v.chart (n,0)) = _
    by_cases hn : n∈K
    · rw [ite_eq_left (by rw [u.source_eq]; exact ⟨hn,hQ⟩),u.boundary_eq n hn]
    · rw [ite_eq_right (by rw [u.source_eq]; exact fun h => hn h.1),v.boundary_eq n hn]
  normal_formula p hp := by
    change p∈u.chart.source ∪ v.chart.source at hp
    change f.map (if p∈u.chart.source then u.chart p else v.chart p) = _
    by_cases hu : p∈u.chart.source
    · rw [ite_eq_left hu,u.normal_formula p hu]
    · rw [ite_eq_right hu,v.normal_formula p (hp.resolve_left hu)]

/-- The actual spliced chart uses precisely the selected component chart. -/
theorem splice_chart_of_mem (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) (hQ : 0 < Q)
    (hsep : RaysSeparated f normal K Q) (p : N × EuclideanHalfSpace 1)
    (hp : p.1 ∈ K) (ht : collarParameter p < Q) :
    (u.splice v hQ hsep).chart p = u.chart p := by
  change (if p∈u.chart.source then u.chart p else v.chart p) = _
  exact ite_eq_left (by rw [u.source_eq]; exact ⟨hp,ht⟩)

/-- Complementary component labels retain the second chart exactly. -/
theorem splice_chart_of_not_mem (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) (hQ : 0 < Q)
    (hsep : RaysSeparated f normal K Q) (p : N × EuclideanHalfSpace 1)
    (hp : p.1 ∉ K) : (u.splice v hQ hsep).chart p = v.chart p := by
  change (if p∈u.chart.source then u.chart p else v.chart p) = _
  exact ite_eq_right (by rw [u.source_eq]; exact fun h => hp h.1)

theorem splice_symm_of_mem_left (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) (hQ : 0 < Q)
    (hsep : RaysSeparated f normal K Q) (x : M) (hx : x ∈ u.chart.target) :
    (u.splice v hQ hsep).chart.symm x = u.chart.symm x := by
  change (if x∈u.chart.target then u.chart.symm x else v.chart.symm x) = _
  exact ite_eq_left hx

theorem splice_symm_of_mem_right (u : f.ComponentNormalCollar normal K Q)
    (v : f.ComponentNormalCollar normal Kᶜ Q) (hQ : 0 < Q)
    (hsep : RaysSeparated f normal K Q) (x : M) (hx : x ∈ v.chart.target) :
    (u.splice v hQ hsep).chart.symm x = v.chart.symm x := by
  change (if x∈u.chart.target then u.chart.symm x else v.chart.symm x) = _
  exact ite_eq_right (fun hu => Set.disjoint_left.mp (u.disjoint_targets v hsep) hu hx)

/-- Different available depths coexist at any common positive requested depth.
In particular the first depth may be a scaled small radius and the second
may be the original unchanged fixed-component radius. -/
def spliceAtScale {S : ℝ} (u : f.ComponentNormalCollar normal K R)
    (v : f.ComponentNormalCollar normal Kᶜ S) (hQ : 0 < Q) (hQR : Q ≤ R) (hQS : Q ≤ S)
    (hsep : RaysSeparated f normal K Q) : f.InnerNormalCollar normal Q :=
  (u.restrictScale hQR).splice (v.restrictScale hQS) hQ hsep

/-- Disjoint ambient placement proves the exact separation needed for splicing. -/
theorem raysSeparated_of_disjoint {A B : Set (Ambient d)} (hAB : Disjoint A B)
    (hA : ∀ n ∈ K, ∀ t : ℝ, 0 ≤ t → t < Q → f.boundaryMap n-t • normal.map n ∈ A)
    (hB : ∀ n ∉ K, ∀ t : ℝ, 0 ≤ t → t < Q → f.boundaryMap n-t • normal.map n ∈ B) :
    RaysSeparated f normal K Q := by
  intro n hn m hm t ht htQ v hv hvQ heq
  exact Set.disjoint_left.mp hAB (hA n hn t ht htQ) (heq ▸ hB m hm v hv hvQ)

end ComponentNormalCollar
end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.onComponents,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.restrictScale,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.changeImmersion,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.rescale,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.rescale_chart_apply,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.disjoint_targets,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_chart_of_mem,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_chart_of_not_mem,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_symm_of_mem_left,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_symm_of_mem_right,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.spliceAtScale,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.raysSeparated_of_disjoint] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
