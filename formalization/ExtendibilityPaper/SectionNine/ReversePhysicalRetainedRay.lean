import ExtendibilityPaper.SectionNine.ReversePhysicalSignedCut
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference
import ExtendibilityPaper.Quantum.TameCoreReadout

/-! Signed attachment coordinates and the full right-parent witness in the
actual quotient gluing. They are independent of the material parent used
on the left of the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.SectionEight Set Metric Topology ExtendibilityPaper.Geometry
open ImmersedRegion WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
/-- A continuous lift beginning on a compact embedded sheet remains on
that sheet as long as its physical trajectory stays in its image. -/
theorem lift_stays_on_retained {S X E : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace E] [T2Space E] [TopologicalSpace X] [PreconnectedSpace X]
    (p : C(S,E)) (hl : IsLocallyInjective p) (K : Set S) (hK : IsCompact K)
    (hi : InjOn p K) (f : C(X,S)) (x₀ : X) (h₀ : f x₀∈K)
    (hf : ∀ x, p (f x)∈p '' K) : ∀ x, f x∈K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hE : IsEmbedding (fun z : K => p z.val) :=
    ((p.continuous.comp continuous_subtype_val).isClosedEmbedding fun x y h =>
      Subtype.ext (hi x.property y.property h)).isEmbedding
  have hit (x : X) : ∃ z : K, p z.val=p (f x) := by
    obtain ⟨z,hz,he⟩ := hf x
    exact ⟨⟨z,hz⟩,he⟩
  choose q hq using hit
  have hq' : Continuous q := hE.continuous_iff.mpr
    ((p.continuous.comp f.continuous).congr fun x => (hq x).symm)
  have he : (fun x => (q x).val) = f :=
    (T2Space.isSeparatedMap p).eq_of_comp_eq hl (continuous_subtype_val.comp hq') f.continuous
      (funext hq) x₀ (hi (q x₀).property h₀ (hq x₀))
  exact fun x => (congrFun he x) ▸ (q x).property

variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

/-- Physical coverage and the marked edge force every incoming ray
to lie on the retained original bridge sheet. -/
theorem inward_cut_ray_retained {ret : Set M'} (hret : IsCompact ret) (hi : InjOn g.map ret)
    (hk : range (k)⊆ret) (w : ℝ) (hw : w<R)
    (hphys : ∀z : N, ∀t∈Icc (0:ℝ) w, g.map (v.chart (j' z,inwardHalf t))∈g.map '' ret)
    (z : N) (t : ℝ) (ht : t∈Icc (0:ℝ) w) : v.chart (j' z,inwardHalf t)∈ret := by
  let I := Icc (0:ℝ) w
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let F : C(I,M') := ⟨fun q => v.chart (j' z,inwardHalf q.val),
    v.chart.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_inwardHalf.comp continuous_subtype_val)) fun q => by
        rw [v.source_eq]; exact (max_eq_right q.property.1).trans_lt (q.property.2.trans_lt hw)⟩
  let p : C(M',Ambient d) := ⟨g.map,g.map.contMDiff.continuous⟩
  let zero : I := ⟨0,le_rfl,ht.1.trans ht.2⟩
  have hz : F zero∈ret := by
    change v.chart (j' z,inwardHalf 0)∈ret
    rw [inwardHalf_eq_zero le_rfl,v.boundary_eq]
    exact hk (mem_range_self z)
  exact lift_stays_on_retained p g.isLocallyInjective ret hret hi F zero hz
    (fun q => hphys z q.val q.property) ⟨t,ht⟩

theorem positive_half_in_retained {ret : Set M'} (hret : IsCompact ret) (hi : InjOn g.map ret)
    (hk : range (k)⊆ret) (hrR : r<R)
    (hphys : ∀z : N, ∀t∈Icc (0:ℝ) r, g.map (v.chart (j' z,inwardHalf t))∈g.map '' ret) :
    letI := (A).chartedSpace
    signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite 0 r ⊆
      (ιR) '' (original g.boundary a '' ret) := by
  let := (A).chartedSpace
  rintro _ ⟨p,⟨h₀,ht⟩,rfl⟩
  have hret' := inward_cut_ray_retained v j' hret hi hk r hrR hphys p.1 p.2.val ⟨h₀,ht.le⟩
  refine ⟨_,⟨(c).high ⟨p,h₀⟩,hret',rfl⟩,?_⟩
  exact (embedding_parentPoint (B:=B₀) g.boundary T (.inl ((c).high ⟨p,h₀⟩))).trans
    (congrArg (original B₀ a) ((c).chart_upper ⟨p,h₀⟩).symm)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.positive_half_in_retained do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
