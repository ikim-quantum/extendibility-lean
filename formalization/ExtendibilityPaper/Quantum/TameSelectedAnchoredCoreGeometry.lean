import ExtendibilityPaper.Quantum.TameAnchoredProtectedGeometry
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredCore

/-!
# A common selected core for the unchanged anchor

The selected deep region is the ordinary deep region together with the
closed inward collar over fixed boundary labels. Boundary position and
normal stationarity identify that collar along the actual anchor lift.
Consequently one restriction of the original anchor has a common selected
core between depths five and three, without identifying physical sheets.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper
open Geometry Geometry.TameParameterSpace WorkingCollar

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}

namespace TameSelectedAnchoredCoreGeometry

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- A fixed inward collar belongs to every selected deep region, even when
its depth is shallower than the moving cutoff. -/
theorem fixedCollar_subset_selectedDeep (p : Point b R) (K : Set N)
    {k T : ℝ} (hkR : k ≤ R) (hTR : T < R) :
    ProtectedInnerCollar.region p K T ⊆ selectedDeepOriginal p.collar K k := by
  rw [ProtectedInnerCollar.region_eq_chart_image]
  rintro _ ⟨z,⟨hzK,hzT⟩,rfl⟩
  exact fixed_chart_mem_selectedDeepOriginal p.collar K k hkR z hzK (hzT.trans_lt hTR)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- Exact source decomposition; the shallow removed collar is restricted
to the moving boundary labels. Neither closedness nor clopenness is needed. -/
theorem selectedDeep_eq_deep_union_fixedCollar (p : Point b R) (K : Set N)
    {k : ℝ} (hkR : k < R) :
    selectedDeepOriginal p.collar K k =
      deepOriginal p.collar k ∪ ProtectedInnerCollar.region p K k := by
  apply Subset.antisymm
  · intro x hx
    by_cases hd : x ∈ deepOriginal p.collar k
    · exact Or.inl hd
    · obtain ⟨z,hz,rfl⟩ := Classical.not_not.mp hd
      have hzK : z.1 ∈ K := by
        by_contra hn
        exact hx ⟨z,⟨hn,hz⟩,rfl⟩
      right
      rw [ProtectedInnerCollar.region_eq_chart_image]
      exact ⟨z,⟨hzK,hz.le⟩,rfl⟩
  · exact union_subset (deepOriginal_subset_selectedDeepOriginal p.collar K k)
      (fixedCollar_subset_selectedDeep p K hkR.le hkR)

end TameSelectedAnchoredCoreGeometry

namespace TameAnchoredChannel.Anchor
open TameStateFamily TameSelectedAnchoredCoreGeometry
variable {p : Point b R} {hr : 0<r} {hw : 8*r<R}
variable (a : TameAnchoredChannel.Anchor p hr hw)

/-- One actual subset of the reference source, retaining its fixed collar. -/
def selectedFixedCore (_a : TameAnchoredChannel.Anchor p hr hw) (K : Set N) :
    Set (Completion b (8*r)) :=
  original b (8*r) '' selectedDeepOriginal p.collar K (4*r)

/-- Pull back the common selected core by the actual original-source lift. -/
def selectedSourceCore (K : Set N) (q : a.domain) : Set M :=
  anchorOriginalCore a.map (a.selectedFixedCore K) q

omit [CompactSpace M] [T2Space M] in
/-- The ordinary depth estimates and exact fixed normal-ray lifts give the
selected estimates for the very same anchor map. -/
theorem selectedCore_bounds_of_stationary (q : a.domain) (K : Set N)
    (hfixed : ∀ T : ℝ, 0 ≤ T → T < R → ∀ z : ProtectedInnerCollar.Parameter K T,
      a.map q (original b (4*r) (ProtectedInnerCollar.collarMap q.val K T z)) =
        original b (8*r) (ProtectedInnerCollar.collarMap p K T z)) :
    a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (5*r)) ⊆
        a.selectedFixedCore K ∧
      a.selectedFixedCore K ⊆
        a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (3*r)) := by
  constructor
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [selectedDeep_eq_deep_union_fixedCollar q.val K (by linarith : 5*r<R)] at hx
    rcases hx with hx | ⟨z,rfl⟩
    · obtain ⟨y,hy,he⟩ := a.deep_inside q ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨y,deepOriginal_subset_selectedDeepOriginal p.collar K (4*r) hy,he⟩
    · rw [hfixed (5*r) (by linarith) (by linarith) z]
      exact ⟨_,fixedCollar_subset_selectedDeep p K (by linarith : 4*r≤R)
        (by linarith : 5*r<R) ⟨z,rfl⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [selectedDeep_eq_deep_union_fixedCollar p K (by linarith : 4*r<R)] at hx
    rcases hx with hx | ⟨z,rfl⟩
    · obtain ⟨y,⟨m,hm,rfl⟩,he⟩ := a.deep_cover q ⟨x,hx,rfl⟩
      exact ⟨_,⟨m,deepOriginal_subset_selectedDeepOriginal q.val.collar K (3*r) hm,rfl⟩,he⟩
    · exact ⟨_,⟨_,fixedCollar_subset_selectedDeep q.val K (by linarith : 3*r≤R)
        (by linarith : 4*r<R) ⟨z,rfl⟩,rfl⟩,
        hfixed (4*r) (by linarith) (by linarith) z⟩

/-- One open neighborhood works for every fixed boundary set. Only the
literal boundary map and normal are required to agree there. -/
theorem exists_open_selectedCore :
    ∃ V : Set (Point b R), IsOpen V ∧ p∈V ∧ V⊆a.domain ∧
      ∀ q : a.domain, q.val∈V → ∀ K : Set N,
        (∀ n∈K, q.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          q.val.normal.map n=p.normal.map n) →
        a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (5*r)) ⊆
            a.selectedFixedCore K ∧
          a.selectedFixedCore K ⊆
            a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (3*r)) := by
  obtain ⟨V,hV,hp,hVa,hfixed⟩ := p.exists_open_stationary_inward
    (8*r) (4*r) (by linarith) (by linarith) hw a.domain a.isOpen_domain a.mem_domain
    (fun qx => a.map qx.1 qx.2) a.continuous_map a.physical a.base
  refine ⟨V,hV,hp,hVa,?_⟩
  intro q hq K hfix
  apply a.selectedCore_bounds_of_stationary q K
  intro T hT hTR z
  exact hfixed ⟨q.val,hq⟩ z.1.val (hfix z.1.val z.1.property).1
    (hfix z.1.val z.1.property).2 T hT hTR z.2

omit [CompactSpace M] [T2Space M] in
/-- Pulling back the common selected core preserves both genuine depth bounds. -/
theorem selectedSourceCore_sandwich (q : a.domain) (K : Set N)
    (hinside : a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (5*r)) ⊆
      a.selectedFixedCore K)
    (hcover : a.selectedFixedCore K ⊆
      a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (3*r))) :
    selectedDeepOriginal q.val.collar K (5*r) ⊆ a.selectedSourceCore K q ∧
      a.selectedSourceCore K q ⊆ selectedDeepOriginal q.val.collar K (3*r) := by
  constructor
  · intro x hx
    exact hinside ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hcover hx
    exact original_injective b (4*r) ((a.closed_map q).injective he) ▸ hy

/-- The same anchored comparison takes the selected depth-five region into
the selected protected depth-three region, including the whole fixed collar. -/
theorem embedding_selectedDeep_of_bounds (q s : a.domain) (K : Set N)
    (hs : a.map s '' (original b (4*r) '' selectedDeepOriginal s.val.collar K (5*r)) ⊆
      a.selectedFixedCore K)
    (hq : a.selectedFixedCore K ⊆
      a.map q '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (3*r))) :
    (a.embedding (H:=H) q s).map ''
        (original b (3*r) '' selectedDeepOriginal s.val.collar K (5*r)) ⊆
      original b (8*r) '' selectedDeepOriginal q.val.collar K (3*r) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hq (hs ⟨_,⟨x,hx,rfl⟩,rfl⟩)
  exact ⟨y,hy,(a.embedding_original_eq q s x y he.symm).symm⟩

/-- Actual selected deep containment on a neighborhood of the existing
anchor, with no separate chosen comparison or assumed core geometry. -/
theorem exists_open_embedding_selectedDeep :
    ∃ V : Set (Point b R), IsOpen V ∧ p∈V ∧ V⊆a.domain ∧
      ∀ q s : a.domain, q.val∈V → s.val∈V → ∀ K : Set N,
        (∀ n∈K, q.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          q.val.normal.map n=p.normal.map n) →
        (∀ n∈K, s.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          s.val.normal.map n=p.normal.map n) →
        (a.embedding (H:=H) q s).map ''
            (original b (3*r) '' selectedDeepOriginal s.val.collar K (5*r)) ⊆
          original b (8*r) '' selectedDeepOriginal q.val.collar K (3*r) := by
  obtain ⟨V,hV,hp,hVa,hcore⟩ := a.exists_open_selectedCore
  refine ⟨V,hV,hp,hVa,?_⟩
  intro q s hq hs K hqfix hsfix
  exact a.embedding_selectedDeep_of_bounds q s K
    (hcore s hs K hsfix).1 (hcore q hq K hqfix).2

end TameAnchoredChannel.Anchor
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedAnchoredCoreGeometry.fixedCollar_subset_selectedDeep,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreGeometry.selectedDeep_eq_deep_union_fixedCollar,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedCore_bounds_of_stationary,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_selectedCore,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedSourceCore_sandwich,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_selectedDeep_of_bounds,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_embedding_selectedDeep] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
