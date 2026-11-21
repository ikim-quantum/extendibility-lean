import ExtendibilityPaper.Quantum.TameSelectedAnchoredChannel
import ExtendibilityPaper.Quantum.TameSelectedAnchoredCoreGeometry

/-!
# Actual selected anchors on the stationary parameter class

Intersect the two proved open neighborhoods for selected witness containment
and selected core control, then restrict the original anchor to stationary
parameters. Every map is the original source lift; all fields follow from
its established geometry. No clopenness of the fixed boundary set is needed
for this construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedAnchoredChannel
open Geometry Geometry.TameParameterSpace WorkingCollar

universe v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- Replacing the reference by a member of its stationary class leaves that
whole class unchanged, including both boundary position and normal. -/
theorem stationaryRegion_rebase {p f : Point b R} {K : Set N}
    (hp : p ∈ stationaryRegion f K) : stationaryRegion p K = stationaryRegion f K := by
  ext q
  constructor
  · intro hq n hn
    exact ⟨(hq n hn).1.trans (hp n hn).1,(hq n hn).2.trans (hp n hn).2⟩
  · intro hq n hn
    exact ⟨(hq n hn).1.trans (hp n hn).1.symm,(hq n hn).2.trans (hp n hn).2.symm⟩

omit [CompactSpace M] [T2Space M] in
/-- A selected anchor is open in any equivalent stationary reference class. -/
theorem Anchor.isOpen_preimage_stationaryRegion {p : Point b R} {K : Set N}
    {hr : 0<r} {hw : 8*r<R} (a : Anchor p K hr hw) (f : Point b R)
    (hp : p ∈ stationaryRegion f K) :
    IsOpen {q : stationaryRegion f K | q.val ∈ a.domain} := by
  obtain ⟨O,hO,hdom⟩ := a.relative_open
  have he : {q : stationaryRegion f K | q.val ∈ a.domain} = Subtype.val ⁻¹' O := by
    ext q
    rw [hdom,stationaryRegion_rebase hp]
    exact and_iff_left q.property
  rw [he]
  exact hO.preimage continuous_subtype_val

/-- Restrict an existing genuine anchor. The returned selected anchor uses
exactly its old maps on a smaller domain. -/
theorem exists_anchor_from {p : Point b R} {hr : 0<r} {hw : 8*r<R}
    (a : TameAnchoredChannel.Anchor p hr hw) (K : Set N) :
    ∃ s : Anchor p K hr hw, ∃ hsub : s.domain ⊆ a.domain,
      ∀ (q : s.domain) (x : Completion b (4*r)),
        s.map q x = a.map ⟨q.val,hsub q.property⟩ x := by
  obtain ⟨Vc,hVc,hpc,hca,hcore⟩ := a.exists_open_selectedCore
  obtain ⟨Vw,hVw,hpw,hwa,hwitness⟩ := p.exists_open_anchored_selectedWitness hr hw
    a.domain a.isOpen_domain a.mem_domain a.map a.continuous_map
    (fun q => (a.closed_map q).injective) a.physical a.base a.cover a.height
  let D := (Vc ∩ Vw) ∩ stationaryRegion p K
  have hDa : D ⊆ a.domain := fun _ hq => hca hq.1.1
  have hpD : p ∈ D := ⟨⟨hpc,hpw⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  let j : D → a.domain := fun q => ⟨q.val,hDa q.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let E : D → Completion b (4*r) → Completion b (8*r) := fun q => a.map (j q)
  have hcover : ∀ q, range (WorkingCollar.inclusion (b:=b) (show 7*r/2≤8*r by linarith)) ⊆ range (E q) :=
    fun q => a.cover (j q)
  have hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4 := fun q => a.height (j q)
  let s : Anchor p K hr hw := {
    domain := D
    relative_open := ⟨Vc ∩ Vw,hVc.inter hVw,rfl⟩
    mem_domain := hpD
    map := E
    continuous_map := a.continuous_map.comp ((hj.comp continuous_fst).prodMk continuous_snd)
    closed_map := fun q => a.closed_map (j q)
    physical := fun q => a.physical (j q)
    base := a.base
    cover := hcover
    height := hheight
    deep_inside := fun q => (hcore (j q) q.property.1.1 K q.property.2).1
    deep_cover := fun q => (hcore (j q) q.property.1.1 K q.property.2).2
    selected_witness := by
      intro q t
      have hh := hwitness ⟨q.val,q.property.1.2⟩ ⟨t.val,t.property.1.2⟩ K
        q.property.2 t.property.2
      have he (x : Completion b (3*r)) :
          anchoredTransition E hr hcover hheight q t x =
            anchoredTransition a.map hr a.cover a.height (j q) (j t) x := by
        apply (a.closed_map (j q)).injective
        exact (anchoredTransition_right E hr hcover hheight q t x).trans
          (anchoredTransition_right a.map hr a.cover a.height (j q) (j t) x).symm
      have hmap : (WorkingCollar.inclusion (by linarith : 4*r≤8*r) ∘
          anchoredTransition E hr hcover hheight q t) =
          (WorkingCollar.inclusion (by linarith : 4*r≤8*r) ∘
            anchoredTransition a.map hr a.cover a.height (j q) (j t)) := by
        funext x
        exact congrArg (WorkingCollar.inclusion (by linarith : 4*r≤8*r)) (he x)
      rw [hmap]
      exact hh.trans (TameSelectedMacroRecovery.selectedWitness_subset_cut q.val
        (by linarith) hw K (by linarith : 0≤3*r) le_rfl) }
  exact ⟨s,hDa,fun _ _ => rfl⟩

/-- Every genuine tame parameter admits a selected anchor. No quantum
certificate or positive state is assumed in constructing this geometry. -/
theorem exists_anchor (p : Point b R) (K : Set N) (hr : 0<r) (hw : 8*r<R) :
    Nonempty (Anchor p K hr hw) := by
  obtain ⟨a⟩ := TameAnchoredChannel.exists_anchor p hr hw
  obtain ⟨s,_,_⟩ := exists_anchor_from a K
  exact ⟨s⟩

/-- Anchor existence in any fixed stationary reference class, with its
actual domain open in that same class. -/
theorem exists_anchor_at_relative (f p : Point b R) (K : Set N)
    (hp : p ∈ stationaryRegion f K) (hr : 0<r) (hw : 8*r<R) :
    ∃ a : Anchor p K hr hw,
      IsOpen {q : stationaryRegion f K | q.val ∈ a.domain} := by
  obtain ⟨a⟩ := exists_anchor p K hr hw
  exact ⟨a,a.isOpen_preimage_stationaryRegion f hp⟩

end ExtendibilityPaper.TameSelectedAnchoredChannel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.stationaryRegion_rebase,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.isOpen_preimage_stationaryRegion,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_anchor_from,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_anchor,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_anchor_at_relative] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
