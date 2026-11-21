import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCover
import ExtendibilityPaper.Geometry.WorkingCollarDeepCut

/-! Fixed deep cores lie in images of genuinely nearby shallower cores.
Depth is measured in the actual inward collar independently of the attached
outer working width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry

theorem eventually_mapsTo_open_of_compact
    {P A X : Type*} [TopologicalSpace P] [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] (f : P → A → X)
    (hf : Continuous (fun qx : P × A => f qx.1 qx.2)) (p : P)
    {S : Set X} (hS : IsOpen S) (hbase : ∀ x, f p x ∈ S) :
    ∀ᶠ q in 𝓝 p, ∀ x, f q x ∈ S := by
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ (univ : Set A), f q x ∈ S := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact hf.continuousAt (hS.mem_nhds (hbase x))
  filter_upwards [h] with q hq x
  exact hq x (mem_univ _)

namespace TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The reference deeper core is covered by the transported nearby shallower
core. No relation between inward depths and outer width is imposed. -/
theorem exists_open_completed_lift_deep_cover (p : Point b R)
    (a c k₀ k₁ : ℝ) (hc : 0 < c) (hca : c ≤ a) (haR : a < R)
    (hk₀ : 0 < k₀) (hgap : k₀ < k₁) (hk₁R : k₁ < R)
    {margin : Set (Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (inclusionContinuous hca)
      (p.completedContinuous c) margin) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, ∃ hq : q.completedContinuous c ∈ L.maps,
        original b a '' deepOriginal p.collar k₁ ⊆
          (L.map ⟨q.completedContinuous c,hq⟩) ''
            (original b c '' deepOriginal q.collar k₀) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  have ha : 0 < a := hc.trans_le hca
  let W := (fun q : Point b R => q.completedContinuous c) ⁻¹' L.maps
  have hW : IsOpen W := L.open_maps.preimage (continuous_completedContinuous hc.le)
  have hpW : p ∈ W := L.base_mem
  let φ : W → L.maps := fun q => ⟨q.val.completedContinuous c,q.property⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous hc.le).comp continuous_subtype_val).subtype_mk _
  let E : W × Completion b c → Completion b a := fun qx => L.lift (φ qx.1,qx.2)
  have hE : Continuous E :=
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  have hphysical (q : W) (x : Completion b c) :
      p.completedMap a (E (q,x)) = q.val.completedMap c x := L.physical (φ q,x)
  have hbase (x : Completion b c) : E (⟨p,hpW⟩,x) = inclusion hca x := L.base_lift x
  obtain ⟨U,hU,hpU,hUW,hinner⟩ := p.exists_open_continuous_transported_inward a c k₀ ha haR hca
    hk₀.le (hgap.trans hk₁R) W hW hpW E hE hphysical hbase
  let w : U → W := fun q => ⟨q.val,hUW q.property⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  let pU : U := ⟨p,hpU⟩
  let K := original b a '' deepOriginal p.collar k₁
  have hK : IsClosed K := (original_isClosedEmbedding b a).isClosedMap _
    (isClosed_deepOriginal p.collar k₁ hk₁R.le)
  have hin : ∀ᶠ q : U in 𝓝 pU, ∀ z : N × Icc (0:ℝ) k₀,
      E (w q,original b c (q.val.inwardStrip k₀ z)) ∉ K := by
    apply eventually_mapsTo_open_of_compact _ hinner pU hK.isOpen_compl
    intro z hz
    change E (⟨p,hpW⟩,original b c (p.inwardStrip k₀ z)) ∈ K at hz
    rw [hbase] at hz
    obtain ⟨x,hx,heq⟩ := hz
    have hxz : x = p.inwardStrip k₀ z := (original_injective b a) heq
    exact (mem_deepOriginal_iff p.collar k₁ x).mp hx z.1 z.2.val
      z.2.property.1 (z.2.property.2.trans_lt hgap) hxz.symm
  have houterCont : Continuous (fun qz : U × (N × Icc (-c) 0) => E (w qz.1,outer b c qz.2)) :=
    hE.comp ((hw.comp continuous_fst).prodMk ((continuous_outer b c).comp continuous_snd))
  have hout : ∀ᶠ q : U in 𝓝 pU, ∀ z : N × Icc (-c) 0, E (w q,outer b c z) ∉ K := by
    apply eventually_mapsTo_open_of_compact _ houterCont pU hK.isOpen_compl
    intro z hz
    change E (⟨p,hpW⟩,outer b c z) ∈ K at hz
    rw [hbase] at hz
    obtain ⟨x,hx,heq⟩ := hz
    have hm : x = b.inclusion z.1 := congrArg (fun z : Completion b a => z.val.1) heq
    have hn := (mem_deepOriginal_iff p.collar k₁ x).mp hx z.1 0 le_rfl (hk₀.trans hgap)
    apply hn
    rw [inwardHalf_eq_zero le_rfl,p.collar.boundary_eq,p.boundary_eq]
    exact hm.symm
  obtain ⟨B,hBsub,hBo,hpB⟩ := mem_nhds_iff.mp (hin.and hout)
  let O := Subtype.val '' B
  have hO : IsOpen O := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hBo
  have hpO : p ∈ O := ⟨pU,hpB,rfl⟩
  obtain ⟨C,hC,hpC,hcover⟩ := p.exists_open_completed_lift_cover a c 0 le_rfl hc hca haR L
  refine ⟨O∩C,hO.inter hC,⟨hpO,hpC⟩,?_⟩
  rintro q ⟨⟨qU,hqU,rfl⟩,hqC⟩
  obtain ⟨hqL,hqc⟩ := hcover qU.val hqC
  refine ⟨hqL,?_⟩
  rintro z ⟨m,hm,rfl⟩
  have hz : original b a m ∈ range (inclusion (b := b) (show (0:ℝ) ≤ a by linarith)) :=
    ⟨original b 0 m,rfl⟩
  obtain ⟨x,hx⟩ := hqc hz
  have hxK : E (w qU,x) ∈ K := by
    change (L.map ⟨qU.val.completedContinuous c,(w qU).property⟩ x) ∈ K
    rw [hx]
    exact ⟨m,hm,rfl⟩
  rcases x.property with hzero | ⟨⟨n,hn⟩,ht⟩
  · have hxo : original b c x.val.1 = x := Subtype.ext (Prod.ext rfl hzero.symm)
    have hdeep : x.val.1 ∈ deepOriginal qU.val.collar k₀ := by
      rw [mem_deepOriginal_iff]
      intro n t ht0 htk heq
      have havoid := (hBsub hqU).1 (n,⟨t,ht0,htk.le⟩)
      apply havoid
      rw [show qU.val.inwardStrip k₀ (n,⟨t,ht0,htk.le⟩) = x.val.1 from heq,hxo]
      exact hxK
    exact ⟨x,⟨x.val.1,hdeep,hxo⟩,hx⟩
  · have hxo : outer b c (n,⟨x.val.2,ht⟩) = x := Subtype.ext (Prod.ext hn rfl)
    exact ((hBsub hqU).2 (n,⟨x.val.2,ht⟩) (hxo.symm ▸ hxK)).elim

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.eventually_mapsTo_open_of_compact,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_deep_cover] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
