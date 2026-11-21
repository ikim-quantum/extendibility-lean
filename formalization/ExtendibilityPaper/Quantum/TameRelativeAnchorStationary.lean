import ExtendibilityPaper.Quantum.TameRelativeReadoutPreservation
import ExtendibilityPaper.Quantum.TameSelectedAnchoredChannel
import ExtendibilityPaper.Geometry.ClosedFixedNormalCollarStationary

/-! The actual selected anchor has a relatively open germ preserving every
closed fixed-collar parameter. No ambient openness of its domain is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p : Point b R} {K : Set N} {hr : 0<r} {hw : 8*r<R}

/-- Relative openness is enough: the uniform compact uniqueness argument
runs on the actual anchor domain itself. -/
theorem exists_open_closed_collar_germ (a : Anchor p K hr hw) :
    ∃ B : Set a.domain, IsOpen B ∧ (⟨p,a.mem_domain⟩ : a.domain) ∈ B ∧
      ∀ q s : a.domain, q ∈ B → s ∈ B →
        ∀ cq : ClosedFixedNormalCollar q.val K,
        ∀ cs : ClosedFixedNormalCollar s.val K,
        ∀ z : K × Icc (0 : ℝ) R,
          (a.embedding (H:=H) q s).map (original b (3*r) (cs.map z)) =
            original b (8*r) (cq.map z) := by
  let : CompactSpace N := b.compactSpace
  let g : a.domain → N → Completion b (8*r) :=
    fun q n => a.map q (original b (4*r) (b.inclusion n))
  let h : a.domain → N → Completion b (8*r) :=
    fun _ n => original b (8*r) (b.inclusion n)
  have hg : Continuous (fun qn : a.domain × N => g qn.1 qn.2) :=
    a.continuous_map.comp (continuous_fst.prodMk
      ((continuous_original b (4*r)).comp (b.inclusion.contMDiff.continuous.comp continuous_snd)))
  have hh : Continuous (fun qn : a.domain × N => h qn.1 qn.2) :=
    (continuous_original b (8*r)).comp (b.inclusion.contMDiff.continuous.comp continuous_snd)
  have he := eventually_eq_of_compact_lifts_of_comp_eq (p.completedMap (8*r))
    (p.completedMap_isLocallyInjective (8*r) (by linarith) hw) g h hg hh
    (⟨p,a.mem_domain⟩ : a.domain)
    (fun n => by change a.map _ _ = _; rw [a.base,inclusion_original])
  obtain ⟨B,hBsub,hBo,hpB⟩ := mem_nhds_iff.mp he
  have hstat (q : a.domain) (n : K) :
      q.val.f.map (b.inclusion n.val) = p.f.map (b.inclusion n.val) ∧
      q.val.normal.map n.val = p.normal.map n.val := by
    obtain ⟨O,hO,heq⟩ := a.relative_open
    have hsub : a.domain ⊆ stationaryRegion p K := heq.symm ▸ inter_subset_right
    exact hsub q.property n.val n.property
  have hboundary (q : a.domain) (hq : q ∈ B) (n : K) :
      a.map q (original b (4*r) (b.inclusion n.val)) =
        original b (8*r) (b.inclusion n.val) := by
    apply hBsub hq n.val
    change p.completedMap (8*r) (a.map q _) = p.completedMap (8*r) (original b (8*r) _)
    rw [a.physical,q.val.completedMap_original,p.completedMap_original]
    exact (hstat q n).1
  let cp := p.closedFixedNormalCollar K
  have hcollar (q : a.domain) (hq : q ∈ B) (cq : ClosedFixedNormalCollar q.val K)
      (z : K × Icc (0 : ℝ) R) :
      a.map q (original b (4*r) (cq.map z)) = original b (8*r) (cp.map z) :=
    p.completed_lift_stationary_closed_collar q.val (8*r) (4*r) (by linarith) hw
      (a.map q) (a.continuous_map.comp (continuous_const.prodMk continuous_id))
      (a.physical q) cp cq z.1 (hboundary q hq z.1)
      (hstat q z.1).1 (hstat q z.1).2 z.2
  refine ⟨B,hBo,hpB,?_⟩
  intro q s hq hs cq cs z
  have ht : anchoredTransition a.map hr a.cover a.height q s
      (original b (3*r) (cs.map z)) = original b (4*r) (cq.map z) := by
    apply (a.closed_map q).injective
    rw [anchoredTransition_right a.map hr a.cover a.height q s,
      inclusion_original,hcollar s hs cs z,hcollar q hq cq z]
  change inclusion (by linarith : 4*r ≤ 8*r)
    (anchoredTransition a.map hr a.cover a.height q s _) = _
  rw [ht,inclusion_original]

/-- Every point of the selected anchor inherits the original reference
boundary conditions; no new collar or channel choice is made. -/
def relativePoint {fixed : Set N} (F : TameRelative.Reference b R fixed)
    (p : TameRelative.Region F) (a : Anchor p.val fixed hr hw) (q : a.domain) :
    TameRelative.Region F := by
  have hstat : q.val ∈ stationaryRegion p.val fixed := by
    obtain ⟨O,hO,heq⟩ := a.relative_open
    have hsub : a.domain ⊆ stationaryRegion p.val fixed := heq.symm ▸ inter_subset_right
    exact hsub q.property
  exact ⟨q.val,
    fun n hn => (hstat n hn).1.trans (p.property.1 n hn),
    fun n hn => (hstat n hn).2.trans (p.property.2 hn)⟩

/-- The actual relative anchor germ conserves the full closed-R readout.
The neighborhood is chosen before every input macro channel, density, and
spectator; only the already retained macro core identity is used. -/
theorem exists_open_reference_readout_germ {fixed : Set N}
    (F : TameRelative.Reference b R fixed) (p : TameRelative.Region F)
    (a : Anchor p.val fixed hr hw) :
    ∃ B : Set a.domain, IsOpen B ∧ (⟨p.val,a.mem_domain⟩ : a.domain) ∈ B ∧
      ∀ q s : a.domain, q ∈ B → s ∈ B →
        ∀ Ψ : QChannel (TameStateFamily.OriginalBasis (H:=H) q.val)
          (TameSelectedNearbyChannel.Host (H:=H) q.val fixed hr hw),
        TameSelectedNearbyChannel.MacroCore.{u,v,w,uA} q.val fixed Ψ →
        ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ : QState (A × TameStateFamily.OriginalBasis (H:=H) q.val),
          ((TameRelativeStateFamily.readout H F (relativePoint F p a s)).ancilla A).mapState
            (((a.channel q s Ψ).ancilla A).mapState ρ) =
          ((TameRelativeStateFamily.readout H F (relativePoint F p a q)).ancilla A).mapState ρ := by
  obtain ⟨B,hBo,hpB,hparameter⟩ := a.exists_open_closed_collar_germ (H:=H)
  refine ⟨B,hBo,hpB,?_⟩
  intro q s hq hs Ψ hΨ A _ _ ρ
  exact TameRelativeReadoutPreservation.reference_readout_channel F
    (relativePoint F p a q) (relativePoint F p a s) (a.embedding q s)
    (a.embedding_witness q s)
    (hparameter q s hq hs (TameRelative.Region.collar F (relativePoint F p a q))
      (TameRelative.Region.collar F (relativePoint F p a s))) Ψ hΨ A ρ

end ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_closed_collar_germ,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_reference_readout_germ] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in actual closed collar germ"
