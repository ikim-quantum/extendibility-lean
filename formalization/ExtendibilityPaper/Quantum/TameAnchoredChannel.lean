import ExtendibilityPaper.Geometry.WorkingCollarCommonAnchorCore
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredTransition
import ExtendibilityPaper.Quantum.TameNearbyBidirectional
import ExtendibilityPaper.Quantum.TameMacroWitnessFull

/-! Actual nearby channels through one common source chart. The chart and its
protected core are constructed geometrically; every quantum comparison uses
the same macro channel at its input point, before choosing a spectator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameAnchoredChannel
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameMacroRecovery TameNearbyBidirectional ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- A single actual chart retains the common reference core as well as the
source embeddings. No quantum data enter this structure. -/
structure Anchor (p : Point b R) (hr : 0<r) (hw : 8*r<R) where
  domain : Set (Point b R)
  isOpen_domain : IsOpen domain
  mem_domain : p ∈ domain
  map : domain → Completion b (4*r) → Completion b (8*r)
  continuous_map : Continuous (fun qx : domain × Completion b (4*r) => map qx.1 qx.2)
  closed_map : ∀ q, IsClosedEmbedding (map q)
  physical : ∀ q x, p.completedMap (8*r) (map q x) = q.val.completedMap (4*r) x
  base : ∀ x, map ⟨p,mem_domain⟩ x = inclusion (by linarith : 4*r≤8*r) x
  cover : ∀ q, range (inclusion (b:=b) (by linarith : 7*r/2≤8*r)) ⊆ range (map q)
  height : ∀ q x, |(map q x).val.2-x.val.2| < r/4
  deep_inside : ∀ q, map q '' (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
    original b (8*r) '' deepOriginal p.collar (4*r)
  deep_cover : ∀ q, original b (8*r) '' deepOriginal p.collar (4*r) ⊆
    map q '' (original b (4*r) '' deepOriginal q.val.collar (3*r))

theorem exists_anchor (p : Point b R) (hr : 0<r) (hw : 8*r<R) :
    Nonempty (Anchor p hr hw) := by
  obtain ⟨O,hO,hp,E,hE,he,hphys,hbase,hcover,hheight,hinside,hdeep⟩ :=
    p.exists_open_common_anchor_core r hr hw
  exact ⟨⟨O,hO,hp,(fun q x => E (q,x)),hE,he,hphys,hbase,hcover,hheight,hinside,hdeep⟩⟩

variable {p : Point b R} {hr : 0<r} {hw : 8*r<R}
namespace Anchor
variable (a : Anchor p hr hw)

/-- The contravariant source map reads the target region inside the grown
input region. Source occurrences, including coincident sheets, are retained. -/
def embedding (q s : a.domain) : SourceEmbedding
    (workingSource H s.val (3*r) (by linarith) (by linarith : 3*r<R))
    (workingSource H q.val (8*r) (by linarith) hw) where
  map := inclusion (by linarith : 4*r≤8*r) ∘
    anchoredTransition a.map hr a.cover a.height q s
  injective := (WorkingCollar.inclusion_injective (by linarith : 4*r≤8*r)).comp
    (anchoredTransition_injective a.map hr a.cover a.height
      (fun q => (a.closed_map q).injective) q s)
  physical := fun x => (q.val.completedMap_inclusion _ _).trans
    (anchoredTransition_physical a.map hr a.cover a.height p Subtype.val a.physical q s x)

theorem embedding_closed (q s : a.domain) : IsClosedEmbedding (a.embedding (H:=H) q s).map :=
  (inclusion_isClosedEmbedding (by linarith : 4*r≤8*r)).comp
    (anchoredTransition_isClosedEmbedding a.map hr a.cover a.height a.continuous_map
      (fun q => (a.closed_map q).injective) q s)

theorem embedding_witness (q s : a.domain) :
    (a.embedding (H:=H) q s).map '' witnessRegion b (3*r) (2*r) ⊆
      cut q.val (8*r) (3*r) := by
  have hheight (x : Completion b (3*r)) :
      |((a.embedding (H:=H) q s).map x).val.2-x.val.2| < r/2 :=
    anchoredTransition_height a.map hr a.cover a.height q s x
  have hcut : witnessRegion b (8*r) (2*r+r/2) ⊆ cut q.val (8*r) (3*r) := by
    rcases q with ⟨⟨f,h,n,hR,hc,hu⟩,hq⟩
    cases h
    intro x hx
    change -(2*r+r/2)<x.val.2 at hx
    exact (mem_cutRegion_iff hu.some (8*r) (8*r) (by linarith) (by linarith) x).mpr
      (by linarith [hx])
  exact (image_witnessRegion_subset_of_height_close _ hheight (2*r)).trans hcut

def channel (q s : a.domain)
    (Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val hr hw)) :
    QChannel (OriginalBasis (H:=H) q.val) (OriginalBasis (H:=H) s.val) :=
  (TameNearbyWitnessRestriction.channel (a.embedding q s)
    (TameNearbyWitnessRestriction.visible_subset_host (a.embedding q s) hr
      (a.embedding_witness q s))).comp Ψ

theorem channel_preserves (data : BallDataOn H U R) (hrR : r≤R)
    (q s : a.domain)
    (Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val hr hw))
    (hΨ : MacroPreserves.{u,v,w,uA} data hrR q.val Ψ) :
    MapsTo (a.channel q s Ψ).mapState (states data hr hw hrR q.val) (states data hr hw hrR s.val) ∧
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo ((a.channel q s Ψ).ancilla A).mapState
        (statesA data hr hw hrR q.val A) (statesA data hr hw hrR s.val A) := by
  constructor
  · intro ρ hρ
    rw [channel,QChannel.mapState_comp]
    have h := TameNearbyWitnessRestriction.channel_mem_stateSet (a.embedding q s)
      (a.embedding_closed q s).isEmbedding data hr hrR (by linarith : 2*r<3*r)
      (a.embedding_witness q s) (Ψ.mapState ρ) (hΨ.1 ρ hρ)
    rw [stateSet_width_eq (by linarith) (by linarith : 3*r<R) (by linarith) hw
      data hr hrR (by linarith) (by linarith) s.val] at h
    exact h
  · intro A _ _ ρ hρ
    rw [channel,QChannel.mapState_ancilla_comp]
    have h := TameNearbyWitnessRestriction.channel_mem_stateSetWithAncilla (a.embedding q s)
      (a.embedding_closed q s).isEmbedding data hr hrR (by linarith : 2*r<3*r)
      (a.embedding_witness q s) A ((Ψ.ancilla A).mapState ρ) (hΨ.2 A ρ hρ)
    rw [stateSetWithAncilla_width_eq (by linarith) (by linarith : 3*r<R) (by linarith) hw
      data A hr hrR (by linarith) (by linarith) s.val] at h
    exact h

end Anchor

/-- Local extendibility supplies one macro channel at each buffered input
point. Every comparison from that point uses this same channel, uniformly
for all target points and all spectators. -/
theorem exists_macros (a : Anchor p hr hw) (data : BallDataOn H U R)
    {micro : ℝ} (hmicro : 0<micro) (hsmall : micro≤MainScales.microscopic d*r)
    (hscale : r≤MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR := MainScales.reference_le_data hr hscale
    ∃ Ψ : (q : a.domain) → q.val.HasDataBuffer U (8*r) →
        QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val hr hw),
      ∀ q hb, MacroPreserves.{u,v,w,uA} data hrR q.val (Ψ q hb) ∧
        MacroCore.{u,v,w,uA} q.val (Ψ q hb) ∧
        ∀ s : a.domain,
          MapsTo (a.channel q s (Ψ q hb)).mapState
            (states data hr hw hrR q.val) (states data hr hw hrR s.val) ∧
          ∀ (A : Type uA) [Fintype A] [DecidableEq A],
            MapsTo ((a.channel q s (Ψ q hb)).ancilla A).mapState
              (statesA data hr hw hrR q.val A) (statesA data hr hw hrR s.val A) := by
  intro hrR
  have hex (q : a.domain) (hb : q.val.HasDataBuffer U (8*r)) :
      ∃ Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val hr hw),
        MacroPreserves.{u,v,w,uA} data hrR q.val Ψ ∧ MacroCore.{u,v,w,uA} q.val Ψ := by
    obtain ⟨Ψ,hΨ,hΨA,hcore⟩ := TameMacroWitness.exists_original_witness_channel_full
      q.val data hr (MainScales.curvature_bound hscale) hmicro
      (MainScales.microscopic_bound hsmall) hb hdata
    refine ⟨Ψ,⟨?_,?_⟩,hcore⟩
    · exact hΨ (8*r) (by linarith) hw (by linarith)
    · intro A _ _
      exact hΨA A (8*r) (by linarith) hw (by linarith)
  choose Ψ hΨ using hex
  exact ⟨Ψ,fun q hb => ⟨(hΨ q hb).1,(hΨ q hb).2,
    fun s => a.channel_preserves data hrR q s (Ψ q hb) (hΨ q hb).1⟩⟩

end ExtendibilityPaper.TameAnchoredChannel

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameAnchoredChannel.exists_anchor,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_closed,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_witness,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.channel_preserves,
      ``ExtendibilityPaper.TameAnchoredChannel.exists_macros] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
