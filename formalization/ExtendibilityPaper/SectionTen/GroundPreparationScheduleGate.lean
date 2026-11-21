import ExtendibilityPaper.SectionTen.GroundStateGrowth
import ExtendibilityPaper.Geometry.TameGrowthCircuit

/-! Growth gates for ground-space preparation from the support condition
alone (the first informal consequence after Lemma 10.17).

A growth gate records the finite-site data of one application of Lemma 10.17:
the retained overlap `kept` (the manuscript's `B`), the recreated sites
`fresh` (`B'C`), the window `small` (`B̃`) and the window
`small ∪ (kept ∪ fresh)` (`B̂ = B̃C`), together with the equality of the two
reduced ground-projector supports and the term cover. Its channel is the
Petz map of the normalized ground projector of `kept ∪ fresh`, applied after
erasing every other site of the gate support. It sends every zero-energy
state on a region containing `small` to a zero-energy state; no reference
state is recovered. Parallel layers and chronological sequences of such
gates keep this invariant. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open Matrix FiniteSystem

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

namespace LocalHamiltonian
variable (K : LocalHamiltonian H ι)

/-- Equation `eq:supps_assumption_v2`: the normalized ground projectors of the
two windows have reduced states on `B` with the same support. A ground
reference is unique when it exists, so the quantifier selects no data. -/
def SupportCondition {B small large : Finset Ω} (hBs : B ⊆ small) (hBl : B ⊆ large) : Prop :=
  ∀ (gs : K.GroundReference small) (gl : K.GroundReference large),
    (restrictState hBs gs.state).positive.supportProj =
      (restrictState hBl gl.state).positive.supportProj

/-- LTQO of `B` inside the small window gives the support condition for
every larger window. -/
theorem supportCondition_of_ltqo {B small large : Finset Ω} {hBs : B ⊆ small}
    (h : K.LTQO hBs) (hsl : small ⊆ large) : K.SupportCondition hBs (hBs.trans hsl) := by
  intro gs gl
  have he : restrictState hBs gs.state = restrictState (hBs.trans hsl) gl.state := by
    have h' := h gs.state (restrictState hsl gl.state) (gs.zeroEnergy K)
      ((gl.zeroEnergy K).restrict K hsl)
    rwa [restrictState_trans] at h'
  exact congrArg (fun s : QState (Basis H B) => s.positive.supportProj) he

/-- The finite-site data of one use of Lemma 10.17 inside the host `W`. -/
structure GrowthGate (W : Finset Ω) where
  support : Finset Ω
  kept : Finset Ω
  fresh : Finset Ω
  small : Finset Ω
  disjoint : Disjoint kept fresh
  kept_subset : kept ⊆ support
  fresh_subset : fresh ⊆ support
  kept_small : kept ⊆ small
  support_host : support ⊆ W
  patchRef : K.GroundReference (kept ∪ fresh)
  smallRef : K.GroundReference small
  largeRef : K.GroundReference (small ∪ (kept ∪ fresh))
  eqSupp : (restrictState kept_small smallRef.state).positive.supportProj =
    (restrictState (kept_small.trans Finset.subset_union_left) largeRef.state).positive.supportProj
  cover : ∀ i, K.support i ⊆ (W \ support) ∪ (kept ∪ fresh) →
    K.support i ⊆ (W \ support) ∪ kept ∨ K.support i ⊆ kept ∪ fresh

namespace GrowthGate
variable {K} {W Y : Finset Ω} (g : K.GrowthGate W)

/-- The untouched exterior together with the recreated patch. -/
abbrev maxOutput (Y : Finset Ω) : Finset Ω := (Y \ g.support) ∪ (g.kept ∪ g.fresh)

/-- Sites read or written by the gate, including the window `small`. -/
def footprint : Finset Ω := g.support ∪ g.small

theorem output_subset : g.kept ∪ g.fresh ⊆ g.support :=
  Finset.union_subset g.kept_subset g.fresh_subset

theorem exterior_output (Y : Finset Ω) : Disjoint (Y \ g.support) (g.kept ∪ g.fresh) :=
  Finset.disjoint_left.mpr fun _ hx ho => (Finset.mem_sdiff.mp hx).2 (g.output_subset ho)

theorem exterior_kept (Y : Finset Ω) : Disjoint (Y \ g.support) g.kept :=
  (g.exterior_output Y).mono_right Finset.subset_union_left

theorem retained_subset (hY : g.small ⊆ Y) : (Y \ g.support) ∪ g.kept ⊆ Y :=
  Finset.union_subset Finset.sdiff_subset (g.kept_small.trans hY)

theorem maxOutput_subset (hYW : Y ⊆ W) : g.maxOutput Y ⊆ W :=
  Finset.union_subset (Finset.sdiff_subset.trans hYW) (g.output_subset.trans g.support_host)

/-- Erase every site of the gate support except `kept`, then apply the Petz
map of the normalized ground projector of `kept ∪ fresh`. -/
def channel (hY : g.small ⊆ Y) : QChannel (Basis H Y) (Basis H (g.maxOutput Y)) :=
  (extendOnUnion (g.exterior_kept Y) (g.exterior_output Y)
    (K.sitePetz g.disjoint g.patchRef)).comp (restriction (g.retained_subset hY))

/-- The term cover of the gate on any available region inside the host. -/
theorem cover_on (hYW : Y ⊆ W) (i : ι)
    (hi : K.support i ⊆ (Y \ g.support) ∪ (g.kept ∪ g.fresh)) :
    K.support i ⊆ (Y \ g.support) ∪ g.kept ∨ K.support i ⊆ g.kept ∪ g.fresh := by
  have hW : (Y \ g.support) ∪ (g.kept ∪ g.fresh) ⊆ (W \ g.support) ∪ (g.kept ∪ g.fresh) :=
    Finset.union_subset_union (Finset.sdiff_subset_sdiff hYW (Finset.Subset.refl _))
      (Finset.Subset.refl _)
  rcases g.cover i (hi.trans hW) with h | h
  · left
    intro x hx
    rcases Finset.mem_union.mp (hi hx) with hA | hO
    · exact Finset.mem_union_left _ hA
    · rcases Finset.mem_union.mp (h hx) with hE | hk
      · exact ((Finset.mem_sdiff.mp hE).2 (g.output_subset hO)).elim
      · exact Finset.mem_union_right _ hk
  · exact Or.inr h

/-- The gate preserves the ground space of every region that contains its
small window. Only supports enter: the output need not be any reference. -/
theorem channel_zeroEnergy (hY : g.small ⊆ Y) (hYW : Y ⊆ W)
    (hc : K.CommutingOn (g.maxOutput Y)) (ρ : QState (Basis H Y)) (hz : K.ZeroEnergy ρ) :
    K.ZeroEnergy ((g.channel hY).mapState ρ) := by
  have hAB := g.retained_subset hY
  have hsup := K.growth_support_chain g.kept_small hY Finset.subset_union_left
    Finset.subset_union_right g.smallRef g.largeRef g.patchRef g.eqSupp ρ hz
  have hσ : (restrictState (Finset.subset_union_right : g.kept ⊆ (Y \ g.support) ∪ g.kept)
      (restrictState hAB ρ)).SupportedBy
      (restrictState Finset.subset_union_left g.patchRef.state) := by
    simpa only [restrictState_trans] using hsup
  exact K.sitePetz_zeroEnergy (g.exterior_output Y) g.disjoint g.patchRef hc
    (g.cover_on hYW) (restrictState hAB ρ) (hz.restrict K hAB) hσ

/-- The gate is the identity on the marginal outside its support. -/
theorem channel_exterior (hY : g.small ⊆ Y) (ρ : QState (Basis H Y)) :
    restrictState (Finset.subset_union_left : Y \ g.support ⊆ g.maxOutput Y)
      ((g.channel hY).mapState ρ) = restrictState Finset.sdiff_subset ρ := by
  rw [channel, QChannel.mapState_comp]
  change restrictState Finset.subset_union_left
    ((extendOnUnion (g.exterior_kept Y) (g.exterior_output Y)
      (K.sitePetz g.disjoint g.patchRef)).mapState (restrictState (g.retained_subset hY) ρ)) = _
  rw [extendOnUnion_exterior_state, restrictState_trans]

theorem exterior_inter (Y : Finset Ω) : Disjoint (Y \ g.support) (Y ∩ g.support) :=
  Finset.disjoint_left.mpr fun _ hx hi =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hi).2

/-- The gate data are an instance of the hypotheses of `ground_state_growth`
(Lemma 10.17) on every available region: `A = Y \ support` is `X'`,
`D = Y ∩ support` is `BB'E`, and `kept`, `fresh` are `B`, `B'C`. -/
theorem ground_state_growth_instance (hY : g.small ⊆ Y) (hYW : Y ⊆ W)
    (hc : K.CommutingOn (g.maxOutput Y)) :
    ∃ R : QChannel (Basis H (Y ∩ g.support)) (Basis H (g.kept ∪ g.fresh)),
      ∀ ρ : QState (Basis H ((Y \ g.support) ∪ (Y ∩ g.support))), K.ZeroEnergy ρ →
        K.ZeroEnergy ((extendOnUnion (g.exterior_inter Y) (g.exterior_output Y) R).mapState ρ) := by
  have hBD : g.kept ⊆ Y ∩ g.support := fun x hx =>
    Finset.mem_inter.mpr ⟨hY (g.kept_small hx), g.kept_subset hx⟩
  have hsX : g.small ⊆ (Y \ g.support) ∪ (Y ∩ g.support) := by
    intro x hx
    by_cases hs : x ∈ g.support
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hY hx, hs⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hY hx, hs⟩)
  exact K.ground_state_growth (g.exterior_inter Y) (g.exterior_output Y) g.disjoint hBD
    g.kept_small hsX Finset.subset_union_right g.smallRef g.largeRef g.eqSupp hc (g.cover_on hYW)

/-- The region after applying all gates with their maximal outputs. -/
def runMax : List (K.GrowthGate W) → Finset Ω → Finset Ω
  | [], Y => Y
  | g :: gs, Y => runMax gs (g.maxOutput Y)

theorem small_survives {g k : K.GrowthGate W} (hd : Disjoint g.footprint k.footprint)
    (hk : k.small ⊆ Y) : k.small ⊆ g.maxOutput Y := fun _ hx =>
  Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk hx, fun hs =>
    Finset.disjoint_left.mp hd (Finset.mem_union_left _ hs) (Finset.mem_union_right _ hx)⟩)

theorem runMax_subset (hYW : Y ⊆ W) : ∀ gs : List (K.GrowthGate W), runMax gs Y ⊆ W := by
  intro gs
  induction gs generalizing Y with
  | nil => exact hYW
  | cons g gs ih => exact ih (g.maxOutput_subset hYW)

theorem survives_outside {gs : List (K.GrowthGate W)} {x : Ω}
    (hout : ∀ g ∈ gs, x ∉ g.support) (hx : x ∈ Y) : x ∈ runMax gs Y := by
  induction gs generalizing Y with
  | nil => exact hx
  | cons g gs ih =>
    apply ih (fun k hk => hout k (by simp [hk]))
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hout g (by simp)⟩)

theorem output_survives {gs : List (K.GrowthGate W)}
    (hdis : gs.Pairwise (fun g k => Disjoint g.footprint k.footprint))
    {g : K.GrowthGate W} (hg : g ∈ gs) {x : Ω} (hx : x ∈ g.kept ∪ g.fresh) :
    x ∈ runMax gs Y := by
  induction gs generalizing Y with
  | nil => simp at hg
  | cons k gs ih =>
    have hd := List.pairwise_cons.mp hdis
    rcases List.mem_cons.mp hg with he | hg
    · subst g
      apply survives_outside (gs := gs)
      · intro g hg hxs
        exact Finset.disjoint_left.mp (hd.1 g hg)
          (Finset.mem_union_left _ (k.output_subset hx)) (Finset.mem_union_left _ hxs)
      · exact Finset.mem_union_right _ hx
    · exact ih hd.2 hg

/-- The maximal sequential output contains every target allowed by the parallel layer. -/
theorem target_subset_runMax (gs : List (K.GrowthGate W))
    (hdis : gs.Pairwise (fun g k => Disjoint g.footprint k.footprint)) {Z : Finset Ω}
    (hout : ∀ g ∈ gs, ∀ x ∈ Z, x ∈ g.support → x ∈ g.kept ∪ g.fresh)
    (hexterior : ∀ x ∈ Z, (∀ g ∈ gs, x ∉ g.support) → x ∈ Y) :
    Z ⊆ runMax gs Y := by
  intro x hx
  by_cases hh : ∃ g ∈ gs, x ∈ g.support
  · obtain ⟨g, hg, hxg⟩ := hh
    exact output_survives hdis hg (hout g hg x hx hxg)
  · have hh' : ∀ g ∈ gs, x ∉ g.support := by simpa using hh
    exact survives_outside hh' (hexterior x hx hh')

/-- Chronological composition of gates with pairwise disjoint footprints. -/
def serial : (gs : List (K.GrowthGate W)) → {Y : Finset Ω} →
    gs.Pairwise (fun g k => Disjoint g.footprint k.footprint) → (∀ g ∈ gs, g.small ⊆ Y) →
    QChannel (Basis H Y) (Basis H (runMax gs Y))
  | [], _, _, _ => QChannel.id
  | g :: gs, _, hdis, hin =>
    (serial gs (List.pairwise_cons.mp hdis).2 (fun k hk =>
      small_survives ((List.pairwise_cons.mp hdis).1 k hk) (hin k (List.mem_cons_of_mem _ hk)))).comp
      (g.channel (hin g (by simp)))

theorem serial_zeroEnergy (hc : ∀ U, U ⊆ W → K.CommutingOn U) :
    ∀ (gs : List (K.GrowthGate W)) {Y : Finset Ω}
      (hdis : gs.Pairwise (fun g k => Disjoint g.footprint k.footprint))
      (hin : ∀ g ∈ gs, g.small ⊆ Y) (_ : Y ⊆ W) (ρ : QState (Basis H Y)),
      K.ZeroEnergy ρ → K.ZeroEnergy ((serial gs hdis hin).mapState ρ)
  | [], _, _, _, _, ρ, hz => by
    change K.ZeroEnergy ((QChannel.id).mapState ρ)
    rwa [QChannel.mapState_id]
  | g :: gs, _, hdis, hin, hYW, ρ, hz => by
    have hd := List.pairwise_cons.mp hdis
    have h := serial_zeroEnergy hc gs hd.2 (fun k hk =>
      small_survives (hd.1 k hk) (hin k (List.mem_cons_of_mem _ hk))) (g.maxOutput_subset hYW) _
      (g.channel_zeroEnergy (hin g (by simp)) hYW (hc _ (g.maxOutput_subset hYW)) ρ hz)
    exact h

end GrowthGate

/-- One parallel layer of growth gates. The recorded geometric layer bounds
every footprint, so different gates act on disjoint sites. -/
structure GrowthLayer (W Y Z : Finset Ω) where
  layer : Geometry.Layer Ω
  gate : Fin layer.count → K.GrowthGate W
  footprint_subset : ∀ i, ((gate i).footprint : Set Ω) ⊆ (layer.gate i).support
  available : ∀ i, (gate i).small ⊆ Y
  source_subset : Y ⊆ W
  target_available : Z ⊆ GrowthGate.runMax (List.ofFn gate) Y

namespace GrowthLayer
variable {K} {W Y Z : Finset Ω} (p : K.GrowthLayer W Y Z)

theorem pairwise :
    (List.ofFn p.gate).Pairwise (fun g k => Disjoint g.footprint k.footprint) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have hd := p.layer.disjoint (ne_of_lt hij)
  exact Finset.disjoint_left.mpr fun x hi hj =>
    Set.disjoint_left.mp hd (p.footprint_subset i (Finset.mem_coe.mpr hi))
      (p.footprint_subset j (Finset.mem_coe.mpr hj))

theorem inputs_available : ∀ g ∈ List.ofFn p.gate, g.small ⊆ Y := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact p.available i

theorem target_subset (p : K.GrowthLayer W Y Z) : Z ⊆ W :=
  p.target_available.trans (GrowthGate.runMax_subset p.source_subset _)

/-- The gates in ascending order, then the partial trace to the target. -/
def channel : QChannel (Basis H Y) (Basis H Z) :=
  (restriction p.target_available).comp
    (GrowthGate.serial (List.ofFn p.gate) p.pairwise p.inputs_available)

theorem channel_zeroEnergy (hc : ∀ U, U ⊆ W → K.CommutingOn U)
    (ρ : QState (Basis H Y)) (hz : K.ZeroEnergy ρ) : K.ZeroEnergy (p.channel.mapState ρ) := by
  rw [channel, QChannel.mapState_comp]
  exact (GrowthGate.serial_zeroEnergy hc _ p.pairwise p.inputs_available p.source_subset ρ hz).restrict
    K p.target_available

end GrowthLayer

/-- Chronological sequences of parallel growth layers. -/
inductive GrowthSequence (W : Finset Ω) : Finset Ω → Finset Ω → Type _
  | nil (Y : Finset Ω) : GrowthSequence W Y Y
  | cons {Y Z T : Finset Ω} (head : K.GrowthLayer W Y Z) (tail : GrowthSequence W Z T) :
      GrowthSequence W Y T

namespace GrowthSequence
variable {K} {W : Finset Ω}

/-- The parallel layers of the circuit, in chronological order. -/
def geometric {Y Z : Finset Ω} : K.GrowthSequence W Y Z → Geometry.Circuit Ω
  | .nil _ => []
  | .cons p t => p.layer :: t.geometric

def channel {Y Z : Finset Ω} : K.GrowthSequence W Y Z → QChannel (Basis H Y) (Basis H Z)
  | .nil _ => QChannel.id
  | .cons p t => t.channel.comp p.channel

/-- The compiled circuit sends ground states to ground states. -/
theorem channel_zeroEnergy (hc : ∀ U, U ⊆ W → K.CommutingOn U) {Y Z : Finset Ω}
    (c : K.GrowthSequence W Y Z) (ρ : QState (Basis H Y)) (hz : K.ZeroEnergy ρ) :
    K.ZeroEnergy (c.channel.mapState ρ) := by
  induction c with
  | nil Y => rwa [channel, QChannel.mapState_id]
  | cons p t ih =>
    rw [channel, QChannel.mapState_comp]
    exact ih _ (p.channel_zeroEnergy hc ρ hz)

end GrowthSequence
end LocalHamiltonian
end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.supportCondition_of_ltqo,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.GrowthGate.channel_zeroEnergy,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.GrowthGate.channel_exterior,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.GrowthGate.ground_state_growth_instance,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.GrowthGate.serial_zeroEnergy,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.GrowthLayer.channel_zeroEnergy,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.GrowthSequence.channel_zeroEnergy] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
