import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorProtection

/-! The exterior readout of the standard merging configuration from the
marginal on the old host.

`exterior_readout_of_gluing` is `exterior_readout_on_sheet` in the
quotient `Q.Bridge` of an exterior gluing, with the agreement on the outer
shell replaced by the output of the gluing: the state `γ` with spectator
`P` has the marginal of the host purification `ψ` on the old occurrences
`o y` over a set `A₁` of old points containing the outer shell. Here `o`
is any map from the old points to the quotient over the physical map with
values on the annulus sheet; for an exterior gluing it is
`fun y => e (Glued.right l r' y)`, see
`IsExteriorGluing.exists_oldOccurrence`. The section `f` takes values on the annulus sheet off the
tube, the shell consists of old points and misses the tube. The
purification `ψ` is a state on `P × D` for any bounded `D` containing the
closed ball and `A₁`.

`exterior_readout_of_gluing_subhost` states the old marginal against the
partial trace of `ψ` to a region `D₁ ⊆ D` containing `A₁`: the
purification host `D` of the readout may be larger than the region on
which the gluing returns its marginal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness SectionEight
open _root_.ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace TameRelative MicroRecipe WorkingCollar SmoothHoledBall
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical
universe u v
variable {d : ℕ} [NeZero d]

/-- **The exterior readout from the marginal on the old host.** -/
theorem exterior_readout_of_gluing (F : SmoothDiskEmbedding d) (i : Fin d)
    {s a w₀ b Qr r : ℝ} (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀)
    (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8) (hQ : 0 < Qr) (hQb : Qr ≤ b/512)
    (hr : 0 < r) (hrb : 2*r ≤ b/512) (hs : r ≤ (MainScales.constants d).macroscopic*Qr)
    (margin : 2*r+w₀ ≤ a/4) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (configuration F i a).support ⊆ closedBall c L ∧
      ∃ guard : ℝ, ∀ {T S K Wn D₀ old : Set (Ambient d)} {r₀ : ℝ}
        (Q : Overlap T S K Wn D₀ r₀) (H : AmbientSpinSystem.{0,u} (Ambient d))
        (o : ↥old → Q.Bridge) (hright : ∀ y, Q.phys (o y)=y.val)
        (_ : ∀ y, o y∈range Q.annulusPoint) {Yh : Set (Ambient d)}
        (_ : closedBall c L ⊆ Yh)
        (f : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),Q.Bridge))
        (right : ∀ x,Q.phys (f x)=x.val)
        (_ : ∀ x : ↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)), x.val∉T →
          f x∈range Q.annulusPoint)
        (_ : outerShell c L Qr ⊆ old) (_ : Disjoint (outerShell c L Qr) T)
        {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ}
        (_ : 0 < micro) (_ : micro ≤ (MainScales.constants d).microscopic*r)
        (_ : closedBall 0 guard ⊆ U)
        (_ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
        {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D ⊆ U)
        (hLD : closedBall c L ⊆ D) {X Y : Set Q.Bridge} (hXY : X ⊆ Y)
        (_ : selectedOccurrences Q f (closedBall c L) ⊆ Y)
        (_ : selectedOccurrences Q f (closedBall c L \
          {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4}) ⊆ X)
        {A₁ : Set (Ambient d)} (_ : outerShell c L Qr ⊆ A₁) (hA₁D : A₁ ⊆ D)
        (hOX : oldOccurrences o A₁ ⊆ X) (P : Type v) [Fintype P] [DecidableEq P]
        (ψ : QState (P × H.RegionBasis D hD))
        (_ : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
        (γ : QState (P × (physicalSource Q H).RegionBasis X))
        (_ : γ∈(constraints (physicalSource Q H) (BallDataOn.ofFiniteState hU σ) Y r
          (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
            ((physicalSource Q H).regionSites_mono hXY))
        (_ : (((physicalSource Q H).restriction hOX).ancilla P).mapState γ=
          ((toSource (physicalSource Q H) (oldOccurrences_injOn H o hright A₁) hD
            ((phys_oldOccurrences_subset H o hright A₁).trans hA₁D)).ancilla P).mapState ψ)
        {J : Set (Ambient d)}
        (_ : J ⊆ (closedBall c L \ (configuration F i a).support) ∪ (configuration F i a).B),
        ∃ (hJX : selectedOccurrences Q f J ⊆ X) (hJD : J ⊆ D),
          (((physicalSource Q H).restriction hJX).ancilla P).mapState γ=
            ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right J) hD
              ((phys_selectedOccurrences_subset Q H f right J).trans hJD)).ancilla P).mapState
                ψ := by
  obtain ⟨L₀,hL₀,h⟩ := exterior_readout_on_sheet.{u,v} F i Pc wide hw₀ hw₀a hb hbw hQ hQb hr hrb
    hs margin c
  refine ⟨L₀,hL₀,fun L hL => ?_⟩
  obtain ⟨hsup,guard,hall⟩ := h L hL
  refine ⟨hsup,guard,?_⟩
  intro T S K Wn D₀ old r₀ Q H o hright hann Yh hYh f right rest hShellOld hShellT U hU
    σ micro hmicro hsmall hguard hσ D hD hDU hLD X Y hXY hfY hfX A₁ hA₁ hA₁D hOX P _ _ ψ hm γ hγ hold
    J hJ
  obtain ⟨hCX,hprotect⟩ := protection_of_old_marginal H o hright hann f right rest hA₁ hShellOld
    hShellT hD hA₁D hOX P ψ γ hold
  exact hall Q H hYh f right hU σ hmicro hsmall hguard hσ hD hDU hLD hXY hfY hfX hCX P ψ hm γ hγ
    hprotect hJ

/-- **The exterior readout from the marginal on the old host, with an
enlarged purification host.** The old marginal is stated against the
partial trace of `ψ` to `D₁ ⊆ D`. -/
theorem exterior_readout_of_gluing_subhost (F : SmoothDiskEmbedding d) (i : Fin d)
    {s a w₀ b Qr r : ℝ} (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀)
    (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8) (hQ : 0 < Qr) (hQb : Qr ≤ b/512)
    (hr : 0 < r) (hrb : 2*r ≤ b/512) (hs : r ≤ (MainScales.constants d).macroscopic*Qr)
    (margin : 2*r+w₀ ≤ a/4) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (configuration F i a).support ⊆ closedBall c L ∧
      ∃ guard : ℝ, ∀ {T S K Wn D₀ old : Set (Ambient d)} {r₀ : ℝ}
        (Q : Overlap T S K Wn D₀ r₀) (H : AmbientSpinSystem.{0,u} (Ambient d))
        (o : ↥old → Q.Bridge) (hright : ∀ y, Q.phys (o y)=y.val)
        (_ : ∀ y, o y∈range Q.annulusPoint) {Yh : Set (Ambient d)}
        (_ : closedBall c L ⊆ Yh)
        (f : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),Q.Bridge))
        (right : ∀ x,Q.phys (f x)=x.val)
        (_ : ∀ x : ↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)), x.val∉T →
          f x∈range Q.annulusPoint)
        (_ : outerShell c L Qr ⊆ old) (_ : Disjoint (outerShell c L Qr) T)
        {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ}
        (_ : 0 < micro) (_ : micro ≤ (MainScales.constants d).microscopic*r)
        (_ : closedBall 0 guard ⊆ U)
        (_ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
        {D₁ D : Set (Ambient d)} (hD₁ : Bornology.IsBounded D₁) (hD : Bornology.IsBounded D)
        (hD₁D : D₁ ⊆ D) (hDU : D ⊆ U)
        (hLD : closedBall c L ⊆ D) {X Y : Set Q.Bridge} (hXY : X ⊆ Y)
        (_ : selectedOccurrences Q f (closedBall c L) ⊆ Y)
        (_ : selectedOccurrences Q f (closedBall c L \
          {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4}) ⊆ X)
        {A₁ : Set (Ambient d)} (_ : outerShell c L Qr ⊆ A₁) (hA₁D : A₁ ⊆ D₁)
        (hOX : oldOccurrences o A₁ ⊆ X) (P : Type v) [Fintype P] [DecidableEq P]
        (ψ : QState (P × H.RegionBasis D hD))
        (_ : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
        (γ : QState (P × (physicalSource Q H).RegionBasis X))
        (_ : γ∈(constraints (physicalSource Q H) (BallDataOn.ofFiniteState hU σ) Y r
          (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
            ((physicalSource Q H).regionSites_mono hXY))
        (_ : (((physicalSource Q H).restriction hOX).ancilla P).mapState γ=
          ((toSource (physicalSource Q H) (oldOccurrences_injOn H o hright A₁) hD₁
            ((phys_oldOccurrences_subset H o hright A₁).trans hA₁D)).ancilla P).mapState
              (((H.restriction hD₁ hD hD₁D).ancilla P).mapState ψ))
        {J : Set (Ambient d)}
        (_ : J ⊆ (closedBall c L \ (configuration F i a).support) ∪ (configuration F i a).B),
        ∃ (hJX : selectedOccurrences Q f J ⊆ X) (hJD : J ⊆ D),
          (((physicalSource Q H).restriction hJX).ancilla P).mapState γ=
            ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right J) hD
              ((phys_selectedOccurrences_subset Q H f right J).trans hJD)).ancilla P).mapState
                ψ := by
  obtain ⟨L₀,hL₀,h⟩ := exterior_readout_on_sheet.{u,v} F i Pc wide hw₀ hw₀a hb hbw hQ hQb hr hrb
    hs margin c
  refine ⟨L₀,hL₀,fun L hL => ?_⟩
  obtain ⟨hsup,guard,hall⟩ := h L hL
  refine ⟨hsup,guard,?_⟩
  intro T S K Wn D₀ old r₀ Q H o hright hann Yh hYh f right rest hShellOld hShellT U hU
    σ micro hmicro hsmall hguard hσ D₁ D hD₁ hD hD₁D hDU hLD X Y hXY hfY hfX A₁ hA₁ hA₁D hOX P _ _ ψ
    hm γ hγ hold J hJ
  obtain ⟨hCX,hprotect⟩ := protection_of_old_marginal_subhost H o hright hann f right rest hA₁
    hShellOld hShellT hD₁ hD hD₁D hA₁D hOX P ψ γ hold
  exact hall Q H hYh f right hU σ hmicro hsmall hguard hσ hD hDU hLD hXY hfY hfX hCX P ψ hm γ hγ
    hprotect hJ

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exterior_readout_of_gluing,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exterior_readout_of_gluing_subhost]
      do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
