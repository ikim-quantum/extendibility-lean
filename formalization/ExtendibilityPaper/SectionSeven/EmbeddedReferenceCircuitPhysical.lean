import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitMain
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.TameStateFamily

/-!
# The information convex set of an embedded extension source

Manuscript reference: Definition `def:ICS` and the first lines of the proof
of Proposition `prop:ball-unique-0`, where the witness of `IC(M, f₁)` is an
`r₁`-consistent state on `Y⁺ = (f₁)_{+2r₁}(M^{+2r₁})`.

A source witness is tested on every embedded ball section inside the witness
region `W`. A domain witness on the physical image is tested on every
reference ball inside that image. When the source map is injective on an
open `W` whose image is exhausted by images of compact subsets of `W`, every
reference ball inside the image lifts to a section inside `W`. The two
families of tests then agree, and the occurrence relabelling identifies the
two information convex sets together with their visible marginals.

The witness region is open: an occurrence at the cutoff depth is not part of
the witness, exactly as a spin at distance `2r` from `Y` is not in the open
neighbourhood `Y⁺`. The tests are all reference balls inside the witness
image, not only those meeting the visible region.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

open ImmersedConstraints FiniteSystem
open EmbeddedIsotopyUniqueness (restriction_mapState)

universe u v w

section Abstract

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {V W : Set P}

omit [ProperSpace E] [CompactSpace P] in
/-- **Reference balls lift into an embedded witness region.** The source map
is injective on the open region `W`, and each point of the image of `W` has a
neighbourhood covered by the image of a compact subset of `W`. Then every
ball inside the image of `W` is the image of an embedded section inside `W`. -/
theorem exists_ballSection (hWo : IsOpen W) (hW : InjOn s.map W)
    (hexh : ∀ x ∈ s.map '' W, ∃ K ⊆ W, IsCompact K ∧ s.map '' K ∈ 𝓝 x)
    {c : E} {ρ : ℝ} (hball : ball c ρ ⊆ s.map '' W) :
    ∃ β : BallSection s c ρ, β.patch ⊆ W := by
  let sec : ↥(ball c ρ) → P := fun x => (hball x.property).choose
  have hsecW : ∀ x, sec x ∈ W := fun x => (hball x.property).choose_spec.1
  have hsec : ∀ x, s.map (sec x) = x.val := fun x => (hball x.property).choose_spec.2
  have huniq : ∀ (x : ↥(ball c ρ)) (z : P), z ∈ W → s.map z = x.val → z = sec x :=
    fun x z hz hzx => hW hz (hsecW x) (hzx.trans (hsec x).symm)
  have hcont : Continuous sec := by
    rw [continuous_def]
    intro O hO
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨K, hKW, hK, hKn⟩ := hexh x.val (hball x.property)
    have hC : IsClosed (s.map '' (K \ O)) := ((hK.diff hO).image s.continuous_map).isClosed
    have hxC : x.val ∉ s.map '' (K \ O) := by
      rintro ⟨k, ⟨hkK, hkO⟩, hkx⟩
      apply hkO
      rw [huniq x k (hKW hkK) hkx]
      exact hx
    rw [mem_nhds_subtype]
    refine ⟨s.map '' K ∩ (s.map '' (K \ O))ᶜ,
      Filter.inter_mem hKn (hC.isOpen_compl.mem_nhds hxC), ?_⟩
    rintro x' ⟨⟨k, hkK, hkx⟩, hx'C⟩
    have hkO : k ∈ O := by
      by_contra hkO
      exact hx'C ⟨k, ⟨hkK, hkO⟩, hkx⟩
    change sec x' ∈ O
    rw [← huniq x' k (hKW hkK) hkx]
    exact hkO
  have hinj : Function.Injective sec := fun x y hxy =>
    Subtype.ext (by rw [← hsec x, ← hsec y, hxy])
  have hopen : IsOpenMap sec := by
    intro O hO
    have hval : IsOpen (Subtype.val '' O) := isOpen_ball.isOpenMap_subtype_val O hO
    have he : sec '' O = W ∩ s.map ⁻¹' (Subtype.val '' O) := by
      ext z
      constructor
      · rintro ⟨x, hxO, rfl⟩
        exact ⟨hsecW x, x, hxO, (hsec x).symm⟩
      · rintro ⟨hzW, x, hxO, hxz⟩
        exact ⟨x, hxO, (huniq x z hzW hxz.symm).symm⟩
    rw [he]
    exact hWo.inter (hval.preimage s.continuous_map)
  refine ⟨⟨sec, .of_continuous_injective_isOpenMap hcont hinj hopen, hsec⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hsecW x

variable {U : Set E} {dataR r : ℝ} (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
variable (hW : InjOn s.map W) (hb : Bornology.IsBounded (s.map '' W))

/-- **Source witnesses are domain witnesses.** If every reference ball inside
the image of `W` lifts to a section inside `W`, the physical relabelling of a
consistent source state on `W` passes every reference test of the image. -/
theorem toPhysical_isConsistentOn
    (hlift : ∀ c, ball c r ⊆ s.map '' W → ∃ β : BallSection s c r, β.patch ⊆ W)
    {σ : s.RegionState W} (hσ : IsConsistentOn s data W r hrR σ) :
    data.IsConsistentOn (s.map '' W) hb r hrR
      ((FiniteEmbeddedWitness.toPhysical s hW hb).mapState σ) := by
  intro i
  obtain ⟨β, hβ⟩ := hlift i.center i.reference_subset
  have h1 := hσ.reference_equation s data ⟨i.center, β, hβ, i.data_admitted⟩
  have h2 : β.toPhysical.mapState ((s.restriction hβ).mapState σ) =
      (H.restriction isBounded_ball hb
        (FiniteEmbeddedWitness.branch_ball_subset s β hβ)).mapState
          ((FiniteEmbeddedWitness.toPhysical s hW hb).mapState σ) := by
    apply QState.ext
    exact FiniteEmbeddedWitness.branch_readout s hW hb β hβ σ.val
  rw [h2, restriction_mapState] at h1
  exact h1

/-- **Domain witnesses are source witnesses.** No lifting is needed: every
source section inside `W` covers a reference ball inside the image. -/
theorem fromPhysical_isConsistentOn {σ : H.RegionState (s.map '' W) hb}
    (hσ : data.IsConsistentOn (s.map '' W) hb r hrR σ) :
    IsConsistentOn s data W r hrR
      ((FiniteEmbeddedWitness.fromPhysical s hW hb).mapState σ) := by
  apply (isConsistentOn_iff_reference_equations s data W hrR _).mpr
  intro q
  have h2 : q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState
        ((FiniteEmbeddedWitness.fromPhysical s hW hb).mapState σ)) =
      (H.restriction isBounded_ball hb
        (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset)).mapState
          ((FiniteEmbeddedWitness.toPhysical s hW hb).mapState
            ((FiniteEmbeddedWitness.fromPhysical s hW hb).mapState σ)) := by
    apply QState.ext
    exact FiniteEmbeddedWitness.branch_readout s hW hb q.branch q.patch_subset _
  rw [h2, FiniteEmbeddedWitness.toPhysical_fromPhysical, restriction_mapState]
  exact EmbeddedReferenceGate.reference_equation data hrR hb hσ q.center
    (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset) q.data_admitted

variable (hVW : V ⊆ W) (hbV : Bornology.IsBounded (s.map '' V))

/-- The visible marginal of a relabelled witness is the relabelled visible
marginal. -/
theorem toPhysical_restriction (σ : s.RegionState W) :
    (FiniteEmbeddedWitness.toPhysical s (hW.mono hVW) hbV).mapState
        ((s.restriction hVW).mapState σ) =
      (H.restriction hbV hb (image_mono hVW)).mapState
        ((FiniteEmbeddedWitness.toPhysical s hW hb).mapState σ) := by
  apply QState.ext
  exact FiniteEmbeddedWitness.nested_readout s hW hb hVW hbV σ.val

/-- **The information convex set of an embedded extension source, in
physical coordinates.** The relabelling of a visible source state lies in the
domain information convex set of the images. -/
theorem toPhysical_mem_informationConvexOn
    (hlift : ∀ c, ball c r ⊆ s.map '' W → ∃ β : BallSection s c r, β.patch ⊆ W)
    {ρ : s.RegionState V} (hρ : ρ ∈ informationConvexOn s data V W hVW r hrR) :
    (FiniteEmbeddedWitness.toPhysical s (hW.mono hVW) hbV).mapState ρ ∈
      data.informationConvexOn (s.map '' V) (s.map '' W) hbV hb (image_mono hVW) r hrR := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  apply (EmbeddedReferenceGate.mem_informationConvexOn_iff data hrR hb hbV
    (image_mono hVW) _).mpr
  refine ⟨(FiniteEmbeddedWitness.toPhysical s hW hb).mapState σ,
    toPhysical_isConsistentOn s data hrR hW hb hlift hσ, ?_⟩
  rw [← restriction_mapState]
  exact (toPhysical_restriction s hW hb hVW hbV σ).symm

/-- Conversely, every state of the domain information convex set is the
relabelling of a visible source state. -/
theorem exists_source_of_mem_informationConvexOn
    {τ : H.RegionState (s.map '' V) hbV}
    (hτ : τ ∈ data.informationConvexOn (s.map '' V) (s.map '' W) hbV hb
      (image_mono hVW) r hrR) :
    ∃ ρ ∈ informationConvexOn s data V W hVW r hrR,
      (FiniteEmbeddedWitness.toPhysical s (hW.mono hVW) hbV).mapState ρ = τ := by
  obtain ⟨σ, hσ, rfl⟩ := (EmbeddedReferenceGate.mem_informationConvexOn_iff data hrR hb hbV
    (image_mono hVW) _).mp hτ
  refine ⟨_, ⟨(FiniteEmbeddedWitness.fromPhysical s hW hb).mapState σ,
    fromPhysical_isConsistentOn s data hrR hW hb hσ, rfl⟩, ?_⟩
  refine (toPhysical_restriction s hW hb hVW hbV _).trans ?_
  rw [FiniteEmbeddedWitness.toPhysical_fromPhysical, restriction_mapState]

include hW in
/-- **Uniqueness passes from the physical image to the extension source.** -/
theorem informationConvexOn_subsingleton_of_physical
    (hlift : ∀ c, ball c r ⊆ s.map '' W → ∃ β : BallSection s c r, β.patch ⊆ W)
    (hphys : (data.informationConvexOn (s.map '' V) (s.map '' W) hbV hb
      (image_mono hVW) r hrR).Subsingleton) :
    (informationConvexOn s data V W hVW r hrR).Subsingleton := by
  intro ρ hρ ρ' hρ'
  have h := hphys (toPhysical_mem_informationConvexOn s data hrR hW hb hVW hbV hlift hρ)
    (toPhysical_mem_informationConvexOn s data hrR hW hb hVW hbV hlift hρ')
  apply QState.ext
  exact reindex_injective (FiniteEmbeddedWitness.basisEquiv s (hW.mono hVW) hbV)
    (congrArg QState.val h)

/-- The domain information convex set depends only on the two regions. -/
theorem domain_subsingleton_congr {Y Y' Z Z' : Set E} (hYY : Y = Y') (hZZ : Z = Z')
    (hY : Bornology.IsBounded Y) (hZ : Bornology.IsBounded Z) (hYZ : Y ⊆ Z)
    (hY' : Bornology.IsBounded Y') (hZ' : Bornology.IsBounded Z') (hYZ' : Y' ⊆ Z')
    (h : (data.informationConvexOn Y Z hY hZ hYZ r hrR).Subsingleton) :
    (data.informationConvexOn Y' Z' hY' hZ' hYZ' r hrR).Subsingleton := by
  subst hYY
  subst hZZ
  exact h

include hW in
/-- **Uniqueness on an embedded extension source.** The witness region `W`
is open, the source map is injective on it, and its image is exhausted by
images of compact subsets. If the domain information convex set of regions
`Y ⊆ Z` equal to the images of `V ⊆ W` has at most one state, so has the
source information convex set of `V` with witnesses on `W`. -/
theorem informationConvexOn_subsingleton_of_image (hWo : IsOpen W)
    (hexh : ∀ x ∈ s.map '' W, ∃ K ⊆ W, IsCompact K ∧ s.map '' K ∈ 𝓝 x)
    {Y Z : Set E} (hY : Bornology.IsBounded Y) (hZ : Bornology.IsBounded Z) (hYZ : Y ⊆ Z)
    (hVY : s.map '' V = Y) (hWZ : s.map '' W = Z)
    (hphys : (data.informationConvexOn Y Z hY hZ hYZ r hrR).Subsingleton) :
    (informationConvexOn s data V W hVW r hrR).Subsingleton := by
  have hb : Bornology.IsBounded (s.map '' W) := hWZ ▸ hZ
  have hbV : Bornology.IsBounded (s.map '' V) := hVY ▸ hY
  apply informationConvexOn_subsingleton_of_physical s data hrR hW hb hVW hbV
    (fun c hc => exists_ballSection s hWo hW hexh hc)
  exact domain_subsingleton_congr data hrR hVY.symm hWZ.symm hY hZ hYZ hbV hb
    (image_mono hVW) hphys

end Abstract

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.exists_ballSection,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.toPhysical_isConsistentOn,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.fromPhysical_isConsistentOn,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.toPhysical_mem_informationConvexOn,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.exists_source_of_mem_informationConvexOn,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.informationConvexOn_subsingleton_of_physical,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.informationConvexOn_subsingleton_of_image] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
