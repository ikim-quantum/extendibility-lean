import ExtendibilityPaper.SectionNine.BridgeChartedNonemptiness
import ExtendibilityPaper.SectionNine.ReversePhysicalGlobalSector

/-! The separate and joint bridge sectors against a global reference, with
no finite window. On every bounded window containing the full data buffer
of the endpoint they are the sectors of the coherent finite marginal. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints FiniteEmbeddedWitness
universe u

section Source
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source H X) (σ : GlobalState H.siteBasis)
  {U : Set E} (hU : Bornology.IsBounded U) {R r : ℝ}
local notation "globalData" => BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ
local notation "windowData" => BallDataOn.ofFiniteState (R:=R) hU (σ.state (H.regionSites U hU))

omit [ProperSpace E] in
/-- Compactness alone bounds the physical image of any source region. -/
theorem source_bounded_image (L : Set X) : Bornology.IsBounded (s.map '' L) :=
  (isCompact_range s.continuous_map).isBounded.subset (image_subset_range _ _)

omit [TopologicalSpace X] [CompactSpace X] in
/-- Coherence of the global marginals on a bounded window. -/
theorem window_marginal {D : Set E} (hD : Bornology.IsBounded D) (hDU : D⊆U) :
    (H.restriction hD hU hDU).mapState (σ.state (H.regionSites U hU))=σ.state (H.regionSites D hD) := by
  simpa only [AmbientSpinSystem.restriction,FiniteSystem.restrictState] using
    σ.consistent (H.regionSites_mono hD hU hDU)

/-- A tested ball admitted in the window has the same branch reference for
the window marginal and for the global state. -/
theorem window_reference_eq_global {c : E} (β : BallSection s c r) (hr : r≤R) (hc : ball c R⊆U) :
    β.reference windowData hr hc=β.reference globalData hr (subset_univ _) := by
  apply congrArg β.fromPhysical.mapState
  unfold BallDataOn.reference BallDataOn.regionReference BallDataOn.ofFiniteState BallDataOn.ofGlobalState
  exact congrArg (H.restriction isBounded_ball isBounded_ball (ball_subset_ball hr)).mapState
    (window_marginal σ hU isBounded_ball hc)

omit [ProperSpace E] [CompactSpace X] in
/-- A positive-radius section lifts its own center, so the buffer around the
source points of the witness region admits the whole tested data ball. This
uses the section, not the presence of any spin in its patch. -/
theorem query_ball_admitted {W : Set X} (buf : ∀ z∈W, ball (s.map z) R⊆U) (hr : 0<r)
    {c : E} (β : BallSection s c r) (sub : β.patch⊆W) : ball c R⊆U := by
  have h := buf _ (sub (mem_range_self (⟨c,mem_ball_self hr⟩ : ball c r)))
  rwa [β.right_inverse] at h

/-- With a data buffer around the witness region, the complete reference
families of the global state and of its window marginal have the same
consistent witnesses. -/
theorem isConsistentOn_window_iff_global {W : Set X} (buf : ∀ z∈W, ball (s.map z) R⊆U)
    (hr : 0<r) (hrR : r≤R) (η : s.RegionState W) :
    IsConsistentOn s windowData W r hrR η ↔ IsConsistentOn s globalData W r hrR η := by
  constructor
  · intro h q
    let q' : ReferenceQuery s U W R r :=
      ⟨q.center,q.branch,q.patch_subset,query_ball_admitted s buf hr q.branch q.patch_subset⟩
    exact (h q').trans (window_reference_eq_global s σ hU q.branch hrR q'.data_admitted)
  · intro h q
    let q' : ReferenceQuery s univ W R r := ⟨q.center,q.branch,q.patch_subset,subset_univ _⟩
    exact (h q').trans (window_reference_eq_global s σ hU q.branch hrR q.data_admitted).symm

theorem informationConvexOn_window_eq_global {V W : Set X} (hVW : V⊆W)
    (buf : ∀ z∈W, ball (s.map z) R⊆U) (hr : 0<r) (hrR : r≤R) :
    informationConvexOn s windowData V W hVW r hrR=informationConvexOn s globalData V W hVW r hrR := by
  ext ρ
  exact exists_congr fun η => and_congr_left fun _ => isConsistentOn_window_iff_global s σ hU buf hr hrR η

theorem fromPhysical_toPhysical {L : Set X} (hi : InjOn s.map L) (hb : Bornology.IsBounded (s.map '' L))
    (ρ : s.RegionState L) : (fromPhysical s hi hb).mapState ((toPhysical s hi hb).mapState ρ)=ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply (basisEquiv s hi hb).symm ρ.val

/-- The finite-window reference on an embedded source region is the global
marginal on its physical image. The equation is in physical coordinates,
so it does not depend on the window or on its containment proof. -/
theorem window_density_iff_global {L : Set X} (hi : InjOn s.map L) (hu : s.map '' L⊆U)
    (hb : Bornology.IsBounded (s.map '' L)) (ρ : s.RegionState L) :
    ρ=(toSource s hi hU hu).mapState (σ.state (H.regionSites U hU)) ↔
      (toPhysical s hi hb).mapState ρ=σ.state (H.regionSites (s.map '' L) hb) := by
  have ref : (toSource s hi hU hu).mapState (σ.state (H.regionSites U hU))=
      (fromPhysical s hi hb).mapState (σ.state (H.regionSites (s.map '' L) hb)) := by
    rw [toSource,QChannel.mapState_comp,window_marginal]
  rw [ref]
  constructor
  · intro h
    rw [h,toPhysical_fromPhysical]
  · intro h
    rw [←h,fromPhysical_toPhysical]
end Source

variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
  (p : Point b R) {a r : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R) (ends : Bool → Set N)
local notation "host" => workingSource H p a ha haR
local notation "K" => occurrence p a
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "VW" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "jointK" => (K (ends false) ∪ K (ends true))
local notation "JV" => union_subset (occurrence_visible p a (ends false)) (occurrence_visible p a (ends true))
local notation "global" => BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ

/-- The separate sector against the global reference. Every embedded branch
of the witness collar is tested with `ofGlobalState` on the whole space, and
each labeled half-collar carries the global marginal on its physical image. -/
def globalSeparateSector (emb : ∀ i, InjOn (host).map (K (ends i))) : Set ((host).RegionState V) :=
  {ρ | ρ∈informationConvexOn host global V W VW r hrR ∧
    ∀ i, (toPhysical host (emb i) (source_bounded_image host _)).mapState
        (((host).restriction (occurrence_visible p a (ends i))).mapState ρ)=
      σ.state (H.regionSites ((host).map '' K (ends i)) (source_bounded_image host _))}

/-- The joint sector against the global reference. -/
def globalJointSector (joint : InjOn (host).map jointK) : Set ((host).RegionState V) :=
  {ρ | ρ∈informationConvexOn host global V W VW r hrR ∧
    (toPhysical host joint (source_bounded_image host _)).mapState (((host).restriction JV).mapState ρ)=
      σ.state (H.regionSites ((host).map '' jointK) (source_bounded_image host _))}

def GlobalSeparateSectorNonempty : Prop :=
  ∃ emb : ∀ i, InjOn (host).map (K (ends i)), (globalSeparateSector σ p ha haR hr hrR ends emb).Nonempty

def GlobalJointSectorNonempty : Prop :=
  ∃ joint : InjOn (host).map jointK, (globalJointSector σ p ha haR hr hrR ends joint).Nonempty

variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (buf : p.HasDataBuffer U a)

include buf in
/-- On a buffered bounded window the separate sector of the window marginal
is the global separate sector. The window containments are arbitrary proofs. -/
theorem separateSector_window_eq_global (emb : ∀ i, InjOn (host).map (K (ends i)))
    (inside : ∀ i, (host).map '' K (ends i)⊆U) :
    separateSector hU (σ.state (H.regionSites U hU)) p ha haR hr hrR ends emb inside=
      globalSeparateSector σ p ha haR hr hrR ends emb := by
  ext ρ
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [informationConvexOn_window_eq_global host σ hU VW (fun z _ => buf z) hr hrR]
  · exact window_density_iff_global host σ hU (emb i) (inside i) _ _

include buf in
theorem jointSector_window_eq_global (joint : InjOn (host).map jointK) (window : (host).map '' jointK⊆U) :
    jointSector hU (σ.state (H.regionSites U hU)) p ha haR hr hrR ends joint window=
      globalJointSector σ p ha haR hr hrR ends joint := by
  ext ρ
  refine and_congr ?_ ?_
  · rw [informationConvexOn_window_eq_global host σ hU VW (fun z _ => buf z) hr hrR]
  · exact window_density_iff_global host σ hU joint window _ _

include buf in
/-- Change of window for separate-sector nonemptiness. The containment of
the labeled half-collars comes from the buffer and is not an assumption. -/
theorem separateSectorNonempty_window_iff_global :
    SeparateSectorNonempty hU (σ.state (H.regionSites U hU)) p ha haR hr hrR ends ↔
      GlobalSeparateSectorNonempty σ p ha haR hr hrR ends := by
  constructor
  · rintro ⟨emb,inside,state⟩
    exact ⟨emb,separateSector_window_eq_global σ p ha haR hr hrR ends hU buf emb inside ▸ state⟩
  · rintro ⟨emb,state⟩
    have inside (i : Bool) : (host).map '' K (ends i)⊆U := (image_subset_range _ _).trans buf.range_subset
    exact ⟨emb,inside,(separateSector_window_eq_global σ p ha haR hr hrR ends hU buf emb inside).symm ▸ state⟩

include buf in
theorem jointSectorNonempty_window_iff_global :
    JointSectorNonempty hU (σ.state (H.regionSites U hU)) p ha haR hr hrR ends ↔
      GlobalJointSectorNonempty σ p ha haR hr hrR ends := by
  constructor
  · rintro ⟨joint,window,state⟩
    exact ⟨joint,jointSector_window_eq_global σ p ha haR hr hrR ends hU buf joint window ▸ state⟩
  · rintro ⟨joint,state⟩
    have window : (host).map '' jointK⊆U := (image_subset_range _ _).trans buf.range_subset
    exact ⟨joint,window,(jointSector_window_eq_global σ p ha haR hr hrR ends hU buf joint window).symm ▸ state⟩

include buf in
/-- Two buffered bounded windows have the same separate-sector nonemptiness. -/
theorem separateSectorNonempty_change_window {U' : Set (Ambient d)} (hU' : Bornology.IsBounded U')
    (buf' : p.HasDataBuffer U' a) :
    SeparateSectorNonempty hU (σ.state (H.regionSites U hU)) p ha haR hr hrR ends ↔
      SeparateSectorNonempty hU' (σ.state (H.regionSites U' hU')) p ha haR hr hrR ends :=
  (separateSectorNonempty_window_iff_global σ p ha haR hr hrR ends hU buf).trans
    (separateSectorNonempty_window_iff_global σ p ha haR hr hrR ends hU' buf').symm

include buf in
theorem jointSectorNonempty_change_window {U' : Set (Ambient d)} (hU' : Bornology.IsBounded U')
    (buf' : p.HasDataBuffer U' a) :
    JointSectorNonempty hU (σ.state (H.regionSites U hU)) p ha haR hr hrR ends ↔
      JointSectorNonempty hU' (σ.state (H.regionSites U' hU')) p ha haR hr hrR ends :=
  (jointSectorNonempty_window_iff_global σ p ha haR hr hrR ends hU buf).trans
    (jointSectorNonempty_window_iff_global σ p ha haR hr hrR ends hU' buf').symm

end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.isConsistentOn_window_iff_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.window_density_iff_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.globalSeparateSector,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.globalJointSector,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.separateSector_window_eq_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.jointSector_window_eq_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.separateSectorNonempty_window_iff_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.jointSectorNonempty_window_iff_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.separateSectorNonempty_change_window,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.jointSectorNonempty_change_window] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
