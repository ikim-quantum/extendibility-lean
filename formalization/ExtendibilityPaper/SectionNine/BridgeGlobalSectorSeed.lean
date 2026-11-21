import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedRestriction

/-! The global joint sector of a bridge placed in a host source. The
placement is geometric: a map of the completed bridge into the host that is
continuous and injective on the witness collar, preserves the physical
positions there, and sends the two labeled half-collars into a marked
physically embedded set of the host. A host state with the global marginal
on the marked image then restricts to the global joint sector. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints FiniteEmbeddedWitness
open GlobalSeed
universe u z
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {Q : Type z} [TopologicalSpace Q]

/-- Placement of a bridge and its witness collar in a host source `t`.
Only the witness collar of width `2*r` is constrained; the rest of the
working collar may leave the host. The physical map of the host is not
assumed injective except on `rings`, which is a separate hypothesis. -/
structure SeedGeometry (p : Point b R) (a r : ℝ) (ends : Bool → Set N) (t : Source H Q) (rings : Set Q) where
  map : Completion b a → Q
  continuousOn : ContinuousOn map (witnessRegion b a (2*r))
  injOn : InjOn map (witnessRegion b a (2*r))
  physical : ∀ z∈witnessRegion b a (2*r), t.map (map z)=p.completedMap a z
  labels : ∀ i, map '' occurrence p a (ends i)⊆rings

/-- Where the completed bridge is physically embedded on its witness
collar, injectivity of the placement follows from the positions. -/
def SeedGeometry.ofEmbedded {p : Point b R} {a r : ℝ} {ends : Bool → Set N} {t : Source H Q} {rings : Set Q}
    (f : Completion b a → Q) (cont : ContinuousOn f (witnessRegion b a (2*r)))
    (emb : InjOn (p.completedMap a) (witnessRegion b a (2*r)))
    (physical : ∀ z∈witnessRegion b a (2*r), t.map (f z)=p.completedMap a z)
    (labels : ∀ i, f '' occurrence p a (ends i)⊆rings) : SeedGeometry p a r ends t rings where
  map := f
  continuousOn := cont
  injOn x hx y hy eq := emb hx hy ((physical x hx).symm.trans ((congrArg t.map eq).trans (physical y hy)))
  physical := physical
  labels := labels

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] [CompactSpace Q]
  {p : Point b R} {a r : ℝ} {ends : Bool → Set N} {t : Source H Q} {rings : Set Q}
  (G : SeedGeometry p a r ends t rings) (σ : GlobalState H.siteBasis)
  (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R)
local notation "host" => workingSource H p a ha haR
local notation "K" => occurrence p a
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "VW" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "jointK" => (K (ends false) ∪ K (ends true))
local notation "JV" => union_subset (occurrence_visible p a (ends false)) (occurrence_visible p a (ends true))

omit [CompactSpace M] [T2Space M] [CompactSpace Q] in
open Classical in
/-- Placement from a continuous section of the host over a physical set
containing the witness collar, for a bridge physically embedded on that
collar. This is the form supplied by a lift of physical points to host
occurrences: all hypotheses concern physical positions. -/
def SeedGeometry.ofSection
    (P : Set (Ambient d)) (j : P → Q) (cont : Continuous j) (sec : ∀ y, t.map (j y)=y.val) (q₀ : Q)
    (inside : ∀ z∈witnessRegion b a (2*r), p.completedMap a z∈P)
    (emb : InjOn (p.completedMap a) (witnessRegion b a (2*r)))
    (labels : ∀ i, ∀ z∈occurrence p a (ends i), ∀ h : p.completedMap a z∈P, j ⟨_,h⟩∈rings) :
    SeedGeometry p a r ends t rings :=
  SeedGeometry.ofEmbedded (fun z => if h : p.completedMap a z∈P then j ⟨_,h⟩ else q₀)
    (by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have eq : (witnessRegion b a (2*r)).domRestrict (fun z => if h : p.completedMap a z∈P then j ⟨_,h⟩ else q₀)=
          j ∘ fun z : witnessRegion b a (2*r) => ⟨p.completedMap a z.val,inside z.val z.property⟩ := by
        funext z
        have h := inside z.val z.property
        simp only [Set.domRestrict,Function.comp_apply,h,↓reduceDIte]
      rw [eq]
      exact cont.comp (((p.continuous_completedMap a).comp continuous_subtype_val).subtype_mk _))
    emb
    (fun z hz => by
      have h := inside z hz
      simp only [h,↓reduceDIte]
      exact sec _)
    (by
      rintro i _ ⟨z,hz,rfl⟩
      have h := inside z (visibleRegion_subset_witnessRegion b a
        (mul_pos (by norm_num : (0:ℝ)<2) hr) (occurrence_visible p a (ends i) hz))
      simp only [h,↓reduceDIte]
      exact labels i z hz h)

namespace SeedGeometry

/-- The placement as an inclusion of the witness region of the working
source, with equal physical site maps. -/
def inclusion : LocalInclusion host t W := ⟨G.map,G.continuousOn,G.injOn,G.physical⟩

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] [CompactSpace Q] in
/-- Both labeled half-collars lie in the marked set of the host. -/
theorem marked : G.map '' jointK⊆rings := by
  rw [image_union]
  exact union_subset (G.labels false) (G.labels true)

include G hr in
omit [CompactSpace Q] in
/-- The joint half-collars are physically embedded, by the marked set. -/
theorem joint_injOn (ringsInj : InjOn t.map rings) : InjOn (host).map jointK :=
  (G.inclusion ha haR).source_injOn (Subset.trans JV VW) (ringsInj.mono G.marked)

/-- The one host statement used: on the image of the visible bridge, with
witness the image of the witness collar, a state consistent with the
global references whose marginal on the marked image is the global one.
The data radius `R₀` of the host is unrelated to that of the bridge. -/
def HostVacuum (ringsInj : InjOn t.map rings) (R₀ : ℝ) (hr₀ : r≤R₀) : Prop :=
  ∃ τ : t.RegionState (G.map '' V),
    τ∈informationConvexOn t (BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R₀) σ)
      (G.map '' V) (G.map '' W) (image_mono VW) r hr₀ ∧
    (toPhysical t (ringsInj.mono G.marked) (source_bounded_image t _)).mapState
        ((t.restriction (image_mono JV)).mapState τ)=
      σ.state (H.regionSites (t.map '' (G.map '' jointK)) (source_bounded_image t _))

/-- The model seed: the placement and the host statement give a state in
the global joint sector of the bridge. -/
theorem joint_nonempty (ringsInj : InjOn t.map rings) {R₀ : ℝ} (hr₀ : r≤R₀)
    (vacuum : G.HostVacuum σ hr ringsInj R₀ hr₀) :
    GlobalJointSectorNonempty σ p ha haR hr hrR ends := by
  obtain ⟨τ,hτ,vac⟩ := vacuum
  rw [informationConvexOn_ofGlobalState_radius t σ hr₀ hrR] at hτ
  obtain ⟨convex,density⟩ := (G.inclusion ha haR).pull_seed
    (BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ) σ JV VW hrR (ringsInj.mono G.marked)
    (source_bounded_image t _) (source_bounded_image host _) τ hτ vac
  exact ⟨G.joint_injOn ha haR hr ringsInj,_,convex,density⟩

end SeedGeometry

omit [NeZero d] [CompactSpace Q] in
private theorem physical_marginal_iff {E X : Type*} [MetricSpace E] [ProperSpace E] {A : AmbientSpinSystem E}
    [TopologicalSpace X] [CompactSpace X] (s : Source A X) (g : GlobalState A.siteBasis) {L : Set X}
    (hi : InjOn s.map L) (hb : Bornology.IsBounded (s.map '' L)) (ρ : s.RegionState L) :
    (toPhysical s hi hb).mapState ρ=g.state (A.regionSites (s.map '' L) hb) ↔
      ρ=HairpinSeedGeometry.embeddedReference s g hi := by
  constructor
  · intro h
    have back := congrArg (fromPhysical s hi hb).mapState h
    rwa [fromPhysical_toPhysical] at back
  · intro h
    rw [h]
    exact toPhysical_fromPhysical s hi hb _

/-- A state of the global joint sector lies in the global separate sector:
each labeled half-collar carries the partial trace of the joint marginal. -/
theorem globalJointSector_subset_separate (joint : InjOn (host).map jointK) :
    globalJointSector σ p ha haR hr hrR ends joint⊆globalSeparateSector σ p ha haR hr hrR ends
      (fun i => joint.mono (by cases i; exact subset_union_left; exact subset_union_right)) := by
  rintro ρ ⟨convex,density⟩
  refine ⟨convex,fun i => ?_⟩
  have sub : K (ends i)⊆jointK := by cases i; exact subset_union_left; exact subset_union_right
  have ref := (physical_marginal_iff host σ joint _ _).mp density
  apply (physical_marginal_iff host σ (joint.mono sub) _ _).mpr
  have step := ((host).restriction_trans sub JV ρ).symm
  rw [ref] at step
  exact step.trans (HairpinSeedGeometry.reference_subset host σ joint sub)

/-- The global joint sector lies in the global separate sector. -/
theorem GlobalJointSectorNonempty.separate (seed : GlobalJointSectorNonempty σ p ha haR hr hrR ends) :
    GlobalSeparateSectorNonempty σ p ha haR hr hrR ends := by
  obtain ⟨joint,ρ,hρ⟩ := seed
  exact ⟨_,ρ,globalJointSector_subset_separate σ ha haR hr hrR joint hρ⟩

end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.SeedGeometry.joint_injOn,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.SeedGeometry.HostVacuum,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.SeedGeometry.joint_nonempty,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.globalJointSector_subset_separate,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.GlobalJointSectorNonempty.separate] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
