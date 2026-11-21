import ExtendibilityPaper.Quantum.ImmersedSourcePullback
import ExtendibilityPaper.Quantum.ImmersedSourceSections
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryEmbeddedReference

/-! Restriction of a host state to a source that is included only on its
witness region. The inclusion is continuous and injective on the witness
and preserves physical positions there; it is arbitrary elsewhere, and
neither physical map is injective. Every reference query on the witness
lifts to a host query with the same center and the same admission, and
the global marginal on an embedded marked set is carried to itself. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.GlobalSeed
open ImmersedConstraints FiniteSystem FiniteEmbeddedWitness HairpinSeedGeometry
universe u v w z
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type z} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q}

section Query
variable [ProperSpace E] {U : Set E} {R r : ℝ} (e : SourceEmbedding s t) (data : BallDataOn H U R)

/-- The host query of a source query whose branch lies where the inclusion
is continuous. Its center and its data-ball admission are unchanged. -/
def liftQuery {V : Set P} (cont : ContinuousOn e.map V) (q : ReferenceQuery s U V R r) :
    ReferenceQuery t U (e.map '' V) R r where
  center := q.center
  branch := BallSection.ofContinuousSection t q.center r (e.map ∘ q.branch.section)
    (cont.comp_continuous q.branch.continuous_section fun x => q.patch_subset (mem_range_self x))
    (fun x => (e.physical _).trans (q.branch.right_inverse x))
  patch_subset := by
    rintro _ ⟨x,rfl⟩
    exact mem_image_of_mem _ (q.patch_subset (mem_range_self x))
  data_admitted := q.data_admitted

omit [CompactSpace P] [CompactSpace Q] [ProperSpace E] in
theorem liftQuery_patch {V : Set P} (cont : ContinuousOn e.map V) (q : ReferenceQuery s U V R r) :
    (liftQuery e cont q).branch.patch=e.map '' q.branch.patch := range_comp e.map q.branch.section

/-- Consistency of a host state passes to the included source. Continuity
of the inclusion is used only on the tested region. -/
theorem pullback_isConsistent_of_continuousOn {V : Set P} {W : Set Q} (hVW : e.map '' V⊆W)
    (cont : ContinuousOn e.map V) (hr : r≤R) (ρ : t.RegionState W)
    (hρ : IsConsistentOn t data W r hr ρ) :
    IsConsistentOn s data V r hr ((e.pullback hVW).mapState ρ) := by
  apply (isConsistentOn_iff_reference_equations s data V hr _).mpr
  intro q
  let q' := liftQuery e cont q
  have hh := (IsConsistentOn.restrict t data hρ hVW).reference_equation t data q'
  have rd := e.section_readout_toTarget_state q.branch q'.branch (liftQuery_patch e cont q)
    q.patch_subset q'.patch_subset ((e.pullback hVW).mapState ρ)
  rw [SourceEmbedding.pullback,QChannel.mapState_comp,e.toTarget_fromTarget_state] at rd
  exact rd.symm.trans hh

/-- A visible host state restricts with its actual outer witness. -/
theorem pullback_mem_informationConvexOn_of_continuousOn {V W : Set P} {X Y : Set Q}
    (hVW : V⊆W) (hXY : X⊆Y) (hVX : e.map '' V⊆X) (hWY : e.map '' W⊆Y)
    (cont : ContinuousOn e.map W) (hr : r≤R)
    (ρ : t.RegionState X) (hρ : ρ∈informationConvexOn t data X Y hXY r hr) :
    (e.pullback hVX).mapState ρ∈informationConvexOn s data V W hVW r hr := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  refine ⟨(e.pullback hWY).mapState σ,pullback_isConsistent_of_continuousOn e data hWY cont hr σ hσ,?_⟩
  apply QState.ext
  exact (e.restriction_pullback hVW hWY σ.val).trans (e.pullback_restriction hVX hXY σ.val).symm
end Query

/-- An inclusion of the witness region of one source in another source.
Outside the region nothing is required of the map. -/
structure LocalInclusion (s : Source H P) (t : Source H Q) (W : Set P) where
  map : P → Q
  continuousOn : ContinuousOn map W
  injOn : InjOn map W
  physical : ∀ x∈W, t.map (map x)=s.map x

omit [CompactSpace P] [CompactSpace Q] in
/-- A map that preserves positions is injective wherever the included
source is physically embedded. -/
def LocalInclusion.ofEmbedded {W : Set P} (f : P → Q) (cont : ContinuousOn f W)
    (emb : InjOn s.map W) (physical : ∀ x∈W, t.map (f x)=s.map x) : LocalInclusion s t W where
  map := f
  continuousOn := cont
  injOn x hx y hy eq := emb hx hy ((physical x hx).symm.trans ((congrArg t.map eq).trans (physical y hy)))
  physical := physical

/-- Host and included source side by side; the second summand only stores
the source points outside the witness region. -/
def sumSource (t : Source H Q) (s : Source H P) : Source H (Q ⊕ P) where
  map := Sum.elim t.map s.map
  continuous_map := t.continuous_map.sumElim s.continuous_map
  locally_injective := by
    rintro (x|x)
    · obtain ⟨O,ho,hx,hi⟩ := t.locally_injective x
      refine ⟨Sum.inl '' O,isOpenMap_inl _ ho,mem_image_of_mem _ hx,?_⟩
      rintro _ ⟨y,hy,rfl⟩ _ ⟨y',hy',rfl⟩ eq
      exact congrArg Sum.inl (hi hy hy' eq)
    · obtain ⟨O,ho,hx,hi⟩ := s.locally_injective x
      refine ⟨Sum.inr '' O,isOpenMap_inr _ ho,mem_image_of_mem _ hx,?_⟩
      rintro _ ⟨y,hy,rfl⟩ _ ⟨y',hy',rfl⟩ eq
      exact congrArg Sum.inr (hi hy hy' eq)

def hostEmbedding (t : Source H Q) (s : Source H P) : SourceEmbedding t (sumSource t s) :=
  ⟨Sum.inl,Sum.inl_injective,fun _ => rfl⟩

namespace LocalInclusion
variable {W : Set P} (ι : LocalInclusion s t W)

open Classical in
/-- The inclusion made globally injective by leaving the other points in
their own summand. It is continuous only on the witness region. -/
def graft : SourceEmbedding s (sumSource t s) where
  map x := if x∈W then Sum.inl (ι.map x) else Sum.inr x
  injective x y eq := by
    by_cases hx : x∈W <;> by_cases hy : y∈W <;> simp only [hx,hy,↓reduceIte] at eq
    · exact ι.injOn hx hy (Sum.inl_injective eq)
    · exact absurd eq Sum.inl_ne_inr
    · exact absurd eq Sum.inr_ne_inl
    · exact Sum.inr_injective eq
  physical x := by
    by_cases hx : x∈W
    · simp only [hx,↓reduceIte]
      exact ι.physical x hx
    · simp only [hx,↓reduceIte]
      rfl

omit [CompactSpace P] [CompactSpace Q] in
theorem graft_apply {x : P} (hx : x∈W) : ι.graft.map x=Sum.inl (ι.map x) := by
  simp only [graft,hx,↓reduceIte]

omit [CompactSpace P] [CompactSpace Q] in
theorem graft_image {V : Set P} (hV : V⊆W) : ι.graft.map '' V=Sum.inl '' (ι.map '' V) := by
  rw [image_image]
  exact image_congr fun x hx => ι.graft_apply (hV hx)

omit [CompactSpace P] [CompactSpace Q] in
theorem graft_continuousOn : ContinuousOn ι.graft.map W :=
  (continuous_inl.comp_continuousOn ι.continuousOn).congr fun _ hx => ι.graft_apply hx

omit [CompactSpace P] [CompactSpace Q] in
/-- Physical injectivity of a marked image gives it for the marked set. -/
theorem source_injOn {K : Set P} (hK : K⊆W) (ht : InjOn t.map (ι.map '' K)) : InjOn s.map K := by
  intro x hx y hy eq
  apply ι.injOn (hK hx) (hK hy)
  exact ht (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    ((ι.physical x (hK hx)).trans (eq.trans (ι.physical y (hK hy)).symm))

/-- The finite material restriction: the host state on the image region in
the occurrence coordinates of the included source. It is defined before
any state or reference data. -/
def pull {V : Set P} (hV : V⊆W) : QChannel (t.RegionBasis (ι.map '' V)) (s.RegionBasis V) :=
  (ι.graft.pullback (ι.graft_image hV).subset).comp ((hostEmbedding t s).toTarget (ι.map '' V))

/-- Restriction commutes with the literal partial traces on both sides. -/
theorem restriction_pull {K V : Set P} (hKV : K⊆V) (hV : V⊆W) (τ : t.RegionState (ι.map '' V)) :
    (s.restriction hKV).mapState ((ι.pull hV).mapState τ)=
      (ι.pull (hKV.trans hV)).mapState ((t.restriction (image_mono hKV)).mapState τ) := by
  let j := hostEmbedding t s
  let e := ι.graft
  have sub : e.map '' K⊆Sum.inl '' (ι.map '' V) :=
    (image_mono hKV).trans (ι.graft_image hV).subset
  have first : (s.restriction hKV).mapState ((ι.pull hV).mapState τ)=
      (e.pullback sub).mapState ((j.toTarget (ι.map '' V)).mapState τ) :=
    QState.ext (e.restriction_pullback hKV (ι.graft_image hV).subset _)
  have second : (e.pullback sub).mapState ((j.toTarget (ι.map '' V)).mapState τ)=
      (e.pullback (ι.graft_image (hKV.trans hV)).subset).mapState
        (((sumSource t s).restriction (image_mono (image_mono hKV))).mapState
          ((j.toTarget (ι.map '' V)).mapState τ)) :=
    (QState.ext (e.pullback_restriction (ι.graft_image (hKV.trans hV)).subset
      (image_mono (image_mono hKV)) _)).symm
  rw [first,second,j.restriction_toTarget_state (image_mono hKV) τ]
  rfl

variable [ProperSpace E]

/-- Local consistency survives the restriction: a host state with a
consistent witness on the image of the witness region restricts to a state
with a consistent witness on the witness region, for the same data. -/
theorem pull_mem_informationConvexOn {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
    {V : Set P} (hV : V⊆W) (hr : r≤R) (τ : t.RegionState (ι.map '' V))
    (hτ : τ∈informationConvexOn t data (ι.map '' V) (ι.map '' W) (image_mono hV) r hr) :
    (ι.pull hV).mapState τ∈informationConvexOn s data V W hV r hr := by
  let j := hostEmbedding t s
  have up := (j.informationConvexOn_toTarget_iff IsOpenEmbedding.inl.isEmbedding data
    (ι.map '' V) (ι.map '' W) (image_mono hV) hr τ).mp hτ
  have down := pullback_mem_informationConvexOn_of_continuousOn ι.graft data hV
    (image_mono (image_mono hV)) (ι.graft_image hV).subset (ι.graft_image Subset.rfl).subset
    ι.graft_continuousOn hr _ up
  rwa [←QChannel.mapState_comp] at down

/-- The joint density survives the restriction: the global marginal on a
physically embedded marked set of the host is carried to the global
marginal on the same physical set, in the source's own coordinates. -/
theorem pull_embeddedReference (g : GlobalState H.siteBasis) {K : Set P} (hK : K⊆W)
    (ht : InjOn t.map (ι.map '' K)) :
    (ι.pull hK).mapState (embeddedReference t g ht)=embeddedReference s g (ι.source_injOn hK ht) := by
  let j := hostEmbedding t s
  let e := ι.graft
  have hj : InjOn (sumSource t s).map (j.map '' (ι.map '' K)) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg Sum.inl (ht hx hy eq)
  have he : InjOn (sumSource t s).map (e.map '' K) := hj.mono (ι.graft_image hK).subset
  have up : (j.toTarget (ι.map '' K)).mapState (embeddedReference t g ht)=
      embeddedReference (sumSource t s) g hj := by
    rw [←reference_embedded_parent t g (sumSource t s) j (ι.map '' K) hj,j.toTarget_fromTarget_state]
  rw [pull,QChannel.mapState_comp,up,SourceEmbedding.pullback,QChannel.mapState_comp,
    reference_subset (sumSource t s) g hj (ι.graft_image hK).subset]
  exact reference_embedded_parent s g (sumSource t s) e K he

/-- A host state in the information convex of the image witness whose
marked marginal is the global one restricts to such a state of the source.
The marked equation is in physical coordinates on both sides. -/
theorem pull_seed {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (g : GlobalState H.siteBasis)
    {K V : Set P} (hKV : K⊆V) (hV : V⊆W) (hr : r≤R) (ht : InjOn t.map (ι.map '' K))
    (hbt : Bornology.IsBounded (t.map '' (ι.map '' K))) (hbs : Bornology.IsBounded (s.map '' K))
    (τ : t.RegionState (ι.map '' V))
    (hτ : τ∈informationConvexOn t data (ι.map '' V) (ι.map '' W) (image_mono hV) r hr)
    (vac : (toPhysical t ht hbt).mapState ((t.restriction (image_mono hKV)).mapState τ)=
      g.state (H.regionSites (t.map '' (ι.map '' K)) hbt)) :
    (ι.pull hV).mapState τ∈informationConvexOn s data V W hV r hr ∧
      (toPhysical s (ι.source_injOn (hKV.trans hV) ht) hbs).mapState
          ((s.restriction hKV).mapState ((ι.pull hV).mapState τ))=
        g.state (H.regionSites (s.map '' K) hbs) := by
  refine ⟨ι.pull_mem_informationConvexOn data hV hr τ hτ,?_⟩
  have ref : (t.restriction (image_mono hKV)).mapState τ=embeddedReference t g ht := by
    have h := congrArg (fromPhysical t ht hbt).mapState vac
    have back : (fromPhysical t ht hbt).mapState ((toPhysical t ht hbt).mapState
        ((t.restriction (image_mono hKV)).mapState τ))=(t.restriction (image_mono hKV)).mapState τ :=
      QState.ext (reindex_inverse_apply (basisEquiv t ht hbt).symm _)
    rw [back] at h
    exact h
  rw [ι.restriction_pull hKV hV,ref,ι.pull_embeddedReference g (hKV.trans hV) ht]
  exact toPhysical_fromPhysical s _ hbs _

end LocalInclusion

section Radius
variable [ProperSpace E] (s) (σ : GlobalState H.siteBasis) {R R' r : ℝ}

omit [TopologicalSpace P] [CompactSpace P] in
/-- The reference of a global state on a tested ball is its marginal there,
whatever the data radius. -/
theorem ofGlobalState_reference {U : Set E} (hr : r≤R) (c : E) (hc : ball c R⊆U) :
    (BallDataOn.ofGlobalState (U:=U) (R:=R) σ).reference r hr c hc=
      σ.state (H.regionSites (ball c r) isBounded_ball) := by
  unfold BallDataOn.reference BallDataOn.regionReference BallDataOn.ofGlobalState
  simpa only [AmbientSpinSystem.restriction,FiniteSystem.restrictState] using
    σ.consistent (H.regionSites_mono isBounded_ball isBounded_ball (ball_subset_ball hr))

/-- On the whole space the reference family of a global state does not
depend on the data radius. -/
theorem isConsistentOn_ofGlobalState_radius (hr : r≤R) (hr' : r≤R') {W : Set P} (η : s.RegionState W)
    (h : IsConsistentOn s (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ) W r hr η) :
    IsConsistentOn s (BallDataOn.ofGlobalState (U:=univ) (R:=R') σ) W r hr' η := by
  intro q
  let q' : ReferenceQuery s univ W R r := ⟨q.center,q.branch,q.patch_subset,subset_univ _⟩
  refine (h q').trans ?_
  change q.branch.fromPhysical.mapState _=q.branch.fromPhysical.mapState _
  rw [ofGlobalState_reference,ofGlobalState_reference]

theorem informationConvexOn_ofGlobalState_radius (hr : r≤R) (hr' : r≤R') {V W : Set P} (hVW : V⊆W) :
    informationConvexOn s (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ) V W hVW r hr=
      informationConvexOn s (BallDataOn.ofGlobalState (U:=univ) (R:=R') σ) V W hVW r hr' := by
  ext ρ
  exact exists_congr fun η => and_congr_left fun _ =>
    ⟨isConsistentOn_ofGlobalState_radius s σ hr hr' η,isConsistentOn_ofGlobalState_radius s σ hr' hr η⟩
end Radius

end ExtendibilityPaper.SectionNine.GlobalSeed

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GlobalSeed.liftQuery,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.pullback_isConsistent_of_continuousOn,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.pullback_mem_informationConvexOn_of_continuousOn,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.LocalInclusion.pull,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.LocalInclusion.restriction_pull,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.LocalInclusion.pull_mem_informationConvexOn,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.LocalInclusion.pull_embeddedReference,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.LocalInclusion.pull_seed,
      ``ExtendibilityPaper.SectionNine.GlobalSeed.informationConvexOn_ofGlobalState_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
