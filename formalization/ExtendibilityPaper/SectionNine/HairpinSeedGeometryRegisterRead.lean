import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterProtected

/-! The fixed proximal parent's marginal agrees exactly with its old
material marginal after the same retained endpoint is used in the store. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open FiniteSystem ImmersedConstraints DoubledReadoutRecovery Retraction Set CutFactors
universe u v w z z'
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (t : Source H P)
variable {X : Type z} [TopologicalSpace X] [CompactSpace X] (s : Source H X)
variable {Y : Type z'} [TopologicalSpace Y] [CompactSpace Y] {p : Source H Y}
variable (a : SourceEmbedding p t) (b : SourceEmbedding p s) (W : Set Y)
variable (route : X→P⊕E) (hinj : Function.Injective route) (physical : ∀ x,Sum.elim t.map id (route x)=s.map x)
variable {T : Set P} (emb : InjOn t.map T) (hb : Bornology.IsBounded (t.map '' T))
variable {O L I J : Finset H.Site} (sites : H.regionSites (t.map '' T) hb=L ∪ O) (hi : I⊆O)
variable (V : Finset t.Occurrence) (hd : Disjoint I J)
local notation "tag₀" => keptIndex t T
local notation "occ" => occurrence t s route physical
local notation "dst" => b.map '' W
local notation "src" => a.map '' W
local notation "reg" => region t s route physical dst
local notation "kf" => kept t emb hb sites V hi
local notation "zeds" => V \ t.regionSites T
local notation "st" => storeFactors t zeds hd
variable (hw : ∀ i : p.Occurrence,occurrence t s route physical (b.occurrenceMap i)=keptIndex t T (a.occurrenceMap i))

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

include hw in
theorem kept_channel (hr : reg⊆(st).leftSites) (hsub : t.regionSites src⊆(kf).leftSites)
    (cut : A ≃ Basis H.siteBasis I × B) (ζ : QState (Basis t.localBasis zeds × A))
    (τ : QState (Basis t.localBasis (kf).leftSites))
    (hc : (capOperation (Z:=Basis t.localBasis zeds) cut).mapState ζ=(QChannel.reindex (kf).leftCoordinates').mapState τ) :
    (b.fromTarget W).mapState (((QChannel.reindex (coordinates t s route hinj physical dst).symm).comp
      (leftPatch (st) cut hr)).mapState ζ)=(a.fromTarget W).mapState (restrictState (H:=t.localBasis) hsub τ) := by
  rw [QChannel.mapState_comp,leftPatch,QChannel.mapState_comp,QChannel.mapState_comp,hc]
  exact kept_patch t s a b W route hinj physical emb hb sites hi V hd hw hr hsub τ

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.kept_channel do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
