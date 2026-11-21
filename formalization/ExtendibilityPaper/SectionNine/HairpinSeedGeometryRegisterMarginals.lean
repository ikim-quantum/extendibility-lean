import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterIdentities

/-! The finite marginal on a routed register agrees with restriction before
the change of coordinates, including a subsequent change to material
coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open FiniteSystem ImmersedConstraints DoubledReadoutRecovery Retraction Set
universe u v w z
section Finite
variable {Ω Λ : Type*} [DecidableEq Ω] [DecidableEq Λ] (K : Λ → Type*)
variable [∀ j,Fintype (K j)] [∀ j,DecidableEq (K j)]
variable (f : Ω → Λ) (hf : Function.Injective f)
variable {S A : Finset Ω} {U Y : Finset Λ}

def namedImage (e : S.image f=U) : Basis (fun i => K (f i)) S ≃ Basis K U :=
  (imageBasisEquiv K f hf S).trans (DoubledReadoutRecovery.basisCast e)

theorem restricted_image (h : A⊆S) (h' : Y⊆U) (eq : S.image f=U) (eq' : A.image f=Y)
    (ρ : QState (Basis (fun i => K (f i)) S)) :
    restrictState h' ((QChannel.reindex (namedImage K f hf eq)).mapState ρ)=
      (QChannel.reindex (namedImage K f hf eq')).mapState (restrictState (H:=fun i => K (f i)) h ρ) := by
  subst Y U
  exact restrictState_image_relabel f hf h ρ

end Finite

theorem compose_state {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (e : A ≃ B) (f : B ≃ C) (ρ : QState A) :
    (QChannel.reindex f).mapState ((QChannel.reindex e).mapState ρ)=(QChannel.reindex (e.trans f)).mapState ρ := by
  apply QState.ext
  ext i j
  rfl

theorem exchange {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (e : A ≃ B) (f : B ≃ C) (g : A ≃ C)
    (eq : e.symm.trans g=f) (ρ : QState A) :
    (QChannel.reindex f.symm).mapState ((QChannel.reindex g).mapState ρ)=(QChannel.reindex e).mapState ρ := by
  rw [compose_state,←eq]
  congr 2
  apply Equiv.ext
  intro a
  simp

variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (t : Source H P)
variable {X : Type z} [TopologicalSpace X] [CompactSpace X] (s : Source H X)
variable (route : X→P⊕E) (hinj : Function.Injective route) (physical : ∀ x,Sum.elim t.map id (route x)=s.map x)
variable (Z : Finset t.Occurrence) {I L : Finset H.Site} (hd : Disjoint I L) (g : GlobalState H.siteBasis)
variable {Y : Set X} (he : InjOn s.map Y) (hb : Bornology.IsBounded (s.map '' Y))
local notation "occ" => occurrence t s route physical
local notation "fin" => H.regionSites (s.map '' Y) hb
local notation "reg" => region t s route physical Y
local notation "im" => physicalIndex t
local notation "store₀" => storeFactors t Z hd

variable (hw : ∀ i∈s.regionSites Y,occurrence t s route physical i=physicalIndex t i.val.1)
include he hw in
theorem physical_region : (fin).image im=reg := by
  ext j
  constructor
  · rintro hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    let k := (FiniteEmbeddedWitness.occurrenceEquiv s he hb).symm ⟨a,ha⟩
    exact Finset.mem_image.mpr ⟨k.val,k.property,hw k.val k.property⟩
  · rintro hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨_,(FiniteEmbeddedWitness.occurrenceEquiv s he hb ⟨a,ha⟩).property,(hw a ha).symm⟩

local notation "small" => namedImage (localBasis t) im (physical_injective t) (physical_region t s route physical he hb hw)

theorem physical_patch_coordinates :
    (coordinates t s route hinj physical Y).symm=(small).symm.trans (FiniteEmbeddedWitness.basisEquiv s he hb).symm := by
  apply Equiv.ext
  intro ψ
  funext i
  refine Eq.trans ?_ (FiniteEmbeddedWitness.basisEquiv_symm_apply s he hb ((small).symm ψ) i).symm
  change ψ ⟨occ i.val,_⟩=ψ ⟨im i.val.val.1,_⟩
  exact eq_of_heq (congr_arg_heq ψ (Subtype.ext (hw i.val i.property)))

include hw in
theorem physical_patch (hr : reg⊆(store₀).rightSites) :
    (QChannel.reindex (coordinates t s route hinj physical Y).symm).mapState
      (restrictState hr ((QChannel.reindex (store₀).rightCoordinates'.symm).mapState (siteJoint g hd)))=
    (FiniteEmbeddedWitness.fromPhysical s he hb).mapState (g.state fin) := by
  have fin_sub : fin⊆I ∪ L := by
    intro j hj
    have hx : im j∈reg := physical_region t s route physical he hb hw ▸ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    have hy := hr hx
    rw [←physical_image t hd Z] at hy
    obtain ⟨j',hj',eq⟩ := Finset.mem_image.mp hy
    exact physical_injective t eq ▸ hj'
  have h₁ := exchange (physicalBasis t hd Z) (store₀).rightCoordinates' (unionSplit (H:=H.siteBasis) hd)
    (physical_basis_labels t hd Z) (g.state (I ∪ L))
  change (QChannel.reindex (store₀).rightCoordinates'.symm).mapState (siteJoint g hd)=_ at h₁
  rw [h₁]
  have h₂ := @restricted_image _ _ _ _ (localBasis t) (fun j => inferInstanceAs (Fintype (localBasis t j))) (fun j => inferInstanceAs (DecidableEq (localBasis t j))) im (physical_injective t) _ _ _ _ fin_sub hr (physical_image t hd Z)
    (physical_region t s route physical he hb hw) (g.state (I ∪ L))
  change restrictState hr ((QChannel.reindex (physicalBasis t hd Z)).mapState (g.state (I ∪ L)))=_ at h₂
  rw [h₂,g.consistent fin_sub,physical_patch_coordinates t s route hinj physical he hb hw]
  rw [←compose_state]
  have hcancel : (QChannel.reindex (small).symm).mapState ((QChannel.reindex small).mapState (g.state fin))=g.state fin :=
    QState.ext (reindex_inverse_apply (small).symm _)
  rw [hcancel]
  rfl

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.physical_patch do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
