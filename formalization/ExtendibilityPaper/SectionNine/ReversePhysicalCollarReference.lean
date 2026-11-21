import ExtendibilityPaper.SectionNine.ReversePhysicalOccurrenceSplit
import ExtendibilityPaper.SectionNine.ReversePhysicalCollarSpectator
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness

/-! Joint reference on a protected exterior collar and inner cap patch.
The same physical exterior is moved into the finite purifier and the
glued witness by its occurrence embedding. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open LocalPurifiabilityEntropy Set FiniteSystem ImmersedConstraints MarkovTensor Matrix
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
 [TopologicalSpace X] [CompactSpace X] (s : Source H X) {O C : Set X}
 (sep : Disjoint O C) (hi : InjOn s.map (O∪C)) {D : Set E} (hD : Bornology.IsBounded D)
 (hd : s.map '' (O∪C)⊆D) (P : Type*) [Fintype P] [DecidableEq P]
local notation "ho" => ((image_mono (subset_union_left : O⊆O∪C)).trans hd)
local notation "hc" => ((image_mono (subset_union_right : C⊆O∪C)).trans hd)
local notation "a" => (H.regionSites (s.map '' O) (hD.subset ho))
local notation "b" => (H.regionSites (s.map '' C) (hD.subset hc))
local notation "j" => (H.regionSites (s.map '' (O∪C)) (hD.subset hd))
local notation "v" => (H.regionSites D hD)
local notation "eo" => (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_left : O⊆O∪C)) (hD.subset ho))
local notation "ec" => (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_right : C⊆O∪C)) (hD.subset hc))
local notation "ek" => (FiniteEmbeddedWitness.basisEquiv s hi (hD.subset hd))
private theorem pairSites : j=a∪b := by
  ext i
  simp only [H.mem_regionSites,Finset.mem_union,Set.image_union,Set.mem_union]

include sep hi in
private theorem pairDisjoint : Disjoint a b := by
  apply Finset.disjoint_left.mpr
  intro i h k
  obtain ⟨x,hx,ex⟩ := (H.mem_regionSites _ _ _).mp h
  obtain ⟨y,hy,ey⟩ := (H.mem_regionSites _ _ _).mp k
  exact Set.disjoint_left.mp sep hx ((hi (Or.inl hx) (Or.inr hy) (ex.trans ey.symm)).symm ▸ hy)

private theorem protected_coordinates :
    ((ek).symm.trans (regionSplit s (rfl : O∪C=O∪C) sep)) =
      (castSplit (H:=H.siteBasis) (pairSites s hD hd) (pairDisjoint s sep hi hD hd)).trans
        (Equiv.prodCongr (eo).symm (ec).symm) := by
  apply Equiv.ext
  intro q
  apply Prod.ext
  · funext i
    change (ek).symm q ⟨i.val,s.regionSites_mono subset_union_left i.property⟩ = (eo).symm _ i
    rw [FiniteEmbeddedWitness.basisEquiv_symm_apply,FiniteEmbeddedWitness.basisEquiv_symm_apply]
    rfl
  · funext i
    change (ek).symm q ⟨i.val,s.regionSites_mono subset_union_right i.property⟩ = (ec).symm _ i
    rw [FiniteEmbeddedWitness.basisEquiv_symm_apply,FiniteEmbeddedWitness.basisEquiv_symm_apply]
    rfl

theorem protected_pair_readout (ψ : QState (P×H.RegionBasis D hD)) :
    relabel ((Equiv.prodCongr (Equiv.refl P) (regionSplit s (rfl : O∪C=O∪C) sep)).trans (Equiv.prodAssoc _ _ _).symm)
      (((FiniteEmbeddedWitness.toSource s hi hD hd).ancilla P).mapState ψ) =
    relabel (Equiv.prodCongr ((Equiv.refl P).prodCongr (eo).symm) (ec).symm)
      (withOuterSites H.siteBasis P (H.regionSites_mono (hD.subset ho) hD ho) (H.regionSites_mono (hD.subset hc) hD hc)
        (pairDisjoint s sep hi hD hd) ψ) := by
  let z := (H.restriction (hD.subset hd) hD hd).ancilla P
  let src := ((ek).symm.trans (regionSplit s (rfl : O∪C=O∪C) sep))
  let dest := (castSplit (H:=H.siteBasis) (pairSites s hD hd) (pairDisjoint s sep hi hD hd)).trans
    (Equiv.prodCongr (eo).symm (ec).symm)
  let group (e : Basis H.siteBasis j≃s.RegionBasis O×s.RegionBasis C) :=
    ((Equiv.refl P).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm
  have eq : src=dest := protected_coordinates s sep hi hD hd
  have hs : relabel (group src) (z.mapState ψ) = relabel (group dest) (z.mapState ψ) := congrArg (fun f => relabel (group f) (z.mapState ψ)) eq
  apply hs.trans
  have hh := pairSites s hD hd
  let cast := basisCast (H:=H.siteBasis) hh
  have passed : relabel ((Equiv.refl P).prodCongr cast) (z.mapState ψ) =
    ((restriction (H:=H.siteBasis) (Finset.union_subset (H.regionSites_mono (hD.subset ho) hD ho) (H.regionSites_mono (hD.subset hc) hD hc))).ancilla P).mapState ψ := by
    apply QState.ext
    ext ⟨p,l⟩ ⟨p',r⟩
    have ep := DoubledReadoutRecovery.basisCast_restriction (H:=H.siteBasis) hh
      (H.regionSites_mono (hD.subset hd) hD hd) (Finset.union_subset (H.regionSites_mono (hD.subset ho) hD ho) (H.regionSites_mono (hD.subset hc) hD hc))
      (bipartiteBlock ψ.val p p')
    exact congrFun (congrFun ep l) r
  apply congrArg (fun st => relabel (Equiv.prodCongr ((Equiv.refl P).prodCongr (eo).symm) (ec).symm)
    (relabel (unionSplitAncilla P (pairDisjoint s sep hi hD hd)) st)) passed
section Cast
variable {Ω : Type*} [DecidableEq Ω] (G : Ω → Type*) [∀i,Fintype (G i)] [∀i,DecidableEq (G i)]
variable {I J V N : Finset Ω} (eq : I=J) (hin : I⊆V) (hj : J⊆V) (hn : N⊆V)
  (di : Disjoint I N) (dj : Disjoint J N)

private theorem cast_outer (ψ : QState (P×Basis G V)) :
    relabel (Equiv.prodCongr ((Equiv.refl P).prodCongr (basisCast eq)) (Equiv.refl _))
        (withOuterSites G P hin hn di ψ) = withOuterSites G P hj hn dj ψ := by
  subst J
  rfl
end Cast

variable {Q : Set E} (hQ : Bornology.IsBounded Q) (hQD : Q⊆D) (hCQ : s.map '' C⊆Q)
local notation "q" => (H.regionSites Q hQ)

def collarPurificationCoordinates {Ω : Type*} [DecidableEq Ω] (F : Ω → Type*) (Z : Type*)
    {V J : Finset Ω} {XO : Type*} (h : J⊆V) (k : Basis F (V \ J) ≃ XO) :
    Z×Basis F V ≃ (Z×XO)×Basis F J :=
  (regroup (H:=F) Z h).trans (Equiv.prodCongr ((Equiv.refl Z).prodCongr k) (Equiv.refl _))

/-- The joint cap collar on the full glued witness is the reference on
the inner physical window, with its entire exterior moved into the purifier. -/
theorem pair_readout_on_inner_window (exterior : v \ q = a) (ψ : QState (P×H.RegionBasis D hD)) :
    relabel ((Equiv.prodCongr (Equiv.refl P) (regionSplit s (rfl : O∪C=O∪C) sep)).trans (Equiv.prodAssoc _ _ _).symm)
      (((FiniteEmbeddedWitness.toSource s hi hD hd).ancilla P).mapState ψ) =
    ((FiniteEmbeddedWitness.toSource s (hi.mono (subset_union_right : C⊆O∪C)) hQ hCQ).ancilla (P×s.RegionBasis O)).mapState
      (relabel (collarPurificationCoordinates H.siteBasis P (H.regionSites_mono hQ hD hQD) ((basisCast (H:=H.siteBasis) exterior).trans (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_left : O⊆O∪C)) (hD.subset ho)).symm)) ψ) := by
  rw [protected_pair_readout]
  let hn := H.regionSites_mono (hD.subset hc) hQ hCQ
  let ded := DoubledFiniteSourceRecovery.exterior_disjoint (V:=v) hn
  have hcast := cast_outer P H.siteBasis exterior Finset.sdiff_subset (H.regionSites_mono (hD.subset ho) hD ho)
    (H.regionSites_mono (hD.subset hc) hD hc) ded (pairDisjoint s sep hi hD hd) ψ
  rw [←hcast]
  have hp := withOuterSites_regroup H.siteBasis P (H.regionSites_mono hQ hD hQD) hn ψ
  rw [hp]
  apply QState.ext
  ext x y
  rfl

theorem collarPurification_pure (exterior : v \ q = a) (ψ : QState (P×H.RegionBasis D hD)) (hψ : IsPure ψ) :
    IsPure (relabel (collarPurificationCoordinates H.siteBasis P (H.regionSites_mono hQ hD hQD) ((basisCast (H:=H.siteBasis) exterior).trans (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_left : O⊆O∪C)) (hD.subset ho)).symm)) ψ) :=
  hψ.relabel _

theorem collarPurification_marginal (exterior : v \ q = a) (ψ : QState (P×H.RegionBasis D hD)) :
    Source.ptQ (P×s.RegionBasis O) (relabel (collarPurificationCoordinates H.siteBasis P (H.regionSites_mono hQ hD hQD) ((basisCast (H:=H.siteBasis) exterior).trans (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_left : O⊆O∪C)) (hD.subset ho)).symm)) ψ) =
      (H.restriction hQ hD hQD).mapState (Source.ptQ P ψ) := by
  have he := FiniteSystem.regroup_physical_marginal P (H.regionSites_mono hQ hD hQD) ψ.val
  apply QState.ext
  ext x y
  apply Eq.trans _ (congrFun (congrFun he x) y)
  exact Equiv.sum_comp ((Equiv.refl P).prodCongr ((basisCast (H:=H.siteBasis) exterior).trans (eo).symm)).symm
    (fun u : P×Basis H.siteBasis (v \ q) =>
      (relabel (regroup (H:=H.siteBasis) P (H.regionSites_mono hQ hD hQD)) ψ).val (u,x) (u,y))
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.pair_readout_on_inner_window,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.collarPurification_pure,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.collarPurification_marginal] do
   for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
