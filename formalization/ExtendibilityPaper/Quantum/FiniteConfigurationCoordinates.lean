import ExtendibilityPaper.Quantum.FiniteLocalAxioms
import ExtendibilityPaper.Quantum.FiniteSystemRecovery
import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.Quantum.LocalExtendibility
import ExtendibilityPaper.Quantum.ImmersedStateRecovery

/-!
# Literal BCDE coordinates for a finite configuration

The four disjoint site sets determine the tensor coordinates. In these
coordinates the actual finite restrictions are exactly the BE and BC maps
used by local extendibility, on every operator and every finite spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteLocalAxioms.Configuration
open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (p : Configuration Ω)

local instance basisDecidableEq (t : Finset Ω) : DecidableEq (Basis H t) :=
  fun a b => Fintype.decidablePiFintype a b

private theorem disjoint_B_CDE : Disjoint p.B (p.C ∪ (p.D ∪ p.E)) :=
  Finset.disjoint_union_right.mpr ⟨p.disjoint_BC,
    Finset.disjoint_union_right.mpr ⟨p.disjoint_BD,p.disjoint_BE⟩⟩

private theorem disjoint_C_DE : Disjoint p.C (p.D ∪ p.E) :=
  Finset.disjoint_union_right.mpr ⟨p.disjoint_CD,p.disjoint_CE⟩

/-- The physical support is the ordered tensor product B,C,D,E. -/
def supportCoordinates : Basis H p.support ≃
    Basis H p.B × (Basis H p.C × (Basis H p.D × Basis H p.E)) :=
  (unionSplit (disjoint_B_CDE p)).trans (Equiv.prodCongr (Equiv.refl _)
    ((unionSplit (disjoint_C_DE p)).trans
      (Equiv.prodCongr (Equiv.refl _) (unionSplit p.disjoint_DE))))

def inputCoordinates : Basis H p.input ≃ Basis H p.B × Basis H p.E :=
  unionSplit p.disjoint_BE

def outputCoordinates : Basis H p.output ≃ Basis H p.B × Basis H p.C :=
  unionSplit p.disjoint_BC

private theorem E_subset_CDE : p.E ⊆ p.C ∪ (p.D ∪ p.E) :=
  Finset.subset_union_right.trans Finset.subset_union_right

/-- The BE tensor readout is exactly the physical input restriction. -/
theorem inputReadout_coordinates (X : Operator (Basis H p.support)) :
    readBE.toLinearMap ((QChannel.reindex (supportCoordinates H p)).toLinearMap X) =
      (QChannel.reindex (inputCoordinates H p)).toLinearMap ((p.inputReadout H).toLinearMap X) := by
  have hs := restriction_union_subregion (H:=H) (disjoint_B_CDE p) (E_subset_CDE p) X
  change (QChannel.reindex (inputCoordinates H p)).toLinearMap ((p.inputReadout H).toLinearMap X) = _ at hs
  rw [hs]
  ext ⟨b,e⟩ ⟨b',e'⟩
  let Y := bipartiteBlock ((QChannel.reindex (unionSplit (disjoint_B_CDE p))).toLinearMap X) b b'
  have hc := restriction_comp (H:=H)
    (show p.D ∪ p.E ⊆ p.C ∪ (p.D ∪ p.E) from Finset.subset_union_right)
    (show p.E ⊆ p.D ∪ p.E from Finset.subset_union_right) Y
  change _ = (restriction (E_subset_CDE p)).toLinearMap Y e e'
  rw [← hc,restriction_union_right p.disjoint_DE,restriction_union_right (disjoint_C_DE p)]
  rfl

/-- The BC tensor readout is exactly the physical output restriction. -/
theorem outputReadout_coordinates (X : Operator (Basis H p.support)) :
    readBC.toLinearMap ((QChannel.reindex (supportCoordinates H p)).toLinearMap X) =
      (QChannel.reindex (outputCoordinates H p)).toLinearMap ((p.outputReadout H).toLinearMap X) := by
  have hs := restriction_union_subregion (H:=H) (disjoint_B_CDE p)
    (show p.C ⊆ p.C ∪ (p.D ∪ p.E) from Finset.subset_union_left) X
  change (QChannel.reindex (outputCoordinates H p)).toLinearMap ((p.outputReadout H).toLinearMap X) = _ at hs
  rw [hs]
  ext ⟨b,c⟩ ⟨b',c'⟩
  let Y := bipartiteBlock ((QChannel.reindex (unionSplit (disjoint_B_CDE p))).toLinearMap X) b b'
  change _ = (restriction (show p.C ⊆ p.C ∪ (p.D ∪ p.E) from Finset.subset_union_left)).toLinearMap Y c c'
  rw [restriction_union_left (disjoint_C_DE p)]
  change (∑ z : Basis H p.D × Basis H p.E,
    Y ((unionSplit (disjoint_C_DE p)).symm (c,(unionSplit p.disjoint_DE).symm z))
      ((unionSplit (disjoint_C_DE p)).symm (c',(unionSplit p.disjoint_DE).symm z))) =
    ∑ z : Basis H (p.D ∪ p.E), Y ((unionSplit (disjoint_C_DE p)).symm (c,z))
      ((unionSplit (disjoint_C_DE p)).symm (c',z))
  exact Equiv.sum_comp (unionSplit (H:=H) p.disjoint_DE).symm
    (fun z => Y ((unionSplit (disjoint_C_DE p)).symm (c,z))
      ((unionSplit (disjoint_C_DE p)).symm (c',z)))

/-- Spectator correlations are retained by the same coordinate square. -/
theorem inputReadout_coordinates_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × Basis H p.support)) :
    (readBE.ancilla A).toLinearMap
      (((QChannel.reindex (supportCoordinates H p)).ancilla A).toLinearMap X) =
      ((QChannel.reindex (inputCoordinates H p)).ancilla A).toLinearMap
        (((p.inputReadout H).ancilla A).toLinearMap X) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  exact congrFun (congrFun (inputReadout_coordinates H p (bipartiteBlock X a a')) b) b'

theorem outputReadout_coordinates_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × Basis H p.support)) :
    (readBC.ancilla A).toLinearMap
      (((QChannel.reindex (supportCoordinates H p)).ancilla A).toLinearMap X) =
      ((QChannel.reindex (outputCoordinates H p)).ancilla A).toLinearMap
        (((p.outputReadout H).ancilla A).toLinearMap X) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  exact congrFun (congrFun (outputReadout_coordinates H p (bipartiteBlock X a a')) b) b'

/-- The finite-site definition and the abstract BCDE definition are identical
under the explicitly constructed physical tensor coordinates. -/
theorem extendible_iff_coordinates (σ : QState (Basis H p.support)) :
    p.Extendible H σ ↔
      LocallyExtendible ((QChannel.reindex (supportCoordinates H p)).mapState σ) := by
  have hin := QChannel.eq_relabel_of_naturality (supportCoordinates H p) (inputCoordinates H p)
    (p.inputReadout H) readBE (inputReadout_coordinates H p)
  have hout := QChannel.eq_relabel_of_naturality (supportCoordinates H p) (outputCoordinates H p)
    (p.outputReadout H) readBC (outputReadout_coordinates H p)
  unfold Extendible LocallyExtendible
  rw [hin,hout]
  exact (locallyRecoverable_relabel_iff σ (p.inputReadout H) (p.outputReadout H)
    (supportCoordinates H p) (inputCoordinates H p) (outputCoordinates H p)).symm

/-- The CD marginal uses the same literal physical site labels. -/
def cdCoordinates : Basis H (p.C ∪ p.D) ≃ Basis H p.C × Basis H p.D :=
  unionSplit p.disjoint_CD

theorem cd_subset : p.C ∪ p.D ⊆ p.support :=
  (Finset.union_subset_union (Finset.Subset.refl p.C) Finset.subset_union_left).trans
    Finset.subset_union_right

def cdReadout : QChannel (Basis H p.support) (Basis H (p.C ∪ p.D)) :=
  restriction (cd_subset p)

/-- Entrywise CD marginal after the explicit four-factor separation. -/
theorem cdReadout_coordinates (X : Operator (Basis H p.support))
    (c c' : Basis H p.C) (d d' : Basis H p.D) :
    (QChannel.reindex (cdCoordinates H p)).toLinearMap ((cdReadout H p).toLinearMap X) (c,d) (c',d') =
      ∑ b : Basis H p.B, ∑ e : Basis H p.E,
        (QChannel.reindex (supportCoordinates H p)).toLinearMap X (b,c,d,e) (b,c',d',e) := by
  let Y := (restriction (H:=H)
    (show p.C ∪ (p.D ∪ p.E) ⊆ p.B ∪ (p.C ∪ (p.D ∪ p.E)) from Finset.subset_union_right)).toLinearMap X
  have hcomp := restriction_comp (H:=H)
    (show p.C ∪ (p.D ∪ p.E) ⊆ p.B ∪ (p.C ∪ (p.D ∪ p.E)) from Finset.subset_union_right)
    (show p.C ∪ p.D ⊆ p.C ∪ (p.D ∪ p.E) from
      Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left) X
  have hs := restriction_union_subregion (H:=H) (disjoint_C_DE p)
    (show p.D ⊆ p.D ∪ p.E from Finset.subset_union_left) Y
  change (QChannel.reindex (cdCoordinates H p)).toLinearMap
    ((restriction (show p.C ∪ p.D ⊆ p.C ∪ (p.D ∪ p.E) from
      Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)).toLinearMap Y) = _ at hs
  refine (congrArg (fun Z => (QChannel.reindex (cdCoordinates H p)).toLinearMap Z
    (c,d) (c',d')) hcomp.symm).trans ?_
  change (QChannel.reindex (cdCoordinates H p)).toLinearMap
    ((restriction (show p.C ∪ p.D ⊆ p.C ∪ (p.D ∪ p.E) from
      Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)).toLinearMap Y)
      (c,d) (c',d') = _
  rw [hs]
  change (restriction (show p.D ⊆ p.D ∪ p.E from Finset.subset_union_left)).toLinearMap
    (bipartiteBlock ((QChannel.reindex (unionSplit (disjoint_C_DE p))).toLinearMap Y) c c') d d' = _
  rw [restriction_union_left p.disjoint_DE]
  dsimp only [Y]
  rw [restriction_union_right (disjoint_B_CDE p)]
  change (∑ e : Basis H p.E, ∑ b : Basis H p.B,
      (QChannel.reindex (supportCoordinates H p)).toLinearMap X (b,c,d,e) (b,c',d',e)) = _
  exact Finset.sum_comm

/-- The manuscript's ACD readout is the physical CD restriction, keeping
an arbitrary spectator jointly and in its original coordinate order. -/
theorem originalACD_coordinates (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × Basis H p.support)) :
    ImmersedStateRecovery.originalACD.toLinearMap
      (((QChannel.reindex (supportCoordinates H p)).ancilla A).toLinearMap X) =
      ((QChannel.reindex (cdCoordinates H p)).ancilla A).toLinearMap
        (((cdReadout H p).ancilla A).toLinearMap X) := by
  ext ⟨a,c,d⟩ ⟨a',c',d'⟩
  rw [ImmersedStateRecovery.originalACD_apply]
  exact (cdReadout_coordinates H p (bipartiteBlock X a a') c c' d d').symm

end ExtendibilityPaper.FiniteLocalAxioms.Configuration

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.supportCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.inputCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.outputCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.inputReadout_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.outputReadout_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.inputReadout_coordinates_ancilla,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.outputReadout_coordinates_ancilla,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.extendible_iff_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cdCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cd_subset,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cdReadout,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cdReadout_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.originalACD_coordinates] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
