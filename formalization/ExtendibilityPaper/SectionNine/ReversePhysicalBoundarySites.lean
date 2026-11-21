import ExtendibilityPaper.SectionNine.ReversePhysicalIncomingSites
import ExtendibilityPaper.SectionNine.ReversePhysicalFiniteReference
import ExtendibilityPaper.SectionNine.ReversePhysicalWing

/-! Readout regions may contain extra spins on a material face.
When the shared sites are retained, the required physical partial
trace acts on the output wing alone. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints DoubledFiniteSourceRecovery
variable {Ω : Type*} [DecidableEq Ω] (G : Ω → Type*) [∀i,Fintype (G i)] [∀i,DecidableEq (G i)]
variable {K L S W : Finset Ω} (P : Type*) [Fintype P] [DecidableEq P]
private theorem withRest {A V : Finset Ω} (h : A⊆V) : V=A∪(V \ A) := by
  ext i
  have ha := @h i
  simp only [Finset.mem_union,Finset.mem_sdiff]; tauto

private theorem disjointRest (A V : Finset Ω) : Disjoint A (V \ A) :=
  Finset.disjoint_left.mpr fun _ ha hm => (Finset.mem_sdiff.mp hm).2 ha

def sharedOutputCoordinates (h : S⊆K) :
    P×Basis G K ≃ Basis G S × P × Basis G (K \ S) :=
  (Equiv.prodCongr (Equiv.refl P) (castSplit (withRest h) (disjointRest S K))).trans
    (commonToSeam P (Basis G S) (Basis G (K \ S)))

def eraseWing (h : L⊆K) (S : Finset Ω) :
    QChannel (P×Basis G (K \ S)) (P×Basis G (L \ S)) :=
  (restriction (H:=G) (Finset.sdiff_subset_sdiff h (Finset.Subset.refl S))).ancilla P

theorem eraseWing_on_purification (h : L⊆K) (hs : S⊆L) (ρ : QState (P×Basis G K)) :
    ((eraseWing G P h S).ancilla (Basis G S)).mapState
      (relabel (sharedOutputCoordinates G P (hs.trans h)) ρ) =
    relabel (sharedOutputCoordinates G P hs) (((restriction (H:=G) h).ancilla P).mapState ρ) := by
  apply QState.ext
  ext ⟨s,p,x⟩ ⟨t,p',y⟩
  have heq := split_restrict_right_op G (withRest (hs.trans h)) (withRest hs) (disjointRest S K)
    (Finset.sdiff_subset_sdiff h (Finset.Subset.refl S)) h (bipartiteBlock ρ.val p p')
  exact congrFun (congrFun heq.symm (s,x)) (t,y)

variable (p : FiniteLocalAxioms.Configuration Ω) (J : Finset Ω)
local notation "U" => (J \ p.support)
local notation "C" => p.C
local notation "I₁" => (U∪(p.B∪C))
local notation "I₂" => (U∪(C∪p.D))
local notation "P₀" => (P×Basis G U)

private theorem outside_disjoint {B : Finset Ω} (h : B⊆p.support) : Disjoint U B :=
  exterior_disjoint h

private theorem leftUnshared : I₁ \ C=U∪p.B := by
  ext i
  have h₁ : i∈U → i∉C := fun k => Finset.disjoint_left.mp (outside_disjoint p J (Finset.subset_union_right.trans p.output_subset)) k
  have h₂ : i∈p.B → i∉C := fun k => Finset.disjoint_left.mp p.disjoint_BC k
  simp only [Finset.mem_sdiff,Finset.mem_union] at *
  tauto

private theorem rightUnshared : I₂ \ C=U∪p.D := by
  ext i
  have h₁ : i∈U → i∉C := fun k => Finset.disjoint_left.mp (outside_disjoint p J (Finset.subset_union_right.trans p.output_subset)) k
  have h₂ : i∈p.D → i∉C := fun k => Finset.disjoint_left.mp p.disjoint_CD.symm k
  simp only [Finset.mem_sdiff,Finset.mem_union] at *
  tauto

def leftReferenceWing : P×Basis G (I₁ \ C) ≃ Basis G p.B × P₀ :=
  ((Equiv.prodCongr (Equiv.refl P) (basisCast (leftUnshared p J))).trans
    (unionSplitAncilla P (outside_disjoint p J (Finset.subset_union_left.trans p.output_subset)))).trans (Equiv.prodComm _ _)

def rightReferenceWing : P×Basis G (I₂ \ C) ≃ P₀ × Basis G p.D :=
  (Equiv.prodCongr (Equiv.refl P) (basisCast (rightUnshared p J))).trans
    (unionSplitAncilla P (outside_disjoint p J (Finset.subset_union_right.trans p.cd_subset)))

theorem leftOutput_coordinates :
    (sharedOutputCoordinates G P (Finset.subset_union_right.trans (Finset.subset_union_right : p.B∪C⊆I₁))).trans
      (Equiv.prodCongr (Equiv.refl _) (leftReferenceWing G P p J)) =
    finiteCapLeftCoordinates (V:=J) G p P := by
  apply Equiv.ext
  rintro ⟨x,b⟩
  rfl

theorem rightOutput_coordinates :
    (sharedOutputCoordinates G P (Finset.subset_union_left.trans (Finset.subset_union_right : C∪p.D⊆I₂))).trans
      (Equiv.prodCongr (Equiv.refl _) (rightReferenceWing G P p J)) =
    finiteCapRightCoordinates (V:=J) G p P := by
  apply Equiv.ext
  rintro ⟨x,b⟩
  rfl
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.eraseWing_on_purification,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.leftOutput_coordinates,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.rightOutput_coordinates] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
