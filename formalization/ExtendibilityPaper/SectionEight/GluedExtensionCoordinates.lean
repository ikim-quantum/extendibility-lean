import ExtendibilityPaper.SectionEight.GluedExtensionErasure
import ExtendibilityPaper.Quantum.FiniteSystemLocality

/-! The literal partial trace of two exterior strips is exactly the
two endpoint channels in four-register coordinates. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight
open FiniteSystem ImmersedConstraints MarkovTensor MarkovGluing
variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W A B C D V A₀ D₀ : Finset Ω}

structure FourParts (W A B C D : Finset Ω) : Prop where
  sites : W = A ∪ (B ∪ (C ∪ D))
  left : Disjoint A (B ∪ (C ∪ D))
  middle : Disjoint B (C ∪ D)
  right : Disjoint C D

namespace FourParts
variable (q : FourParts W A B C D)
def coordinates : Basis H W ≃ Basis H A × Basis H B × Basis H C × Basis H D :=
  (castSplit q.sites q.left).trans (Equiv.prodCongr (Equiv.refl _)
    ((unionSplit q.middle).trans (Equiv.prodCongr (Equiv.refl _) (unionSplit q.right))))

variable (v : FourParts V A₀ B C D₀) (hA : A₀ ⊆ A) (hD : D₀ ⊆ D)
include q v hA hD
theorem kept : V ⊆ W := by
  rw [v.sites,q.sites]
  exact Finset.union_subset_union hA (Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.union_subset_union (Finset.Subset.refl _) hD))

private theorem discarded : W \ V = (A \ A₀) ∪ (D \ D₀) := by
  ext i
  have ia : i ∈ A₀ → i ∈ A := fun h => hA h
  have id₀ : i ∈ D₀ → i ∈ D := fun h => hD h
  have ha : i ∈ A → i ∉ (B ∪ (C ∪ D)) := fun h => Finset.disjoint_left.mp q.left h
  have hb : i ∈ B → i ∉ (C ∪ D) := fun h => Finset.disjoint_left.mp q.middle h
  have hc : i ∈ C → i ∉ D := fun h => Finset.disjoint_left.mp q.right h
  rw [q.sites,v.sites]
  simp only [Finset.mem_sdiff,Finset.mem_union] at *
  grind

private theorem disjoint_ends : Disjoint (A \ A₀) (D \ D₀) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp q.left (Finset.mem_sdiff.mp hi).1
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1))

private def discardCoord : Basis H (W \ V) ≃ (Basis H (A \ A₀) × Basis H (D \ D₀)) :=
  castSplit (discarded q v hA hD) (disjoint_ends q v hA hD)

private theorem paste_coordinates
    (a : Basis H A₀) (b : Basis H B) (c : Basis H C) (d : Basis H D₀)
    (za : Basis H (A \ A₀)) (zd : Basis H (D \ D₀)) :
    paste (kept q v hA hD) ((coordinates H v).symm (a,b,c,d)) ((discardCoord H q v hA hD).symm (za,zd)) =
      (coordinates H q).symm (paste hA a za,b,c,paste hD d zd) := by
  apply (coordinates H q).injective
  rw [Equiv.apply_symm_apply]
  have hsmall := (coordinates H v).apply_symm_apply (a,b,c,d)
  have hdiscard := (discardCoord H q v hA hD).apply_symm_apply (za,zd)
  apply Prod.ext
  · funext i
    have hiA := i.property
    have hex := Finset.disjoint_left.mp q.left hiA
    have id₀ : i.val ∈ D₀ → i.val ∈ D := fun h => hD h
    have hi : i.val ∈ V ↔ i.val ∈ A₀ := by
      rw [v.sites]
      simp only [Finset.mem_union] at *
      grind
    change (if h : i.val ∈ V then _ else _) = (if h : i.val ∈ A₀ then _ else _)
    by_cases hm : i.val ∈ A₀
    · simp only [dite_eq_left hm,dite_eq_left (hi.mpr hm)]
      exact congrArg (fun x : Basis H A₀ × _ => x.1 ⟨i.val,hm⟩) hsmall
    · simp only [dite_eq_right hm,dite_eq_right (fun h => hm (hi.mp h))]
      exact congrArg (fun x : Basis H (A \ A₀) × _ => x.1 ⟨i.val,Finset.mem_sdiff.mpr ⟨hiA,hm⟩⟩) hdiscard
  apply Prod.ext
  · funext i
    have hi : i.val ∈ V := by rw [v.sites]; exact Finset.mem_union_right _ (Finset.mem_union_left _ i.property)
    change (if h : i.val ∈ V then _ else _) = b i
    rw [dite_eq_left hi]
    exact congrArg (fun x : Basis H A₀ × Basis H B × _ => x.2.1 i) hsmall
  apply Prod.ext
  · funext i
    have hi : i.val ∈ V := by rw [v.sites]; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ i.property))
    change (if h : i.val ∈ V then _ else _) = c i
    rw [dite_eq_left hi]
    exact congrArg (fun x : Basis H A₀ × Basis H B × Basis H C × _ => x.2.2.1 i) hsmall
  · funext i
    have hiD := i.property
    have hBC : i.val ∈ B ∪ (C ∪ D) := Finset.mem_union_right _ (Finset.mem_union_right _ hiD)
    have hC : i.val ∈ C ∪ D := Finset.mem_union_right _ hiD
    have ha : i.val ∈ A → i.val ∉ (B ∪ (C ∪ D)) := fun h => Finset.disjoint_left.mp q.left h
    have hb : i.val ∈ B → i.val ∉ (C ∪ D) := fun h => Finset.disjoint_left.mp q.middle h
    have hc : i.val ∈ C → i.val ∉ D := fun h => Finset.disjoint_left.mp q.right h
    have ia : i.val ∈ A₀ → i.val ∈ A := fun h => hA h
    have hi : i.val ∈ V ↔ i.val ∈ D₀ := by
      rw [v.sites]
      simp only [Finset.mem_union] at *
      grind
    change (if h : i.val ∈ V then _ else _) = (if h : i.val ∈ D₀ then _ else _)
    by_cases hm : i.val ∈ D₀
    · simp only [dite_eq_left hm,dite_eq_left (hi.mpr hm)]
      exact congrArg (fun x : Basis H A₀ × Basis H B × Basis H C × Basis H D₀ => x.2.2.2 ⟨i.val,hm⟩) hsmall
    · simp only [dite_eq_right hm,dite_eq_right (fun h => hm (hi.mp h))]
      exact congrArg (fun x : _ × Basis H (D \ D₀) => x.2 ⟨i.val,Finset.mem_sdiff.mpr ⟨hiD,hm⟩⟩) hdiscard

/-- The joint state on the smaller physical sites has exactly the matrix
entries of independent endpoint erasures in the four-factor presentation. -/
theorem readout_op (τ : Operator (Basis H W)) :
    (QChannel.reindex (coordinates H v)).toLinearMap ((restriction (kept q v hA hD)).toLinearMap τ) =
      (((((restriction hD).ancilla (Basis H C)).ancilla (Basis H B)).ancilla (Basis H A₀))).toLinearMap
        ((amplifyLeft (restriction hA)).toLinearMap ((QChannel.reindex (coordinates H q)).toLinearMap τ)) := by
  ext ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩
  let e := discardCoord H q v hA hD
  let m (z : Basis H (W \ V)) := τ
    (paste (kept q v hA hD) ((coordinates H v).symm (a,b,c,d)) z)
    (paste (kept q v hA hD) ((coordinates H v).symm (a',b',c',d')) z)
  change (∑ z, m z) = _
  rw [← Equiv.sum_comp e.symm m,Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ zd, ∑ za, m (e.symm (za,zd))) = _
  dsimp only [m,e]
  simp_rw [paste_coordinates]
  rfl

theorem readout (τ : QState (Basis H W)) :
    relabel (coordinates H v) (restrictState (kept q v hA hD) τ) =
      eraseEnds (restriction hA) (restriction hD) (relabel (coordinates H q) τ) :=
  QState.ext (readout_op H q v hA hD τ.val)

def withSpectator (Z : Type*) : (Z × Basis H W) ≃ (Z × Basis H A) × Basis H B × Basis H C × Basis H D :=
  ((Equiv.refl Z).prodCongr (coordinates H q)).trans (Equiv.prodAssoc _ _ _).symm

theorem readout_with (Z : Type*) [Fintype Z] [DecidableEq Z] (τ : QState (Z × Basis H W)) :
    relabel (withSpectator H v Z) (((restriction (kept q v hA hD)).ancilla Z).mapState τ) =
      eraseEnds ((restriction hA).ancilla Z) (restriction hD) (relabel (withSpectator H q Z) τ) := by
  apply QState.ext
  ext ⟨⟨z,a⟩,b,c,d⟩ ⟨⟨z',a'⟩,b',c',d'⟩
  exact congrFun (congrFun (readout_op H q v hA hD (Matrix.bipartiteBlock τ.val z z')) (a,b,c,d)) (a',b',c',d')

end FourParts
end ExtendibilityPaper.SectionEight
