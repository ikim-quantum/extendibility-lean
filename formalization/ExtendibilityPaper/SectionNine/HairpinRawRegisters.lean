import ExtendibilityPaper.SectionNine.ShorteningChains

/-! The physical weak-link split has canonical register coordinates for any
chosen proximal subset of its output. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Hairpin Set MarkovTensor FiniteSystem ExistenceSmallCMI DoubledReadoutRecovery
open GeometricCircuitRecovery

private theorem split_complement {Ω : Type*} [DecidableEq Ω] {I O : Finset Ω} (hi : I ⊆ O) :
    O = I ∪ (O \ I) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_sdiff]
  by_cases h : x∈I
  · simp [h,hi h]
  · simp [h]

private theorem complement_disjoint {Ω : Type*} [DecidableEq Ω] (I O : Finset Ω) :
    Disjoint I (O \ I) :=
  Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h

def outputCut {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*} {I O : Finset Ω} (hi : I⊆O) :
    Basis H O ≃ Basis H I × Basis H (O \ I) :=
  (basisCast (split_complement hi)).trans (unionSplit (complement_disjoint I O))

variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable {W rad : ℝ} (hw : 0≤W) (obs : ℕ → Finset H.Site)
variable (behind : ∀ i x, x∈obs i → H.position x 0 ≤ firstCenter W i-W/2) (i k : ℕ)
local notation "O" => outputSites H W rad i k
local notation "P" => prefixSites (obs i) (linkSites H W rad i) k
local notation "B" => Prefix (fun j => Basis H.siteBasis (linkSites H W rad i j)) k
local notation "C" => Basis H.siteBasis (obs i)

theorem canonical_raw_registers {I : Finset H.Site} (hi : I ⊆ O) :
    let E := O \ I
    let J := E ∪ P
    ∃ (hj : Disjoint I J) (same : I ∪ J = P ∪ O)
      (v : Basis H.siteBasis J ≃ Basis H.siteBasis E × B × C),
      rawLabels (outputCut hi) hj (Equiv.refl _) v = (basisCast same).trans (chainLabels hw obs behind i k) := by
  let E := O \ I
  have hPO : Disjoint P O := (physical_prefix_disjoint_host (r:=rad) hw (passes d W i)
    (obs i) (behind i) k).mono_right (sites_subset _ _)
  have hIE := complement_disjoint I O
  have hEP : Disjoint E P := hPO.symm.mono_left Finset.sdiff_subset
  have hIP : Disjoint I P := hPO.symm.mono_left hi
  have hj : Disjoint I (E ∪ P) := Finset.disjoint_union_right.mpr ⟨hIE,hIP⟩
  have same : I ∪ (E ∪ P) = P ∪ O := by
    rw [←Finset.union_assoc,←split_complement hi,Finset.union_comm]
  let coord := prefixCoordinates (H:=H.siteBasis) (obs i) (linkSites H W rad i)
    (linkPrefix_disjoint hw obs behind i) k
  let v := (unionSplit (H:=H.siteBasis) hEP).trans
    ((Equiv.refl _).prodCongr (coord.trans (Equiv.prodComm C B)))
  refine ⟨hj,same,v,?_⟩
  apply Equiv.ext
  intro x
  apply Prod.ext
  · funext a
    change (if h : a.val ∈ I then _ else _) = _
    split <;> rfl
  · rfl

end ExtendibilityPaper.SectionNine.Retraction
