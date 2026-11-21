import ExtendibilityPaper.SectionNine.HairpinPhysicalRegisters

/-! The recovery data at a weak link come from the same physical global
state whose elongated marginal appears in the entropy argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionNine.Hairpin
open Geometry Geometry.MicroRecipe Set FiniteSystem GeometricCircuitRecovery MarkovTensor ExistenceSmallCMI
open Retraction DoubledReadoutRecovery

theorem chain_shortening_data {d : ℕ} (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis)
    {w r micro : ℝ} {p m k : ℕ} (hw : 80≤w) (hr : w<r) (hs : 10≤stride d w)
    (hp : 256 ≤ (p:ℝ)*advance d) (hw64 : 64*(p:ℝ) ≤ w)
    (hg : MicroExtendible H g micro 1) (step : UnitShortening d r w p micro) (hm : 1≤m) (hk : k≤m) :
    let obs := bendSites H (by linarith) hr
    let behind := bendSites_behind (H:=H) (by linarith : 0<w) hr
    let O := outputSites H w r m k
    let P := prefixSites (obs m) (linkSites H w r m) k
    let B := Prefix (fun j => Basis H.siteBasis (linkSites H w r m j)) k
    let C := Basis H.siteBasis (obs m)
    let Z := finalTube d r w (advance d)
    let S := Retraction.tube d r w p (advance d) (((m:ℝ)+2)*w)
    ∃ (I K L : Finset H.Site) (hi : I⊆O) (hIK : Disjoint I K) (hIL : Disjoint I L)
      (hj : Disjoint I ((O \ I) ∪ P)) (hK : K ⊆ (O \ I) ∪ P)
      (v : Basis H.siteBasis ((O \ I) ∪ P) ≃ Basis H.siteBasis (O \ I) × B × C)
      (T : QChannel (Basis H.siteBasis K) (Basis H.siteBasis L)),
      (∀ i, i∈I ↔ -H.position i ∈ Z ∧ (-H.position i) 0 ≤ 5*w/4) ∧
      (∀ i, i∈K ↔ -H.position i ∈ S ∧ 5*w/4 < (-H.position i) 0) ∧
      (∀ i, i∈L ↔ -H.position i ∈ Z ∧ 5*w/4 < (-H.position i) 0) ∧
      relabel (rawLabels (outputCut hi) hj (Equiv.refl _) v) (g.state (I ∪ ((O \ I) ∪ P))) =
        physicalElongated (r:=r) g (by linarith : 0≤w) obs behind m k ∧
      (T.ancilla (Basis H.siteBasis I)).mapState (jointState g hIK) = jointState g hIL := by
  intro obs behind O P B C Z S
  obtain ⟨I,K,L,hi,hIK,hIL,T,hK,hI,hKs,hL,hT⟩ := distal_physical_registers H g hw hr hs hp hw64 hg step hm hk
  obtain ⟨hj,he,v,labels⟩ := canonical_raw_registers (by linarith : 0≤w) obs behind m k hi
  refine ⟨I,K,L,hi,hIK,hIL,hj,hK,v,T,hI,hKs,hL,?_,hT⟩
  exact physicalElongated_raw (by linarith : 0≤w) obs behind m k hj (outputCut hi) (Equiv.refl _) v he labels g

end ExtendibilityPaper.SectionNine.Hairpin
