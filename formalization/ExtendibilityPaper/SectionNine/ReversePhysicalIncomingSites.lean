import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedEndReadout
import ExtendibilityPaper.Quantum.ImmersedSourcePullback

/-! Tracing the unused bridge sites in the split input of a cap channel
is precisely pullback of the original bridge witness to the retained
source material, using its actual occurrence labels. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
set_option quotPrecheck false
open Set Topology Matrix
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight SectionEight.BoundaryQuantum FiniteSystem ImmersedConstraints MarkovTensor
variable {Ω : Type*} [DecidableEq Ω] (H₀ : Ω→Type*) [∀i,Fintype (H₀ i)] [∀i,DecidableEq (H₀ i)]
variable {S T C D J : Finset Ω}

theorem split_restrict_right_op (full : S=C∪D) (keep : T=C∪J) (hd : Disjoint C D) (hj : J⊆D)
    (hTS : T⊆S) (ξ : Operator (Basis H₀ S)) :
    (QChannel.reindex (castSplit keep (hd.mono_right hj))).toLinearMap
      ((restriction (H:=H₀) hTS).toLinearMap ξ) =
      ((restriction (H:=H₀) hj).ancilla (Basis H₀ C)).toLinearMap
        ((QChannel.reindex (castSplit full hd)).toLinearMap ξ) := by
  have hdiff : S \ T = D \ J := by
    rw [full,keep]
    ext i
    have h : i ∈ C → i ∉ D := fun hc => Finset.disjoint_left.mp hd hc
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  let eq := basisCast (H:=H₀) hdiff
  have paste_eq (c : Basis H₀ C) (j : Basis H₀ J) (z : Basis H₀ (D \ J)) :
      paste hTS ((castSplit keep (hd.mono_right hj)).symm (c,j)) (eq.symm z)=
        (castSplit full hd).symm (c,paste hj j z) := by
    funext i
    by_cases hc : i.val∈C
    · have ht : i.val∈T := keep ▸ Finset.mem_union_left _ hc
      simp [paste,castSplit,basisCast,unionSplit,hc,ht]
    · by_cases hj' : i.val∈J
      · have ht : i.val∈T := keep ▸ Finset.mem_union_right _ hj'
        simp [paste,castSplit,basisCast,unionSplit,hc,ht,hj']
      · have ht : i.val∉T := fun hm => (Finset.mem_union.mp (keep ▸ hm)).elim hc hj'
        simp [paste,castSplit,basisCast,unionSplit,eq,hc,ht,hj']
  ext ⟨c,j⟩ ⟨c',j'⟩
  change (∑ z, ξ (paste hTS ((castSplit keep (hd.mono_right hj)).symm (c,j)) z)
    (paste hTS ((castSplit keep (hd.mono_right hj)).symm (c',j')) z)) =
    ∑ z : Basis H₀ (D \ J), ξ ((castSplit full hd).symm (c,paste hj j z))
      ((castSplit full hd).symm (c',paste hj j' z))
  rw [←Equiv.sum_comp eq.symm]
  apply Finset.sum_congr rfl
  intro z _
  rw [paste_eq,paste_eq]

theorem split_restrict_right (full : S=C∪D) (keep : T=C∪J) (hd : Disjoint C D) (hj : J⊆D)
    (hTS : T⊆S) (ξ : QState (Basis H₀ S)) :
    relabel (castSplit keep (hd.mono_right hj)) (restrictState hTS ξ) =
      ((restriction (H:=H₀) hj).ancilla (Basis H₀ C)).mapState (relabel (castSplit full hd) ξ) := by
  exact QState.ext (split_restrict_right_op H₀ full keep hd hj hTS ξ.val)

variable {E L B X O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement ls bs xs VL WL VB WB V W r)
local notation "CR" => (g.eR.map '' VB)
local notation "D₀" => xs.regionSites (CR \ g.C)
variable {K : Set B} (hK : K⊆VB)
local notation "ret" => (g.eR.map '' K)
local notation "D₁" => xs.regionSites (ret \ g.C)

/-- Input coordinates of the reduced single-end channel. -/
def retainedInputCoordinates (hC : g.C⊆ret) :
    xs.RegionBasis ret ≃ xs.RegionBasis g.C × Basis xs.localBasis D₁ :=
  castSplit (by
    ext i
    have h := @hC i.val.2
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff]; tauto)
    (Finset.disjoint_left.mpr fun i hi hj => ((xs.mem_regionSites _ i).mp hj).2 ((xs.mem_regionSites _ i).mp hi))

theorem preserved_input_is_original (hC : g.C⊆ret) (e : SourceEmbedding bs os) {OW : Set O}
    (hbW : e.map '' WB⊆OW) (η : os.RegionState OW) :
    let hKD := (xs.regionSites_mono (Set.sdiff_subset_sdiff_left (image_mono hK)))
    let hKO := (image_mono (hK.trans (g.deepR.trans g.intoR))).trans hbW
    ((restriction (H:=xs.localBasis) hKD).ancilla (xs.RegionBasis g.C)).mapState
      (relabel g.rightCoordinates (g.rightVisible ((e.pullback hbW).mapState η))) =
    relabel (retainedInputCoordinates g hC) ((g.eR.toTarget K).mapState ((e.pullback hKO).mapState η)) := by
  have hCeq : xs.regionSites CR=xs.regionSites g.C∪D₀ := by
    ext i
    have hc := @g.C_visible i.val.2
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff]; tauto
  have hKeq : xs.regionSites ret=xs.regionSites g.C∪D₁ := by
    ext i
    have hc := @hC i.val.2
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff]; tauto
  have hdis : Disjoint (xs.regionSites g.C) D₀ := Finset.disjoint_left.mpr
    fun i hi hj => ((xs.mem_regionSites _ i).mp hj).2 ((xs.mem_regionSites _ i).mp hi)
  let ξ := g.rightVisible ((e.pullback hbW).mapState η)
  have h := split_restrict_right xs.localBasis hCeq hKeq hdis
    (xs.regionSites_mono (Set.sdiff_subset_sdiff_left (image_mono hK)))
    (xs.regionSites_mono (image_mono hK)) ξ
  apply h.symm.trans
  apply congrArg (relabel (retainedInputCoordinates g hC))
  change (xs.restriction (image_mono hK)).mapState ((g.eR.toTarget VB).mapState _) = _
  rw [g.eR.restriction_toTarget_state,bs.restriction_trans] <;> try exact hK
  apply congrArg (g.eR.toTarget K).mapState
  exact QState.ext (e.restriction_pullback (hK.trans (g.deepR.trans g.intoR)) hbW η.val)

/-- On the retained annulus the channel acts on an actual marginal of
the original uncut bridge witness.  All input and output identifications
are induced by the two source embeddings and the marked cut. -/
theorem MarkedEndOutput.retained_on_original
    (free : Disjoint (xs.regionSites (g.eL.map '' VL)) (xs.regionSites CR))
    (hC : g.C⊆ret) (e : SourceEmbedding bs os) {OW : Set O}
    (hbW : e.map '' WB⊆OW) (η : os.RegionState OW)
    {D : Set E} (hD : Bornology.IsBounded D) (P : Type*) [Fintype P] [DecidableEq P]
    (ψ : QState (P × H.RegionBasis D hD)) (hW : InjOn ls.map WL) (hWD : ls.map '' WL⊆D)
    (Φ : QChannel (xs.RegionBasis g.B) (xs.RegionBasis g.B × xs.RegionBasis g.C))
    (outcome : MarkedEndOutput g free (g.eL.map '' VL ∪ ret) hD P ψ hW hWD
      ((e.pullback hbW).mapState η) Φ) :
    let visible := g.eL.map '' VL ∪ ret
    let hKO := (image_mono (hK.trans (g.deepR.trans g.intoR))).trans hbW
    let cap := ((FiniteEmbeddedWitness.toSource ls hW hD hWD).ancilla P).mapState ψ
    let attach := fromVisibleLeft Φ (relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P cap))
    ∃ (hi : InjOn xs.map visible) (hd : xs.map '' visible⊆D),
      (amplifyLeft attach).mapState (relabel (retainedInputCoordinates g hC)
        ((g.eR.toTarget K).mapState ((e.pullback hKO).mapState η))) =
      groupLeft (groupLeft (relabel ((retained_parts g free hC (image_mono hK)).withSpectator xs.localBasis P)
        (((FiniteEmbeddedWitness.toSource xs hi hD hd).ancilla P).mapState ψ))) := by
  obtain ⟨hi,hd,heq⟩ := MarkedEndOutput.retained g free hC (image_mono hK) hD P ψ hW hWD
    ((e.pullback hbW).mapState η) Φ outcome
  refine ⟨hi,hd,?_⟩
  rw [←preserved_input_is_original g hK hC e hbW η]
  exact heq

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.preserved_input_is_original,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.MarkedEndOutput.retained_on_original] do
   for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
