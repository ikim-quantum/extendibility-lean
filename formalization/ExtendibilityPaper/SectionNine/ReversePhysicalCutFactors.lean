import ExtendibilityPaper.SectionNine.ReversePhysicalOccurrenceSplit
import ExtendibilityPaper.SectionNine.ReversePhysicalExclusiveSites
import ExtendibilityPaper.SectionNine.ReversePhysicalIncomingSites

/-! Locate the active sites of the marked Section 8 seam in the original
bridge and split off all pass-through sites by their occurrence labels. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set SectionEight SectionEight.BoundaryQuantum
variable {E L B X O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement ls bs xs VL WL VB WB V W r) (e : SourceEmbedding bs os) (K : Set B)

def cutActive := K ∩ g.eR.map ⁻¹' g.C
local notation "M" => (cutActive g K)
local notation "ret" => (g.eR.map '' K)
local notation "oldK" => (os.regionSites (e.map '' K))
local notation "oldA" => (os.regionSites (e.map '' M))
local notation "rest" => (xs.RegionBasis (ret \ g.C))

theorem cutActive_image (hC : g.C⊆ret) : g.eR.map '' M = g.C := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy.2
  · intro hx
    obtain ⟨y,hy,rfl⟩ := hC hx
    exact ⟨y,⟨hy,hx⟩,rfl⟩

/-- The original active set is induced by the marked seam. Both factor
equivalences are constructed from the source embeddings and fixed labels. -/
theorem cut_factor_labels (hC : g.C⊆ret) :
    let hA : oldA⊆oldK := os.regionSites_mono (image_mono (inter_subset_left (t:=g.eR.map ⁻¹' g.C)))
    ∃ (active : Basis os.localBasis oldA ≃ xs.RegionBasis g.C)
      (pass : Basis os.localBasis (oldK \ oldA) ≃ rest),
      ((e.basisEquiv K).symm.trans (g.eR.basisEquiv K)).trans (retainedInputCoordinates g hC) =
        (seamSplit os.localBasis oldK oldA hA).trans (Equiv.prodCongr active pass) := by
  have hp : K=M∪(K \ M) := by
    ext z
    change z∈K ↔ z∈(K∩g.eR.map ⁻¹' g.C)∪(K \ (K∩g.eR.map ⁻¹' g.C))
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]; tauto
  have hs : Disjoint M (K \ M) := Set.disjoint_left.mpr fun _ h k => k.2 h
  have hA := cutActive_image g K hC
  have hJ : g.eR.map '' (K \ M)=ret \ g.C := by rw [Set.image_sdiff g.eR.injective,hA]
  have hD : oldK \ oldA=os.regionSites (e.map '' (K \ M)) := by rw [Set.image_sdiff e.injective,os.regionSites_sdiff]
  let a := ((e.basisEquiv M).symm.trans (g.eR.basisEquiv M)).trans
    (basisCast (congrArg xs.regionSites hA))
  let b := ((basisCast hD).trans ((e.basisEquiv (K \ M)).symm.trans (g.eR.basisEquiv (K \ M)))).trans
    (basisCast (congrArg xs.regionSites hJ))
  refine ⟨a,b,?_⟩
  have h := cut_sheet_split e g.eR hp hs
  apply Equiv.ext
  intro u
  have hu := Equiv.congr_fun h u
  apply Prod.ext
  · funext i
    let j : xs.regionSites (g.eR.map '' M) := ⟨i.val,hA.symm ▸ i.property⟩
    exact congrArg (fun t => t.1 j) hu
  · funext i
    let j : xs.regionSites (g.eR.map '' (K \ M)) := ⟨i.val,hJ.symm ▸ i.property⟩
    exact congrArg (fun t => t.2 j) hu

private theorem amplified_reindex_input {A B T Z D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
    (active : A≃B) (pass : T≃Z) (attach : QChannel B D) (ξ : QState (A×T)) :
    relabel (Equiv.prodCongr (Equiv.refl D) pass)
      ((amplifyLeft (attach.comp (QChannel.reindex active))).mapState ξ) =
    (amplifyLeft attach).mapState (relabel (Equiv.prodCongr active pass) ξ) := by
  apply QState.ext
  ext ⟨d,z⟩ ⟨d',z'⟩
  rfl

/-- Section 8 produces a cap on exactly its old seam sites.  The unused
bridge sites pass through unchanged under a constructed site relabeling. -/
theorem MarkedEndOutput.old_seam_readout (hK : K⊆VB) (hC : g.C⊆ret)
    (free : Disjoint (xs.regionSites (g.eL.map '' VL)) (xs.regionSites (g.eR.map '' VB)))
    {OW : Set O} (hbW : e.map '' WB⊆OW) (η : os.RegionState OW)
    {D : Set E} (hD : Bornology.IsBounded D) (P : Type*) [Fintype P] [DecidableEq P]
    (ψ : QState (P × H.RegionBasis D hD)) (hW : InjOn ls.map WL) (hWD : ls.map '' WL⊆D)
    (Φ : QChannel (xs.RegionBasis g.B) (xs.RegionBasis g.B × xs.RegionBasis g.C))
    (outcome : MarkedEndOutput g free (g.eL.map '' VL ∪ ret) hD P ψ hW hWD
      ((e.pullback hbW).mapState η) Φ) :
    let hA : oldA⊆oldK := os.regionSites_mono (image_mono (inter_subset_left (t:=g.eR.map ⁻¹' g.C)))
    let hOW := (image_mono (hK.trans (g.deepR.trans g.intoR))).trans hbW
    let V₀ := g.eL.map '' VL ∪ ret
    let cap := ((FiniteEmbeddedWitness.toSource ls hW hD hWD).ancilla P).mapState ψ
    let attach := fromVisibleLeft Φ (relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P cap))
    ∃ (active : Basis os.localBasis oldA ≃ xs.RegionBasis g.C)
      (pass : Basis os.localBasis (oldK \ oldA) ≃ rest)
      (hi : InjOn xs.map V₀) (hd : xs.map '' V₀⊆D),
      relabel (Equiv.prodCongr (Equiv.refl _) pass)
        ((amplifyLeft (attach.comp (QChannel.reindex active))).mapState
          (relabel (seamSplit os.localBasis oldK oldA hA) ((os.restriction hOW).mapState η))) =
      groupLeft (groupLeft (relabel ((retained_parts g free hC (image_mono hK)).withSpectator xs.localBasis P)
        (((FiniteEmbeddedWitness.toSource xs hi hD hd).ancilla P).mapState ψ))) := by
  obtain ⟨active,pass,he⟩ := cut_factor_labels g e K hC
  obtain ⟨hi,hd,hout⟩ := MarkedEndOutput.retained_on_original g hK free hC e hbW η hD P ψ hW hWD Φ outcome
  refine ⟨active,pass,hi,hd,?_⟩
  apply (amplified_reindex_input active pass _ _).trans
  apply Eq.trans _ hout
  apply congrArg (amplifyLeft _).mapState
  exact congrArg (fun i => relabel i ((os.restriction ((image_mono (hK.trans (g.deepR.trans g.intoR))).trans hbW)).mapState η)) he.symm

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.cut_factor_labels,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.MarkedEndOutput.old_seam_readout] do
   for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
