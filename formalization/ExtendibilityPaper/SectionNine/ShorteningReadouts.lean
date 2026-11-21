import ExtendibilityPaper.SectionNine.ShorteningSites
import ExtendibilityPaper.SectionNine.ShorteningDistal
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.SectionNine.SeedMatching

/-! Assemble the long-bridge channel and all of its ball readouts from
matched finite-site presentations of the cap, proximal sites and distal tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Geometry Hairpin MarkovTensor FiniteSystem DoubledReadoutRecovery ImmersedConstraints
variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
variable {U : Set (Hairpin.Ambient d)} (hU : Bornology.IsBounded U) (g : GlobalState H.siteBasis)
variable {r R : ℝ} (hr : r≤R)
variable {A B C D E Z : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
variable {I J K L : Finset H.Site} (hj : Disjoint I J) (hl : Disjoint I L) (hk : K⊆J)
variable (u : Basis H.siteBasis I ≃ D) (v : Basis H.siteBasis J ≃ E × B × C)
variable (cut : A ≃ D × E) (f : Factors s.localBasis D Z (Basis H.siteBasis L))
variable {Out : Set P} (emb : InjOn s.map Out) (hOut : s.map '' Out ⊆ U)
variable (he : f.rightSites = s.regionSites Out)
variable (hphys : H.regionSites (s.map '' Out) (hU.subset hOut) = I ∪ L)
variable (labels : ((unionSplit hl).trans (u.prodCongr (Equiv.refl _))).trans
    (f.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he)) =
    (DoubledReadoutRecovery.basisCast hphys).symm.trans (FiniteEmbeddedWitness.basisEquiv s emb (hU.subset hOut)).symm)
variable (T : QChannel (Basis H.siteBasis K) (Basis H.siteBasis L))
variable (hT : (T.ancilla (Basis H.siteBasis I)).mapState (siteJoint g (hj.mono_right hk)) = siteJoint g hl)

private theorem global_cast {i j : Finset H.Site} (heq : i=j) :
    (QChannel.reindex (DoubledReadoutRecovery.basisCast heq).symm).mapState (g.state j) = g.state i := by
  subst j; rfl

include hr hT labels in
/-- On the embedded shortened tube, the actual assembled channel reads
the original physical reference on every ball section. -/
theorem rightPatch_reference {W : Set P} (q : ReferenceQuery s U W R r) (h : q.branch.patch ⊆ Out) :
    (rightPatch f cut (feedDistal v hk T) (show s.regionSites q.branch.patch ⊆ f.rightSites from
      he ▸ s.regionSites_mono h)).mapState (relabel (rawLabels cut hj u v) (g.state (I ∪ J))) =
      q.branch.reference (BallDataOn.ofFiniteState hU (g.state (H.regionSites U hU))) hr q.data_admitted := by
  let ρ := relabel (rawLabels cut hj u v) (g.state (I ∪ J))
  let τ := (tubeOperation cut (feedDistal v hk T)).mapState ρ
  let ξ := (FiniteEmbeddedWitness.toSource s emb hU hOut).mapState (g.state (H.regionSites U hU))
  have hξ : (QChannel.reindex (f.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he))).mapState τ = ξ := by
    dsimp only [τ,ρ]
    rw [tube_on_global cut g hj hl hk u v T hT]
    change (QChannel.reindex (((unionSplit hl).trans (u.prodCongr (Equiv.refl _))).trans
      (f.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he)))).mapState (g.state (I ∪ L)) = _
    rw [labels]
    change (FiniteEmbeddedWitness.fromPhysical s emb _).mapState
      ((QChannel.reindex (DoubledReadoutRecovery.basisCast hphys).symm).mapState _) =
        (FiniteEmbeddedWitness.fromPhysical s emb _).mapState
          ((H.restriction _ _ hOut).mapState _)
    rw [global_cast g hphys]
    exact congrArg _ (g.consistent (H.regionSites_mono (hU.subset hOut) hU hOut)).symm
  have hc := FiniteEmbeddedWitness.toSource_isConsistent s emb hU hOut (g.state (H.regionSites U hU)) hr
  let qq : ReferenceQuery s U Out R r := ⟨q.center,q.branch,h,q.data_admitted⟩
  have hh : (s.restriction h).mapState ξ = _ := hc qq
  refine Eq.trans ?_ hh
  rw [←hξ]
  apply QState.ext
  exact (restriction_basisCast he (he ▸ s.regionSites_mono h) (s.regionSites_mono h)
    ((QChannel.reindex f.rightCoordinates'.symm).toLinearMap τ.val)).symm

variable {Prot Orig W Wx A12 : Set P} (hW : W⊆Wx) (hA : A12⊆W)
variable (old : Factors s.localBasis A Z B) (hV : old.support ⊆ s.regionSites Orig)
variable {S : Finset s.Occurrence} (hs : old.leftSites = f.leftSites ∪ S)
variable (hd : Disjoint f.leftSites S) (e : Basis s.localBasis S ≃ E)
variable (capLabels : old.leftCoordinates'.trans (cutLabels cut) =
    (DoubledReadoutRecovery.basisCast hs).trans ((unionSplit hd).trans (f.leftCoordinates'.prodCongr e)))

include hT labels capLabels in
/-- A single full channel produces all the readouts of Lemma 9.11. Its
seed inputs are the already-established common AB marginal and consistency
of the transported visible witness. The anchor is its joint annulus marginal. -/
def readouts_from_matched_sites (τ : s.RegionState Orig)
    (hτ : IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hU (g.state (H.regionSites U hU))) Orig r hr τ)
    (Aold : A12 ⊆ Orig)
    (matching : (removeOutside Z A B).mapState (TransportedSeed.truncate old hV τ) =
      marginalAB (relabel (rawLabels cut hj u v) (g.state (I ∪ J))))
    (hhost : s.regionSites Wx ⊆ f.support) (cover : Wx ⊆ Prot ∪ Out)
    (hPO : Prot ⊆ Orig) (hPL : s.regionSites Prot ⊆ f.leftSites) (hAP : A12 ⊆ Prot)
    {a b : ℝ} (gap : 2*r≤b-a) (seam : ∀ x∈frontier Out, x∈Wx → s.map x 0 ≤ a)
    (hprotected : ∀ x∈Out, x∈Wx → s.map x 0 < b → x∈Prot) :
    HairpinReadouts s (BallDataOn.ofFiniteState hU (g.state (H.regionSites U hU))) hW hr hA
      (exists_joint_anchor s A12 ((s.restriction Aold).mapState τ)).choose
      (relabel (rawLabels cut hj u v) (g.state (I ∪ J))) (TransportedSeed.truncate old hV τ) := by
  let Φ := feedDistal v hk T
  refine ⟨matching,assemble f cut Φ hhost,?_,?_⟩
  · let ha := (s.regionSites_mono hAP).trans hPL
    refine ⟨leftPatch f cut ha,assemble_left f cut Φ hhost (s.regionSites_mono (hA.trans hW)) ha,?_⟩
    rw [leftPatch_on_seed f old cut hV hs hd e capLabels]
    exact (exists_joint_anchor s A12 ((s.restriction Aold).mapState τ)).choose_spec.symm
  · intro q
    rcases query_dichotomy_of_collar s q cover gap seam hprotected with h|h
    · left
      let ha := (s.regionSites_mono h).trans hPL
      refine ⟨leftPatch f cut ha,assemble_left f cut Φ hhost (s.regionSites_mono q.patch_subset) ha,?_⟩
      rw [leftPatch_on_seed f old cut hV hs hd e capLabels]
      exact hτ ⟨q.center,q.branch,h.trans hPO,q.data_admitted⟩
    · right
      let ha : s.regionSites q.branch.patch ⊆ f.rightSites := he ▸ s.regionSites_mono h
      exact ⟨rightPatch f cut Φ ha,assemble_right f cut Φ hhost (s.regionSites_mono q.patch_subset) ha,
        rightPatch_reference s hU g hr hj hl hk u v cut f emb hOut he hphys labels T hT q h⟩

open Geometry.MicroRecipe
variable (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {reach : ℝ} (hreach₀ : 0<reach)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-reach) reach))

include labels capLabels hreach₀ hinj hk in
/-- The readouts required by Theorem 9.11 with the shortening channel
itself compiled from the capped disk. K and L are specified by membership
in the explicit distal input and output tubes. -/
theorem physical_readouts_of_shortening {rad w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hg : MicroExtendible H g micro 1) (hcurv : F.toImmersedRegion.CurvatureBound ν reach)
    (hreach : w/10 ≤ reach) (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d rad w p (advance d) (3*w+w/p)))
    (hI : ∀ i∈I, H.position i 0 ≤ 5*w/4)
    (hK : ∀ i, i∈K ↔ H.position i ∈ tube d rad w p (advance d) (((n:ℝ)+1)*w) ∧ 5*w/4 < H.position i 0)
    (hL : ∀ i, i∈L ↔ H.position i ∈ finalTube d rad w (advance d) ∧ 5*w/4 < H.position i 0)
    (τ : s.RegionState Orig)
    (hτ : IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hU (g.state (H.regionSites U hU))) Orig r hr τ)
    (Aold : A12 ⊆ Orig)
    (matching : (removeOutside Z A B).mapState (TransportedSeed.truncate old hV τ) =
      marginalAB (relabel (rawLabels cut hj u v) (g.state (I ∪ J))))
    (hhost : s.regionSites Wx ⊆ f.support) (cover : Wx ⊆ Prot ∪ Out)
    (hPO : Prot ⊆ Orig) (hPL : s.regionSites Prot ⊆ f.leftSites) (hAP : A12 ⊆ Prot)
    {a b : ℝ} (gap : 2*r≤b-a) (seam : ∀ x∈frontier Out, x∈Wx → s.map x 0 ≤ a)
    (hprotected : ∀ x∈Out, x∈Wx → s.map x 0 < b → x∈Prot) :
    Nonempty (HairpinReadouts s (BallDataOn.ofFiniteState hU (g.state (H.regionSites U hU))) hW hr hA
      (exists_joint_anchor s A12 ((s.restriction Aold).mapState τ)).choose
      (relabel (rawLabels cut hj u v) (g.state (I ∪ J))) (TransportedSeed.truncate old hV τ)) := by
  obtain ⟨V,hV'⟩ := shortening_on_sites F ν hreach₀ hinj g hn hg hcurv hreach hp hw hμ hμ'
    complete (hj.mono_right hk) hl hI hK hL
  exact ⟨readouts_from_matched_sites s hU g hr hj hl hk u v cut f emb hOut he hphys labels V hV'
    hW hA old hV hs hd e capLabels τ hτ Aold matching hhost cover hPO hPL hAP gap seam hprotected⟩

end ExtendibilityPaper.SectionNine.Retraction
