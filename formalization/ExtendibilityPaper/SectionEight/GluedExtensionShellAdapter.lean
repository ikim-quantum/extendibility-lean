import ExtendibilityPaper.SectionEight.GluedExtensionMarkov

/-! Put physical shell-recovery channels into the factor order used by
the two oriented gluing identities, including the relative spectator. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set FiniteSystem MarkovTensor MarkovGluing ImmersedConstraints BoundaryGluingCollar
variable {E X : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] {s : Source H X}
  {L R B C : Set X} (h : s.SeamSplit L R B C)

def reverseSeamEquiv : s.RegionBasis (L ∩ R) ≃ s.RegionBasis C × s.RegionBasis B :=
  castSplit (h.sites_eq.trans (Finset.union_comm _ _)) h.disjoint.symm

def rightOrientedView : s.RegionBasis R ≃ s.RegionBasis (R \ L) × s.RegionBasis (L ∩ R) :=
  castSplit ((s.regionSites_eq_inter_union_sdiff L R).trans (Finset.union_comm _ _))
    (s.disjoint_regionSites_inter_sdiff L R).symm

def leftOrientedView : s.RegionBasis L ≃ s.RegionBasis (L \ R) × s.RegionBasis (L ∩ R) :=
  castSplit (s.regionSites_eq_sdiff_union_inter L R) (s.disjoint_regionSites_sdiff_inter L R)

def leftOrientedViewWith (Z : Type*) : Z × s.RegionBasis L ≃
    (Z × s.RegionBasis (L \ R)) × s.RegionBasis (L ∩ R) :=
  ((Equiv.refl Z).prodCongr (leftOrientedView (s := s) (L := L) (R := R))).trans (Equiv.prodAssoc _ _ _).symm

def forwardShellChannel (F : QChannel (s.RegionBasis B) (s.RegionBasis (L ∩ R))) :
    QChannel (s.RegionBasis B) (s.RegionBasis B × s.RegionBasis C) :=
  (QChannel.reindex (Source.seamEquiv h)).comp F

def backwardShellChannel (G : QChannel (s.RegionBasis C) (s.RegionBasis (L ∩ R))) :
    QChannel (s.RegionBasis C) (s.RegionBasis C × s.RegionBasis B) :=
  (QChannel.reindex (reverseSeamEquiv h)).comp G

private theorem shell_to_forward {S T U : Set X} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hS : s.regionSites S = s.regionSites T ∪ s.regionSites U) (hd : Disjoint (s.regionSites T) (s.regionSites U))
    (hT : T ⊆ S) (F : QChannel (s.RegionBasis T) (s.RegionBasis S)) (θ : QState (Z × s.RegionBasis S))
    (hF : (F.ancilla Z).mapState (((s.restriction hT).ancilla Z).mapState θ) = θ) :
    ForwardRecovers ((QChannel.reindex (castSplit (H := s.localBasis) hS hd)).comp F)
      (relabel ((Equiv.refl Z).prodCongr (castSplit (H := s.localBasis) hS hd)) θ) :=
  QState.ext (recovery_identity_of_deep _ _ (restriction_deep_eq hT hS hd) F θ hF)

theorem forward_of_shell (hB : B ⊆ L ∩ R) (F : QChannel (s.RegionBasis B) (s.RegionBasis (L ∩ R)))
    (ρ : s.RegionState L)
    (hF : let θ := relabel (leftOrientedView (s := s) (R := R)) ρ
      (F.ancilla (s.RegionBasis (L \ R))).mapState
        (((s.restriction hB).ancilla (s.RegionBasis (L \ R))).mapState θ) = θ) :
    ForwardRecovers (forwardShellChannel h F) (relabel (Source.leftEquiv h) ρ) := by
  rw [show Source.leftEquiv h = (leftOrientedView (s := s) (R := R)).trans
      ((Equiv.refl _).prodCongr (Source.seamEquiv h)) from rfl,relabel_trans_eq]
  exact shell_to_forward h.sites_eq h.disjoint hB F _ hF

theorem forward_of_shell_with (hB : B ⊆ L ∩ R) (F : QChannel (s.RegionBasis B) (s.RegionBasis (L ∩ R)))
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × s.RegionBasis L))
    (hF : let θ := relabel (leftOrientedViewWith (s := s) (R := R) Z) ρ
      (F.ancilla (Z × s.RegionBasis (L \ R))).mapState
        (((s.restriction hB).ancilla (Z × s.RegionBasis (L \ R))).mapState θ) = θ) :
    ForwardRecovers (forwardShellChannel h F) (relabel (Source.leftEquivAnc h Z) ρ) := by
  have he : Source.leftEquivAnc h Z = (leftOrientedViewWith (s := s) (R := R) Z).trans
      ((Equiv.refl _).prodCongr (Source.seamEquiv h)) := by apply Equiv.ext; intro x; rfl
  rw [he,relabel_trans_eq]
  exact shell_to_forward h.sites_eq h.disjoint hB F _ hF

theorem backward_of_shell (hC : C ⊆ L ∩ R) (G : QChannel (s.RegionBasis C) (s.RegionBasis (L ∩ R)))
    (σ : s.RegionState R)
    (hG : let θ := relabel (rightOrientedView (s := s) (L := L)) σ
      (G.ancilla (s.RegionBasis (R \ L))).mapState
        (((s.restriction hC).ancilla (s.RegionBasis (R \ L))).mapState θ) = θ) :
    BackwardRecovers (backwardShellChannel h G) (relabel (Source.rightEquiv h) σ) := by
  have he : (Source.rightEquiv h).trans (reverseEndpoints _ _ _).symm =
      (rightOrientedView (s := s) (L := L)).trans ((Equiv.refl _).prodCongr (reverseSeamEquiv h)) := by
    apply Equiv.ext; intro x; rfl
  unfold BackwardRecovers reversed
  rw [←relabel_trans_eq,he,relabel_trans_eq]
  exact shell_to_forward (h.sites_eq.trans (Finset.union_comm _ _)) h.disjoint.symm hC G _ hG

end ExtendibilityPaper.SectionEight
