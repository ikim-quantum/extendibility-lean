import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegister
import ExtendibilityPaper.SectionNine.ShorteningFactors

/-! The joint shortening channel in the actual material/physical register
basis. It tensors the distal operation with the complete untouched store. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Set FiniteSystem ImmersedConstraints DoubledReadoutRecovery Retraction
universe u v w z
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] (t : Source H P)
variable {X : Type z} [TopologicalSpace X] [CompactSpace X] (s : Source H X)
variable (route : X→P⊕E) (hinj : Function.Injective route) (physical : ∀ x,Sum.elim t.map id (route x)=s.map x)
variable (Z : Finset t.Occurrence) {I L : Finset H.Site} (hd : Disjoint I L)

private theorem phys_old (I : Finset H.Site) :
    Disjoint (I.image (physicalIndex t)) (Z.image (oldIndex t)) := by
  apply Finset.disjoint_left.mpr
  intro j hp hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp hb
  exact old_ne_physical t k i he

def storeFactors : Factors (localBasis t) (Basis H.siteBasis I) (Basis t.localBasis Z) (Basis H.siteBasis L) where
  shared := I.image (physicalIndex t)
  left := Z.image (oldIndex t)
  right := L.image (physicalIndex t)
  disjoint_shared_left := phys_old t Z I
  disjoint_shared_right := by
    apply Finset.disjoint_left.mpr
    intro x h h'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h'
    exact Finset.disjoint_left.mp hd hi ((physical_injective t e) ▸ hj)
  disjoint_left_right := (phys_old t Z L).symm
  sharedCoordinates := (imageBasisEquiv (localBasis t) _ (physical_injective t) _).symm
  leftCoordinates := (imageBasisEquiv (localBasis t) _ (old_injective t) _).symm
  rightCoordinates := (imageBasisEquiv (localBasis t) _ (physical_injective t) _).symm

variable {A D B C : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]
variable (cut : A ≃ Basis H.siteBasis I × D) (T : QChannel (D × B × C) (Basis H.siteBasis L))
local notation "fct" => storeFactors t Z hd

/-- All occurrences of the fixed window are read from the one assembled
store. The complementary unobserved registers are traced out. -/
def channel (V : Set X) (hV : region t s route physical V ⊆ (fct).support) :
    QChannel ((Basis t.localBasis Z × A) × B × C) (s.RegionBasis V) :=
  (QChannel.reindex (coordinates t s route hinj physical V).symm).comp (assemble fct cut T hV)

theorem channel_left {V Y : Set X} (hY : Y⊆V) (hV : region t s route physical V⊆(fct).support)
    (h : region t s route physical Y⊆(fct).leftSites) :
    (s.restriction hY).comp (channel t s route hinj physical Z hd cut T V hV) =
      ((QChannel.reindex (coordinates t s route hinj physical Y).symm).comp (leftPatch fct cut h)).comp
        (QChannel.traceRight (Basis t.localBasis Z × A) (B × C)) := by
  apply QChannel.ext
  apply LinearMap.ext
  intro X
  have hm := restriction_image_relabel (H':=localBasis t) (occurrence t s route physical) (injective t s route hinj physical)
    (s.regionSites_mono hY) ((QChannel.reindex (coordinates t s route hinj physical V).symm).toLinearMap
      ((assemble fct cut T hV).toLinearMap X))
  change ((restriction _).toLinearMap ((QChannel.reindex (coordinates t s route hinj physical V)).toLinearMap _)) =
    (QChannel.reindex (coordinates t s route hinj physical Y)).toLinearMap _ at hm
  rw [reindex_inverse_apply] at hm
  have h₁ := congrArg (fun (Φ : QChannel _ _) => Φ.toLinearMap X)
    (assemble_left fct cut T hV (Finset.image_subset_image (s.regionSites_mono hY)) h)
  exact (reindex_inverse_apply (coordinates t s route hinj physical Y).symm _).symm.trans
    (congrArg (QChannel.reindex (coordinates t s route hinj physical Y).symm).toLinearMap (hm.symm.trans h₁))

theorem channel_right {V Y : Set X} (hY : Y⊆V) (hV : region t s route physical V⊆(fct).support)
    (h : region t s route physical Y⊆(fct).rightSites) :
    (s.restriction hY).comp (channel t s route hinj physical Z hd cut T V hV) =
      ((QChannel.reindex (coordinates t s route hinj physical Y).symm).comp (rightPatch fct cut T h)).comp
        (removeOutside (Basis t.localBasis Z) A (B × C)) := by
  apply QChannel.ext
  apply LinearMap.ext
  intro X
  have hm := restriction_image_relabel (H':=localBasis t) (occurrence t s route physical) (injective t s route hinj physical)
    (s.regionSites_mono hY) ((QChannel.reindex (coordinates t s route hinj physical V).symm).toLinearMap
      ((assemble fct cut T hV).toLinearMap X))
  change ((restriction _).toLinearMap ((QChannel.reindex (coordinates t s route hinj physical V)).toLinearMap _)) =
    (QChannel.reindex (coordinates t s route hinj physical Y)).toLinearMap _ at hm
  rw [reindex_inverse_apply] at hm
  have h₁ := congrArg (fun (Φ : QChannel _ _) => Φ.toLinearMap X)
    (assemble_right fct cut T hV (Finset.image_subset_image (s.regionSites_mono hY)) h)
  exact (reindex_inverse_apply (coordinates t s route hinj physical Y).symm _).symm.trans
    (congrArg (QChannel.reindex (coordinates t s route hinj physical Y).symm).toLinearMap (hm.symm.trans h₁))

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.channel_left,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.channel_right] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
