import ExtendibilityPaper.SectionNine.HairpinSeedGeometryJoinedRoute
import ExtendibilityPaper.SectionNine.HairpinPhysicalRegisters
import ExtendibilityPaper.Quantum.FiniteSystemRelabel

/-! A physical site has one tube register and one register for each
terminal material occurrence over that site. The joined source maps into
them injectively, preserving the local Hilbert basis definitionally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Set FiniteSystem ImmersedConstraints
universe u v w z
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] (t : Source H P)
variable {X : Type z} [TopologicalSpace X] (s : Source H X)

def Index := (j : H.Site) × ({p : P // t.map p=H.position j} ⊕ Unit)
instance : DecidableEq (Index t) := Classical.decEq _
def localBasis (j : Index t) := H.siteBasis j.1
instance (j : Index t) : Fintype (localBasis t j) := inferInstanceAs (Fintype (H.siteBasis j.1))
instance (j : Index t) : DecidableEq (localBasis t j) := inferInstanceAs (DecidableEq (H.siteBasis j.1))

def oldIndex (i : t.Occurrence) : Index t := ⟨i.val.1,Sum.inl ⟨i.val.2,i.property⟩⟩
def physicalIndex (j : H.Site) : Index t := ⟨j,Sum.inr ()⟩

private def value (i : Index t) : P⊕E := match i.2 with
  | .inl p => .inl p.val
  | .inr _ => .inr (H.position i.1)

theorem old_injective : Function.Injective (oldIndex t) := by
  intro i j eq
  apply Subtype.ext
  exact Prod.ext (congrArg Sigma.fst eq) (Sum.inl.inj (congrArg (value t) eq))

theorem physical_injective : Function.Injective (physicalIndex t) := fun _ _ e => congrArg Sigma.fst e

theorem old_ne_physical (i : t.Occurrence) (j : H.Site) : oldIndex t i ≠ physicalIndex t j := by
  intro h
  have he := congrArg (value t) h
  change (Sum.inl i.val.2 : P⊕E)=Sum.inr (H.position j) at he
  contradiction

variable (route : X→P⊕E) (hinj : Function.Injective route)
variable (physical : ∀ x,Sum.elim t.map id (route x)=s.map x)

def occurrence (i : s.Occurrence) : Index t :=
  ⟨i.val.1,match h : route i.val.2 with
    | .inl p => Sum.inl ⟨p,by simpa [h] using (physical i.val.2).trans i.property⟩
    | .inr _ => Sum.inr ()⟩

theorem occurrence_old (i : s.Occurrence) (j : t.Occurrence) (h : route i.val.2=Sum.inl j.val.2)
    (eq : i.val.1=j.val.1) : occurrence t s route physical i=oldIndex t j := by
  rcases i with ⟨⟨a,x⟩,hi⟩
  rcases j with ⟨⟨b,y⟩,hj⟩
  change a=b at eq; subst b
  change route x=Sum.inl y at h
  unfold occurrence oldIndex
  split <;> rename_i hh
  · have ee := Sum.inl.inj (hh.symm.trans h)
    subst y
    rfl
  · exact False.elim (Sum.inr_ne_inl (hh.symm.trans h))

theorem occurrence_physical (i : s.Occurrence) {y : E} (h : route i.val.2=Sum.inr y) :
    occurrence t s route physical i=physicalIndex t i.val.1 := by
  unfold occurrence physicalIndex
  split <;> rename_i hh
  · exact False.elim (Sum.inl_ne_inr (hh.symm.trans h))
  · rfl

private theorem value_occ (i : s.Occurrence) : value t (occurrence t s route physical i)=route i.val.2 := by
  cases h : route i.val.2 with
  | inl p =>
    let j : t.Occurrence := ⟨(i.val.1,p),by simpa [h] using (physical i.val.2).trans i.property⟩
    rw [occurrence_old t s route physical i j h rfl]; rfl
  | inr y =>
    rw [occurrence_physical t s route physical i h]
    exact congrArg Sum.inr ((by simpa [h] using (physical i.val.2).trans i.property : y=H.position i.val.1).symm)

include hinj in
theorem injective : Function.Injective (occurrence t s route physical) := by
  intro i j h
  apply Subtype.ext
  exact Prod.ext (congrArg Sigma.fst h)
    (hinj ((value_occ t s route physical i).symm.trans ((congrArg (value t) h).trans (value_occ t s route physical j))))

variable [CompactSpace X]
def region (Y : Set X) := (s.regionSites Y).image (occurrence t s route physical)

def coordinates (Y : Set X) : s.RegionBasis Y ≃ Basis (localBasis t) (region t s route physical Y) :=
  imageBasisEquiv (localBasis t) _ (injective t s route hinj physical) _

/-- The register channel reads any chosen part of the joined source. -/
def readout (A : Finset (Index t)) (Y : Set X) (h : region t s route physical Y⊆A) :
    QChannel (Basis (localBasis t) A) (s.RegionBasis Y) :=
  (QChannel.reindex (coordinates t s route hinj physical Y).symm).comp (restriction h)

theorem readout_mono {A : Finset (Index t)} {Y Z : Set X} (hy : Y⊆Z) (hz : region t s route physical Z⊆A)
    (ρ : QState (Basis (localBasis t) A)) :
    (s.restriction hy).mapState ((readout t s route hinj physical A Z hz).mapState ρ)=
      (readout t s route hinj physical A Y ((Finset.image_subset_image (s.regionSites_mono hy)).trans hz)).mapState ρ := by
  let e := occurrence t s route physical
  let hf := injective t s route hinj physical
  let hv := s.regionSites_mono hy
  let ρz := restrictState (H:=localBasis t) hz ρ
  let σ := (QChannel.reindex (coordinates t s route hinj physical Z).symm).mapState ρz
  have hs' : (QChannel.reindex (coordinates t s route hinj physical Z)).mapState σ=ρz := by
    apply QState.ext
    ext i j
    change ρz.val _ _=ρz.val _ _
    simp
  have h := restriction_image_relabel (H':=localBasis t) e hf hv σ.val
  change (restriction (H:=localBasis t) (Finset.image_subset_image hv)).toLinearMap
      ((QChannel.reindex (coordinates t s route hinj physical Z)).mapState σ).val =
      (QChannel.reindex (coordinates t s route hinj physical Y)).toLinearMap ((s.restriction hy).mapState σ).val at h
  rw [hs'] at h
  have htr := restrictState_trans (H:=localBasis t) hz (Finset.image_subset_image hv) ρ
  apply QState.ext
  exact (reindex_inverse_apply (coordinates t s route hinj physical Y).symm _).symm.trans
    (congrArg (QChannel.reindex (coordinates t s route hinj physical Y).symm).toLinearMap
      (h.symm.trans (congrArg QState.val htr)))

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.readout_mono do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
