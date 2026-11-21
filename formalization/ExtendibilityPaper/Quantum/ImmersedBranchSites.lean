import ExtendibilityPaper.Quantum.ImmersedConstraintsReference
import ExtendibilityPaper.Quantum.FiniteLocalAxioms
import ExtendibilityPaper.Quantum.FiniteSystemRelabel

/-!
# Finite physical configurations on one immersed source branch

Pulling a finite physical set onto a chosen ball section keeps exactly the
occurrences on that section. No other source sheet is identified with it.
All four parts of a microscopic configuration are pulled back before its
tensor coordinates are identified with the physical reference coordinates.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints.BallSection

open FiniteSystem FiniteLocalAxioms

universe u v w

variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {center : E} {r : ℝ}

/-- Select just the occurrences on this branch whose physical labels lie in `t`. -/
def pullSites (b : BallSection s center r) (t : Finset H.Site) : Finset s.Occurrence := by
  classical
  exact (s.regionSites b.patch).filter (fun i => i.val.1 ∈ t)

@[simp] theorem mem_pullSites (b : BallSection s center r) (t : Finset H.Site)
    (i : s.Occurrence) : i ∈ b.pullSites t ↔ i.val.2 ∈ b.patch ∧ i.val.1 ∈ t := by
  classical
  simp [pullSites]

theorem pullSites_subset (b : BallSection s center r) (t : Finset H.Site) :
    b.pullSites t ⊆ s.regionSites b.patch := Finset.filter_subset _ _

theorem pullSites_mono (b : BallSection s center r) {t u : Finset H.Site} (h : t ⊆ u) :
    b.pullSites t ⊆ b.pullSites u := by
  intro i hi
  exact (b.mem_pullSites u i).mpr ⟨((b.mem_pullSites t i).mp hi).1,
    h ((b.mem_pullSites t i).mp hi).2⟩

@[simp] theorem pullSites_union (b : BallSection s center r) (t u : Finset H.Site) :
    b.pullSites (t ∪ u) = b.pullSites t ∪ b.pullSites u := by
  ext i
  simp only [mem_pullSites, Finset.mem_union]
  tauto

@[simp] theorem pullSites_inter (b : BallSection s center r) (t u : Finset H.Site) :
    b.pullSites (t ∩ u) = b.pullSites t ∩ b.pullSites u := by
  ext i
  simp only [mem_pullSites, Finset.mem_inter]
  tauto

@[simp] theorem pullSites_sdiff (b : BallSection s center r) (t u : Finset H.Site) :
    b.pullSites (t \ u) = b.pullSites t \ b.pullSites u := by
  ext i
  simp only [mem_pullSites, Finset.mem_sdiff]
  tauto

@[simp] theorem pullSites_empty (b : BallSection s center r) : b.pullSites ∅ = ∅ := by
  ext i
  simp

theorem pullSites_disjoint (b : BallSection s center r) {t u : Finset H.Site}
    (h : Disjoint t u) : Disjoint (b.pullSites t) (b.pullSites u) := by
  apply Finset.disjoint_left.mpr
  intro i ht hu
  exact Finset.disjoint_left.mp h ((b.mem_pullSites t i).mp ht).2
    ((b.mem_pullSites u i).mp hu).2

variable [ProperSpace E]

@[simp] theorem pullSites_ball (b : BallSection s center r) :
    b.pullSites (H.regionSites (Metric.ball center r) Metric.isBounded_ball) =
      s.regionSites b.patch := by
  apply Finset.Subset.antisymm (b.pullSites_subset _)
  intro i hi
  exact (Finset.mem_filter).mpr ⟨hi, (b.physicalLabel ⟨i, hi⟩).property⟩

/-- An exact label-preserving bijection on each admitted physical subregion. -/
def pullOccurrenceEquiv (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    b.pullSites t ≃ t where
  toFun i := ⟨i.val.val.1, ((b.mem_pullSites t i.val).mp i.property).2⟩
  invFun i := ⟨(b.liftPhysical ⟨i.val, ht i.property⟩).val,
    (b.mem_pullSites t _).mpr ⟨
      (s.mem_regionSites b.patch _).mp (b.liftPhysical ⟨i.val, ht i.property⟩).property,
      i.property⟩⟩
  left_inv i := by
    apply Subtype.ext
    exact congrArg (fun j : s.regionSites b.patch => j.val) (b.occurrenceEquiv.left_inv
      ⟨i.val, b.pullSites_subset t i.property⟩)
  right_inv i := by
    apply Subtype.ext
    rfl

@[simp] theorem pullOccurrenceEquiv_label (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (i : b.pullSites t) : (b.pullOccurrenceEquiv t ht i).val = i.val.val.1 := rfl

@[simp] theorem pullOccurrenceEquiv_symm_label (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (i : t) : ((b.pullOccurrenceEquiv t ht).symm i).val.val.1 = i.val := rfl

def pullBasisEquiv (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    Basis s.localBasis (b.pullSites t) ≃ Basis H.siteBasis t :=
  relabelBasis (b.pullOccurrenceEquiv t ht) (fun _ => Equiv.refl _)

def pullToPhysical (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    QChannel (Basis s.localBasis (b.pullSites t)) (Basis H.siteBasis t) :=
  QChannel.reindex (b.pullBasisEquiv t ht)

def pullFromPhysical (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    QChannel (Basis H.siteBasis t) (Basis s.localBasis (b.pullSites t)) :=
  QChannel.reindex (b.pullBasisEquiv t ht).symm

@[simp] theorem pullFromPhysical_pullToPhysical (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (ρ : QState (Basis s.localBasis (b.pullSites t))) :
    (b.pullFromPhysical t ht).mapState ((b.pullToPhysical t ht).mapState ρ) = ρ := by
  apply QState.ext
  exact reindex_inverse_apply (b.pullBasisEquiv t ht).symm ρ.val

@[simp] theorem pullToPhysical_pullFromPhysical (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (ρ : QState (Basis H.siteBasis t)) :
    (b.pullToPhysical t ht).mapState ((b.pullFromPhysical t ht).mapState ρ) = ρ := by
  apply QState.ext
  exact reindex_inverse_apply (b.pullBasisEquiv t ht) ρ.val

/-- The complete pulled-back BCDE configuration on the chosen branch. -/
def pullConfiguration (b : BallSection s center r) (p : Configuration H.Site) :
    Configuration s.Occurrence where
  B := b.pullSites p.B
  C := b.pullSites p.C
  D := b.pullSites p.D
  E := b.pullSites p.E
  disjoint_BC := b.pullSites_disjoint p.disjoint_BC
  disjoint_BD := b.pullSites_disjoint p.disjoint_BD
  disjoint_BE := b.pullSites_disjoint p.disjoint_BE
  disjoint_CD := b.pullSites_disjoint p.disjoint_CD
  disjoint_CE := b.pullSites_disjoint p.disjoint_CE
  disjoint_DE := b.pullSites_disjoint p.disjoint_DE

omit [ProperSpace E] in
@[simp] theorem pullConfiguration_support (b : BallSection s center r)
    (p : Configuration H.Site) : (b.pullConfiguration p).support = b.pullSites p.support := by
  simp [pullConfiguration, Configuration.support]

omit [ProperSpace E] in
@[simp] theorem pullConfiguration_input (b : BallSection s center r)
    (p : Configuration H.Site) : (b.pullConfiguration p).input = b.pullSites p.input := by
  simp [pullConfiguration, Configuration.input]

omit [ProperSpace E] in
@[simp] theorem pullConfiguration_output (b : BallSection s center r)
    (p : Configuration H.Site) : (b.pullConfiguration p).output = b.pullSites p.output := by
  simp [pullConfiguration, Configuration.output]

omit [ProperSpace E] in
theorem pullConfiguration_support_subset (b : BallSection s center r)
    (p : Configuration H.Site) : (b.pullConfiguration p).support ⊆ s.regionSites b.patch := by
  rw [pullConfiguration_support]
  exact b.pullSites_subset _

/-- Selecting physical sites on a branch is the literal restriction to the
corresponding source region, even when another branch meets the same sites. -/
theorem pullSites_regionSites (b : BallSection s center r) (V : Set E)
    (hV : Bornology.IsBounded V) :
    b.pullSites (H.regionSites V hV) = s.regionSites (b.patch ∩ s.map ⁻¹' V) := by
  ext i
  simp only [mem_pullSites, H.mem_regionSites, s.mem_regionSites, Set.mem_inter_iff,
    Set.mem_preimage, i.property]

end ExtendibilityPaper.ImmersedConstraints.BallSection

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullOccurrenceEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullBasisEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullFromPhysical_pullToPhysical,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_pullFromPhysical,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration_support] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
