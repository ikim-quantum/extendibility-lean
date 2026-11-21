import ExtendibilityPaper.Quantum.TameRelativeStateFamily
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness

/-!
# Physical coordinates for the common closed fixed collar

Different annular sources use different reference occurrence types. Their
fixed collars have literal physical images and injective physical labels,
so these coordinates identify the joint density on the shared physical B.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.PhysicalFixedCollar
open Geometry Geometry.TameParameterSpace Geometry.TameRelative
open TameStateFamily ImmersedConstraints
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable (H : AmbientSpinSystem.{0,u} (Ambient d)) (F : Reference b R fixed)

def physicalRegion : Set (Ambient d) := F.base.f.map '' F.collar.region

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [T2Space M] in
theorem physicalRegion_bounded : Bornology.IsBounded (physicalRegion F) :=
  (isCompact_range F.base.f.map.contMDiff.continuous).isBounded.subset (image_subset_range _ _)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem physical_injOn : InjOn (originalSource H F.base).map F.collar.region := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  have hh : ClosedFixedNormalCollar.physical F.base fixed x =
      ClosedFixedNormalCollar.physical F.base fixed y :=
    (F.collar.normal_formula x).symm.trans (hxy.trans (F.collar.normal_formula y))
  exact congrArg F.collar.map (F.physical_isEmbedding.injective hh)

/-- Every relative parameter has exactly the same full physical collar. -/
theorem image_collar (p : Region F) :
    p.val.f.map '' (Region.collar F p).region = physicalRegion F := by
  apply Set.Subset.antisymm
  · rintro z ⟨x,hx,hz⟩
    refine ⟨(Region.toReference F p ⟨x,hx⟩).val,
      (Region.toReference F p ⟨x,hx⟩).property,?_⟩
    exact (Region.toReference_physical F p ⟨x,hx⟩).trans hz
  · rintro z ⟨x,hx,hz⟩
    let y := (Region.toReference F p).symm ⟨x,hx⟩
    refine ⟨y.val,y.property,?_⟩
    have hh := Region.toReference_physical F p y
    rw [show Region.toReference F p y = ⟨x,hx⟩ from
      (Region.toReference F p).apply_symm_apply _] at hh
    exact hh.symm.trans hz

abbrev PhysicalBasis := H.RegionBasis (physicalRegion F) (physicalRegion_bounded F)

/-- Physical site labels give the tensor identification of the fixed
reference collar. Its entire depth-R endpoint is retained. -/
def basisEquiv : TameRelativeStateFamily.FixedBasis H F ≃ PhysicalBasis H F :=
  FiniteEmbeddedWitness.basisEquiv (originalSource H F.base) (physical_injOn H F)
    (physicalRegion_bounded F)

def toPhysical : QChannel (TameRelativeStateFamily.FixedBasis H F) (PhysicalBasis H F) :=
  QChannel.reindex (basisEquiv H F)

def fromPhysical : QChannel (PhysicalBasis H F) (TameRelativeStateFamily.FixedBasis H F) :=
  QChannel.reindex (basisEquiv H F).symm

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [T2Space M] in
theorem fromPhysical_toPhysical (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    ((fromPhysical H F).ancilla A).mapState (((toPhysical H F).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (FiniteSystem.reindex_inverse_apply (basisEquiv H F).symm
    (Matrix.bipartiteBlock ρ.val a b)) x) y

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [T2Space M] in
theorem toPhysical_fromPhysical (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × PhysicalBasis H F)) :
    ((toPhysical H F).ancilla A).mapState (((fromPhysical H F).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (FiniteSystem.reindex_inverse_apply (basisEquiv H F)
    (Matrix.bipartiteBlock ρ.val a b)) x) y

end ExtendibilityPaper.PhysicalFixedCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PhysicalFixedCollar.physicalRegion_bounded,
      ``ExtendibilityPaper.PhysicalFixedCollar.physical_injOn,
      ``ExtendibilityPaper.PhysicalFixedCollar.image_collar,
      ``ExtendibilityPaper.PhysicalFixedCollar.basisEquiv,
      ``ExtendibilityPaper.PhysicalFixedCollar.fromPhysical_toPhysical,
      ``ExtendibilityPaper.PhysicalFixedCollar.toPhysical_fromPhysical] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
