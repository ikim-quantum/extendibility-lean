import ExtendibilityPaper.Geometry.ClosedFixedNormalCollar
import ExtendibilityPaper.Geometry.FixedBoundaryNormalFamily
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut

/-! Parameters for relative transport at whole fixed boundary components.
The reference contains the full closed radius-R collar and its physical
embedding. A new tame parameter fixes only boundary positions and normals.
Its entire closed source collar is constructed from the genuine geometry.
Boundary-stationary connected families acquire normal agreement by continuity. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameRelative
open TameParameterSpace WorkingCollar
universe v w uX
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

structure Reference (b : SmoothBoundary d M N) (R : ℝ) (fixed : Set N) where
  base : Point b R
  fixed_clopen : IsClopen fixed
  collar : ClosedFixedNormalCollar base fixed
  physical_isEmbedding : IsEmbedding (ClosedFixedNormalCollar.physical base fixed)

variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}

/-- Only fixed boundary positions and normals are constrained; the original
interior is allowed to move. -/
abbrev Region (F : Reference b R fixed) :=
  {p : Point b R //
    (∀ n ∈ fixed, p.f.map (b.inclusion n) = F.base.f.map (b.inclusion n)) ∧
    EqOn p.normal.map F.base.normal.map fixed}

namespace Region
variable (F : Reference b R fixed)
def basePoint : Region F := ⟨F.base,fun _ _ => rfl,fun _ _ => rfl⟩

theorem boundary_eq (p : Region F) (n : N) (hn : n ∈ fixed) :
    p.val.f.map (b.inclusion n) = F.base.f.map (b.inclusion n) := p.property.1 n hn

theorem normal_eq (p : Region F) (n : N) (hn : n ∈ fixed) :
    p.val.normal.map n = F.base.normal.map n := p.property.2 hn

theorem physical_eq (p : Region F) :
    ClosedFixedNormalCollar.physical p.val fixed =
      ClosedFixedNormalCollar.physical F.base fixed := by
  funext z
  unfold ClosedFixedNormalCollar.physical
  rw [boundary_eq F p z.1.val z.1.property, normal_eq F p z.1.val z.1.property]

theorem physical_isEmbedding (p : Region F) :
    IsEmbedding (ClosedFixedNormalCollar.physical p.val fixed) := by
  rw [physical_eq F p]
  exact F.physical_isEmbedding

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]

def collar (p : Region F) : ClosedFixedNormalCollar p.val fixed :=
  p.val.closedFixedNormalCollar fixed

theorem collar_injective (p : Region F) : Function.Injective (collar F p).map :=
  (collar F p).map_injective_of_physical (physical_isEmbedding F p).injective

theorem collar_isEmbedding (p : Region F) : IsEmbedding (collar F p).map :=
  (collar F p).map_isEmbedding_of_physical (physical_isEmbedding F p)

def parameterEquiv (p : Region F) :
    fixed × Icc (0 : ℝ) R ≃ (collar F p).region :=
  Equiv.ofInjective (collar F p).map (collar_injective F p)

def referenceParameterEquiv : fixed × Icc (0 : ℝ) R ≃ F.collar.region :=
  Equiv.ofInjective F.collar.map
    (F.collar.map_injective_of_physical F.physical_isEmbedding.injective)

/-- Exact reference coordinates retain the boundary source label and closed depth. -/
def toReference (p : Region F) : (collar F p).region ≃ F.collar.region :=
  (parameterEquiv F p).symm.trans (referenceParameterEquiv F)

@[simp] theorem toReference_parameter (p : Region F) (z : fixed × Icc (0 : ℝ) R) :
    toReference F p (parameterEquiv F p z) = referenceParameterEquiv F z := by
  simp only [toReference,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem toReference_physical (p : Region F) (x : (collar F p).region) :
    F.base.f.map (toReference F p x).val = p.val.f.map x.val := by
  obtain ⟨z,rfl⟩ := (parameterEquiv F p).surjective x
  rw [toReference_parameter]
  change F.base.f.map (F.collar.map z) = p.val.f.map ((collar F p).map z)
  rw [F.collar.normal_formula, (collar F p).normal_formula,
    boundary_eq F p z.1.val z.1.property, normal_eq F p z.1.val z.1.property]

theorem collar_subset_selectedDeep (p : Region F) (k : ℝ) (hkR : k ≤ R) :
    (collar F p).region ⊆ selectedDeepOriginal p.val.collar fixed k :=
  closed_fixed_collar_subset_selectedDeepOriginal p.val.collar fixed F.fixed_clopen.isClosed
    p.val.positive k hkR (collar F p).map (collar F p).continuous_map
    (collar F p).agrees_inner

end Region

namespace Reference
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable (F : Reference b R fixed)
variable {X : Type uX} [TopologicalSpace X]

def liftFamily (f : X → Point b R)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).f.map (b.inclusion n) = F.base.f.map (b.inclusion n))
    (hnormal : ∀ x, EqOn (f x).normal.map F.base.normal.map fixed) : X → Region F :=
  fun x => ⟨f x,hfixed x,hnormal x⟩

omit [CompactSpace M] [T2Space M] in
theorem continuous_liftFamily (f : X → Point b R) (hf : Continuous f)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).f.map (b.inclusion n) = F.base.f.map (b.inclusion n))
    (hnormal : ∀ x, EqOn (f x).normal.map F.base.normal.map fixed) :
    Continuous (F.liftFamily f hfixed hnormal) := hf.subtype_mk _

omit [CompactSpace M] [T2Space M] in
theorem normal_eq_of_boundary_fixed [PreconnectedSpace X]
    (f : X → Point b R) (hf : Continuous f) (x₀ : X) (hbase : f x₀ = F.base)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).f.map (b.inclusion n) = F.base.f.map (b.inclusion n)) :
    ∀ x, EqOn (f x).normal.map F.base.normal.map fixed := by
  intro x n hn
  have he := Point.normal_eq_of_fixed_boundary f isPreconnected_univ hf.continuousOn
    (mem_univ x₀) (mem_univ x) F.fixed_clopen.isOpen
    (fun q _ n hn => by simpa only [hbase] using hfixed q n hn) hn
  exact he.trans (congrArg (fun p : Point b R => p.normal.map n) hbase)

omit [CompactSpace M] [T2Space M] in
/-- Connected families fixing only the boundary positions lift to the actual
relative parameter space, with normals and full closed collars derived. -/
theorem covers_fixed_boundary_family [PreconnectedSpace X]
    (f : X → Point b R) (hf : Continuous f) (x₀ : X) (hbase : f x₀ = F.base)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).f.map (b.inclusion n) = F.base.f.map (b.inclusion n)) :
    ∃ g : X → Region F, Continuous g ∧ ∀ x, (g x).val = f x := by
  let hn := F.normal_eq_of_boundary_fixed f hf x₀ hbase hfixed
  exact ⟨F.liftFamily f hfixed hn,F.continuous_liftFamily f hf hfixed hn,fun _ => rfl⟩

def CoversFixedBoundaryFamilies : Prop :=
  ∀ (X : Type uX) [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → Point b R), Continuous f → ∀ x₀, f x₀ = F.base →
      (∀ x n, n ∈ fixed → (f x).f.map (b.inclusion n) = F.base.f.map (b.inclusion n)) →
      ∃ g : X → Region F, Continuous g ∧ ∀ x, (g x).val = f x

theorem coversFixedBoundaryFamilies : F.CoversFixedBoundaryFamilies.{v,w,uX} := by
  intro X _ _ f hf x₀ hbase hfixed
  exact F.covers_fixed_boundary_family f hf x₀ hbase hfixed

end Reference
end ExtendibilityPaper.Geometry.TameRelative

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameRelative.Region.physical_isEmbedding,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.collar,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.toReference_physical,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.collar_subset_selectedDeep,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.normal_eq_of_boundary_fixed,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.coversFixedBoundaryFamilies] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
