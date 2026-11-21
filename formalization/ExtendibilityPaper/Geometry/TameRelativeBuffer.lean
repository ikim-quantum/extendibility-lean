import ExtendibilityPaper.Geometry.TameRelativeParameters
import ExtendibilityPaper.Geometry.TameParameterBuffer

/-! Relative parameters over an exact complete data buffer.
The buffer is imposed on every point of the whole working completion.
Its topology is a subspace; no openness or extension of local data is assumed. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameRelative
open TameParameterSpace
universe v w uX
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}

abbrev BufferedRegion (F : Reference b R fixed) (a : ℝ) (U : Set (Ambient d)) :=
  {p : Region F // p.val.HasDataBuffer U a}

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]

namespace BufferedRegion
variable (F : Reference b R fixed) (a : ℝ) (U : Set (Ambient d))

def toBufferedPoint (p : BufferedRegion F a U) : BufferedPoint b R a U :=
  ⟨p.val.val,p.property⟩

theorem continuous_toBufferedPoint :
    Continuous (toBufferedPoint F a U) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def ofGlobal (p : Region F) : BufferedRegion F a univ :=
  ⟨p,p.val.hasDataBuffer_univ a⟩

theorem continuous_ofGlobal : Continuous (ofGlobal F a) :=
  continuous_id.subtype_mk _

/-- Globally defined data adds no geometric buffer restriction. -/
def globalHomeomorph : Region F ≃ₜ BufferedRegion F a univ where
  toFun := ofGlobal F a
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_ofGlobal F a
  continuous_invFun := continuous_subtype_val

end BufferedRegion

namespace Reference
variable [CompactSpace M] [T2Space M]
variable (F : Reference b R fixed)
variable {X : Type uX} [TopologicalSpace X] [PreconnectedSpace X]

/-- Boundary-stationary families with the explicit full buffer lift directly
to buffered relative parameters, without extending their data domain. -/
theorem covers_buffered_fixed_boundary_family (f : X → Point b R) (hf : Continuous f)
    (x₀ : X) (hbase : f x₀ = F.base)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).f.map (b.inclusion n) = F.base.f.map (b.inclusion n))
    (a : ℝ) (U : Set (Ambient d)) (hbuffer : ∀ x, (f x).HasDataBuffer U a) :
    ∃ g : X → BufferedRegion F a U, Continuous g ∧ ∀ x, (g x).val.val = f x := by
  obtain ⟨g,hg,he⟩ := F.covers_fixed_boundary_family f hf x₀ hbase hfixed
  let j : X → BufferedRegion F a U := fun x => ⟨g x,by
    rw [he x]
    exact hbuffer x⟩
  exact ⟨j,hg.subtype_mk _,he⟩

section SmoothFamily
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable [ChartedSpace HP X] [IsManifold IP ∞ X]

/-- Raw smooth tame families need only fix the boundary positions.
The starting immersion, rather than an auxiliary normal choice, is matched
with the reference. All closed collar and normal data are constructed. -/
theorem covers_jointly_smooth_fixed_boundary_family
    (f : X → ImmersedRegion d M N) (hb : ∀ x, (f x).boundary = b)
    (ht : ∀ x, (f x).IsTame R)
    (hf : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : X × M => (f z.1).map z.2))
    (x₀ : X) (hbase : f x₀ = F.base.f)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n)) :
    ∃ g : X → Region F, Continuous g ∧ ∀ x, (g x).val.f = f x := by
  let p : X → Point b R := fun x => Point.ofTame (f x) (hb x) (ht x)
  have hp : Continuous p := Point.continuous_ofTame_family f hb ht hf
  have hp₀ : p x₀ = F.base := Point.eq_of_immersion_eq _ _ hbase
  obtain ⟨g,hg,he⟩ := F.covers_fixed_boundary_family p hp x₀ hp₀ hfixed
  exact ⟨g,hg,fun x => congrArg Point.f (he x)⟩

theorem covers_jointly_smooth_buffered_fixed_boundary_family
    (f : X → ImmersedRegion d M N) (hb : ∀ x, (f x).boundary = b)
    (ht : ∀ x, (f x).IsTame R)
    (hf : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : X × M => (f z.1).map z.2))
    (x₀ : X) (hbase : f x₀ = F.base.f)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n))
    (a : ℝ) (U : Set (Ambient d))
    (hbuffer : ∀ x, (Point.ofTame (f x) (hb x) (ht x)).HasDataBuffer U a) :
    ∃ g : X → BufferedRegion F a U, Continuous g ∧ ∀ x, (g x).val.val.f = f x := by
  let p : X → Point b R := fun x => Point.ofTame (f x) (hb x) (ht x)
  have hp : Continuous p := Point.continuous_ofTame_family f hb ht hf
  have hp₀ : p x₀ = F.base := Point.eq_of_immersion_eq _ _ hbase
  obtain ⟨g,hg,he⟩ := F.covers_buffered_fixed_boundary_family p hp x₀ hp₀ hfixed a U hbuffer
  exact ⟨g,hg,fun x => congrArg Point.f (he x)⟩

end SmoothFamily
end Reference
end ExtendibilityPaper.Geometry.TameRelative

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.globalHomeomorph,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.covers_buffered_fixed_boundary_family,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.covers_jointly_smooth_fixed_boundary_family,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.covers_jointly_smooth_buffered_fixed_boundary_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
