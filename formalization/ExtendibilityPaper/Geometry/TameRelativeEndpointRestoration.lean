import ExtendibilityPaper.Geometry.TameRelativeFamilyStart
import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! An actual confined dilation can be undone at the end of a relative path.
The endpoint's original collar geometry constructs the correction. Normal
agreement with the original reference follows from continuity along it.
-/
noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameRelative.Reference
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable (ref : Reference b R fixed)

/-- Restore the original endpoint through the reverse of its genuine
confined dilation, keeping the same relative reference. -/
theorem restore_confined_endpoint (q : Region ref) (p : Point b R)
    (K : Set N) (c : Ambient d) {A s : ℝ} (hA : 0<A) (hs : 1≤s)
    (hplace : p.ConfinedCollarPlacement K c A s) (hK : IsClopen K)
    (hfixed : fixed ⊆ Kᶜ)
    (hboundary : ∀n∈fixed, p.f.map (b.inclusion n)=ref.base.f.map (b.inclusion n))
    (hend : ∀x, q.val.f.map x=ConfinedDilation.isotopy c hA hs 1 (p.f.map x)) :
    ∃q₁ : Region ref, q₁.val=p ∧ ∃δ : Path q q₁,
      ∀u x, (δ u).val.f.map x=
        ConfinedDilation.isotopy c hA hs (1-u.val) (p.f.map x) := by
  have he : q.val=p.confinedDilationAt K c hA hs hplace hK 1 :=
    Point.eq_of_map_eq _ _ hend
  let γ : Path q.val p := (p.confinedDilationPath K c hA hs hplace hK).symm.cast he rfl
  have hmap (u : unitInterval) (x : M) :
      (γ u).f.map x=ConfinedDilation.isotopy c hA hs (1-u.val) (p.f.map x) := rfl
  have hb : ∀u n, n∈fixed → (γ u).f.map (b.inclusion n)=ref.base.f.map (b.inclusion n) := by
    intro u n hn
    rw [hmap]
    have hout := (hplace n 0 le_rfl p.positive.le).2 (hfixed hn)
    have hout' : 2*(s*A)≤dist (p.f.map (b.inclusion n)) c := by
      simpa only [zero_smul,sub_zero,ImmersedRegion.boundaryMap,
        ContMDiffMap.comp_apply,p.boundary_eq] using hout.le
    rw [ConfinedDilation.isotopy_exterior c hA hs _ hout']
    exact hboundary n hn
  obtain ⟨q₁,hq₁,δ,hδ⟩ := ref.lift_path_from_region q γ hb
  refine ⟨q₁,hq₁,δ,?_⟩
  intro u x
  rw [hδ]
  exact hmap u x

/-- Append the constructed terminal correction to an existing relative path.
Only endpoint geometry is needed in addition to the middle path. -/
theorem append_confined_endpoint_restoration {q₀ q : Region ref} (γ : Path q₀ q)
    (p : Point b R) (K : Set N) (c : Ambient d) {A s : ℝ} (hA : 0<A) (hs : 1≤s)
    (hplace : p.ConfinedCollarPlacement K c A s) (hK : IsClopen K)
    (hfixed : fixed ⊆ Kᶜ)
    (hboundary : ∀n∈fixed, p.f.map (b.inclusion n)=ref.base.f.map (b.inclusion n))
    (hend : ∀x, q.val.f.map x=ConfinedDilation.isotopy c hA hs 1 (p.f.map x)) :
    ∃q₁ : Region ref, q₁.val=p ∧ Nonempty (Path q₀ q₁) := by
  obtain ⟨q₁,hq₁,δ,_hδ⟩ := ref.restore_confined_endpoint q p K c hA hs hplace hK
    hfixed hboundary hend
  exact ⟨q₁,hq₁,⟨γ.trans δ⟩⟩

end ExtendibilityPaper.Geometry.TameRelative.Reference
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameRelative.Reference.restore_confined_endpoint,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.append_confined_endpoint_restoration] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
