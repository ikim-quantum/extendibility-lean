import ExtendibilityPaper.SectionTen.StandardConfigurationRecovery

/-! Theorem 10.16 on the finite window itself. Its reference may be any
mixed window ground state, with no assignment to sites outside that window.
The cap and both LTQO tests use only the restricted interaction family. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.MicroRecipe

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- A Hamiltonian indexed by actual finite supports, as in the manuscript,
automatically has finitely many terms on every finite physical window. -/
theorem finite_window_of_distinct_supports (hinj : Function.Injective K.support) (A : Finset S.Site) :
    Finite {i // K.support i ⊆ A} := by
  let j (i : {k // K.support k ⊆ A}) : A.powerset :=
    ⟨K.support i.val,Finset.mem_powerset.mpr i.property⟩
  exact Finite.of_injective j (fun _ _ he => Subtype.ext (hinj (congrArg Subtype.val he)))

/-- The two given LTQO windows and the geometric containments give recovery
for the physical marginal of every zero-energy density matrix of the window.
The range bound is tested only on its nontrivial interaction terms. -/
theorem standard_window_ground_state {a L r R : ℝ} (ha : 0<a) (hr : r<a)
    (f : HalfLipschitzPair n R) (q : FiniteLocalAxioms.Configuration S.Site) :
    let g := f.configuration a
    let p := g.ambientConfiguration S (f.configuration_isBounded a)
    let hT := discarded_isBounded f a
    let X := radialSites S g.discardedSide hT
    let A := X (L+a)
    let G := X L
    let D := X a
    let F := K.onWindow A
    let hGA := radialSites_mono S hT (show L ≤ L+a by linarith)
    let hsmall : p.D ∪ p.E ⊆ D := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    ∀ [Finite {i // K.support i ⊆ A}],
    (∀ i, F.Q i ≠ 1 → ∀ x ∈ F.support i, ∀ y ∈ F.support i,
      dist (S.position x) (S.position y) ≤ r) →
    ∀ (B : Finset S.Site) (c : F.SphericalCompletion A B (A \ G)), c.IsCommuting F →
    F.LTQO hGA →
    (F.addCap A (B ∪ (A \ G)) c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) →
    p.Stronger q → ∀ (hinner : q.support ⊆ G), D ⊆ q.D ∪ q.E →
    ∀ (ρ : QState (Basis S.siteBasis A)), F.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (hinner.trans hGA) ρ) := by
  intro g p hT X A G D F hGA hsmall _ hdiam B c hc hi ho hs hinner hD ρ hρ
  refine ltqo_local_extendibility F p q hs c hc hGA (Finset.Subset.refl A) hinner hi
    hsmall hD ho ?_ ρ hρ
  refine completed_term_cover_of_range (A:=A) (B:=B) (Z:=G) (r:=r) F S.position
    c.disjoint hGA p (hs.support_subset.trans hinner) c.cap c.cap_projection hdiam ?_
  have gap := hemisphere_configuration_gap ha hr f S (f.configuration_isBounded a)
  exact fun x hx y _ hy => gap x hx y hy

/-- For the two thicknesses of the original paired hemispheres, the two
geometric containments follow from doubling the small thickness and taking
a sufficiently large outer radius. No ball-topology or smooth-replacement
hypothesis enters this finite-window recovery statement. -/
theorem hemisphere_window_ground_state {a r r₀ R : ℝ} (ha : 0<a) (hr : r<a)
    (hsize : 2*a≤r₀) (f : HalfLipschitzPair n R) :
    let g := f.configuration a
    let p := g.ambientConfiguration S (f.configuration_isBounded a)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let hT := discarded_isBounded f a
    let X := radialSites S g.discardedSide hT
    let hsmall : p.D ∪ p.E ⊆ X a := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    ∃ z > 0, ∀ L ≥ z,
      let A := X (L+a)
      let F := K.onWindow A
      let hGA := radialSites_mono S hT (show L ≤ L+a by linarith)
      ∃ hq : q.support ⊆ X L,
      ∀ [Finite {i // K.support i ⊆ A}],
      (∀ i, F.Q i ≠ 1 → ∀ x ∈ F.support i, ∀ y ∈ F.support i,
        dist (S.position x) (S.position y) ≤ r) →
      ∀ (B : Finset S.Site) (c : F.SphericalCompletion A B (A \ X L)), c.IsCommuting F →
      F.LTQO hGA →
      (F.addCap A (B ∪ (A \ X L)) c.cap c.cap_projection).LTQO
        (Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) →
      ∀ (ρ : QState (Basis S.siteBasis A)), F.ZeroEnergy ρ →
        q.Extendible S.siteBasis (restrictState (hq.trans hGA) ρ) := by
  intro g p q hT X hsmall
  obtain ⟨hs,hD,z,hz,hG⟩ := hemisphere_window_geometry f S ha hsize
  refine ⟨z,hz,?_⟩
  intro L hL A F hGA
  let hq := hG L hL
  refine ⟨hq,?_⟩
  intro _ hdiam B c hc hi ho
  exact standard_window_ground_state S K ha hr f q hdiam B c hc hi ho hs hq hD

end ExtendibilityPaper.SectionTen
