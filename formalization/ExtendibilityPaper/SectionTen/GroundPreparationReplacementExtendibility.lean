import ExtendibilityPaper.SectionTen.GroundPreparationReplacementDisk
import ExtendibilityPaper.SectionTen.WindowCorollary

/-! Theorem 10.16 on the windows of the smooth replacement.

The recovery theorem `standard_window_ground_state` takes the stronger
configuration from the thin original hemisphere pair. Here it is the
manuscript's `(B̃, C̃, D̃, Ẽ) = λ(a, f̃)` for the smooth replacement `f̃`, whose
windows `(D̃Ẽ)^{+t}` are topological balls. The range gap of `C̃` is
`SmoothDiskEmbedding.configuration_gap`; the other inputs are unchanged. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

theorem configuration_support_isBounded (a : ℝ) :
    Bornology.IsBounded (F.configuration i a).support := by
  rw [configuration_support]
  exact (F.isCompact_image.isBounded.subset interior_subset).union
    F.isCompact_boundary.isBounded.thickening

theorem discardedSide_isBounded (a : ℝ) :
    Bornology.IsBounded (F.configuration i a).discardedSide := by
  rw [configuration_discardedSide]
  exact (F.isCompact_upperPatch i).isBounded.thickening

/-- Two successive collars of the upper patch are one collar of the sum. -/
theorem thickening_discardedSide_subset (a t : ℝ) :
    thickening t (F.configuration i a).discardedSide ⊆
      (F.configuration i (a+t)).discardedSide := by
  rw [configuration_discardedSide, configuration_discardedSide, add_comm]
  exact thickening_thickening_subset t a _

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.MicroRecipe

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- The range gap of `C̃` on physical sites: a site closer than the thickness
to a site of `C̃` belongs to the configuration `λ(a, f̃)`. -/
theorem replacement_configuration_gap {a r : ℝ} (ha : 0 < a) (hr : r < a)
    (F : SmoothDiskEmbedding (n+1)) :
    let p := (F.configuration (Fin.last n) a).ambientConfiguration S
      (F.configuration_support_isBounded _ a)
    ∀ x ∈ p.C, ∀ y, y ∉ p.support → r < dist (S.position x) (S.position y) := by
  intro p x hx y hy
  by_contra! hbad
  apply hy
  apply ((F.configuration (Fin.last n) a).mem_ambientConfiguration_support S _ y).mpr
  exact F.configuration_gap _ ha
    (((F.configuration (Fin.last n) a).mem_ambientConfiguration_C S _ x).mp hx)
    (hbad.trans_lt hr)

/-- **Theorem 10.16 with the stronger configuration `λ(a, f̃)`.** The two LTQO
windows are `(D̃Ẽ)^{+L} ⊆ (D̃Ẽ)^{+(L+a)}` and the complement of `D̃Ẽ` in the
commuting completion, for `D̃Ẽ = Ba_a(f̃(S_+))`. The range bound is tested only
on nonidentity terms of the window. -/
theorem replacement_window_ground_state {a L r : ℝ} (ha : 0<a) (hr : r<a)
    (F : SmoothDiskEmbedding (n+1)) (q : FiniteLocalAxioms.Configuration S.Site) :
    let g := F.configuration (Fin.last n) a
    let p := g.ambientConfiguration S (F.configuration_support_isBounded _ a)
    let hT := F.discardedSide_isBounded (Fin.last n) a
    let X := radialSites S g.discardedSide hT
    let A := X (L+a)
    let G := X L
    let D := X a
    let K₀ := K.onWindow A
    let hGA := radialSites_mono S hT (show L ≤ L+a by linarith)
    let hsmall : p.D ∪ p.E ⊆ D := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    ∀ [Finite {i // K.support i ⊆ A}],
    (∀ i, K₀.Q i ≠ 1 → ∀ x ∈ K₀.support i, ∀ y ∈ K₀.support i,
      dist (S.position x) (S.position y) ≤ r) →
    ∀ (B : Finset S.Site) (c : K₀.SphericalCompletion A B (A \ G)), c.IsCommuting K₀ →
    K₀.LTQO hGA →
    (K₀.addCap A (B ∪ (A \ G)) c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) →
    p.Stronger q → ∀ (hinner : q.support ⊆ G), D ⊆ q.D ∪ q.E →
    ∀ (ρ : QState (Basis S.siteBasis A)), K₀.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (hinner.trans hGA) ρ) := by
  intro g p hT X A G D K₀ hGA hsmall _ hdiam B c hc hi ho hs hinner hD ρ hρ
  refine ltqo_local_extendibility K₀ p q hs c hc hGA (Finset.Subset.refl A) hinner hi
    hsmall hD ho ?_ ρ hρ
  refine completed_term_cover_of_range (A:=A) (B:=B) (Z:=G) (r:=r) K₀ S.position
    c.disjoint hGA p (hs.support_subset.trans hinner) c.cap c.cap_projection hdiam ?_
  have gap := replacement_configuration_gap S ha hr F
  exact fun x hx y _ hy => gap x hx y hy

/-- **Theorem 10.16 for `λ(r₀, f)` from the windows of its smooth
replacement.** With `2a ≤ c_sm r₀` and any `L ≥ 2R`, the geometric
assumptions (3) hold for `λ(a, f̃)`, so the two LTQO conditions on the
replacement windows give extendibility of the original configuration. -/
theorem replacement_hemisphere_window_ground_state [NeZero n] {a r r₀ R L : ℝ}
    (ha : 0<a) (hr : r<a) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R/2)
    (hsize : 2*a ≤ rawRecipeReplacementConstant n*r₀) (hL : 2*R ≤ L)
    (f : HalfLipschitzPair n R) (F : SmoothDiskEmbedding (n+1))
    (hF : IsSmoothReplacement F f r₀) :
    let g := F.configuration (Fin.last n) a
    let p := g.ambientConfiguration S (F.configuration_support_isBounded _ a)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let hT := F.discardedSide_isBounded (Fin.last n) a
    let X := radialSites S g.discardedSide hT
    let hsmall : p.D ∪ p.E ⊆ X a := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    let A := X (L+a)
    let K₀ := K.onWindow A
    let hGA := radialSites_mono S hT (show L ≤ L+a by linarith)
    ∃ hq : q.support ⊆ X L,
    ∀ [Finite {i // K.support i ⊆ A}],
    (∀ i, K₀.Q i ≠ 1 → ∀ x ∈ K₀.support i, ∀ y ∈ K₀.support i,
      dist (S.position x) (S.position y) ≤ r) →
    ∀ (B : Finset S.Site) (c : K₀.SphericalCompletion A B (A \ X L)), c.IsCommuting K₀ →
    K₀.LTQO hGA →
    (K₀.addCap A (B ∪ (A \ X L)) c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) →
    ∀ (ρ : QState (Basis S.siteBasis A)), K₀.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (hq.trans hGA) ρ) := by
  intro g p q hT X hsmall A K₀ hGA
  have hstrong := hF.stronger a ha (by linarith)
  have hne : g.discardedSide.Nonempty := by
    change (F.configuration (Fin.last n) a).discardedSide.Nonempty
    rw [F.configuration_discardedSide]
    exact (F.upperPatch_nonempty _).mono (self_subset_thickening ha _)
  have hsupp := (uniform_large_window f hr₀ hrR hne hstrong.discarded_subset L hL).1
  have hq : q.support ⊆ X L :=
    (f.configuration r₀).ambientConfiguration_support_subset S _ _ hsupp
  have hD : X a ⊆ q.D ∪ q.E := by
    intro i hi
    refine ((f.configuration r₀).mem_ambientConfiguration_discardedSide S _ i).mpr ?_
    have h2 := (hF.stronger (a+a) (by linarith) (by linarith)).discarded_subset
    exact h2 (F.thickening_discardedSide_subset _ a a ((S.mem_regionSites _ _ i).mp hi))
  refine ⟨hq, ?_⟩
  intro _ hdiam B c hc hi ho
  exact replacement_window_ground_state S K ha hr F q hdiam B c hc hi ho
    (hstrong.ambientConfiguration S _ _) hq hD

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.replacement_configuration_gap,
      ``ExtendibilityPaper.SectionTen.replacement_window_ground_state,
      ``ExtendibilityPaper.SectionTen.replacement_hemisphere_window_ground_state] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
