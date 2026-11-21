import ExtendibilityPaper.SectionTen.CommutingCorollaries
import ExtendibilityPaper.SectionTen.RangeGeometry
import ExtendibilityPaper.SectionTen.PhysicalWindow
import ExtendibilityPaper.SectionTen.HemisphereWindows

/-! The consolidated commuting completion on the literal radial windows
feeds the recovery theorem for the original paired-hemisphere configuration. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.MicroRecipe

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- Physical sites in the open radial neighborhood of a bounded set. -/
def radialSites (T : Set (Ambient (n+1))) (hT : Bornology.IsBounded T) (s : ℝ) : Finset S.Site :=
  S.regionSites (Metric.thickening s T) hT.thickening

theorem radialSites_mono {T : Set (Ambient (n+1))} (hT : Bornology.IsBounded T)
    {s t : ℝ} (h : s ≤ t) : radialSites S T hT s ⊆ radialSites S T hT t :=
  S.regionSites_mono _ _ (Metric.thickening_mono h T)

theorem base_subset_radial {T : Set (Ambient (n+1))} (hT : Bornology.IsBounded T)
    {s : ℝ} (h : 0 < s) : S.regionSites T hT ⊆ radialSites S T hT s :=
  S.regionSites_mono _ _ (Metric.self_subset_thickening h T)

private theorem radial_congr {A B A' B' : Finset S.Site} (hA : A = A') (hB : B = B')
    {h : A ⊆ B} {h' : A' ⊆ B'} (hL : K.LTQO h) : K.LTQO h' := by
  subst A'; subst B'; exact hL

local macro "site_sets" : tactic => `(tactic|
  ((try apply Finset.ext) <;> simp only [FiniteLocalAxioms.Configuration.support,
    FiniteLocalAxioms.Configuration.input, Finset.disjoint_left, Finset.subset_iff,
    Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at * <;> grind))

private theorem union_sdiff_of_disjoint {α : Type*} [DecidableEq α] {B A V : Finset α}
    (hd : Disjoint B A) (h : V ⊆ A) : B ∪ (A \ V) = (B ∪ A) \ V := by
  site_sets

private theorem discarded_subset {α : Type*} [DecidableEq α]
    (q : FiniteLocalAxioms.Configuration α) : q.D ∪ q.E ⊆ q.support := by site_sets

/-- Theorem 10.16 with the given commuting completion, at arbitrary thickness
`a > r`. The geometric hypotheses are precisely the two finite-site
inclusions in assumption (3). The complete range cover is derived. -/
theorem standard_from_commuting_completion {a L r R : ℝ} (ha : 0 < a) (hr : r < a)
    (f : HalfLipschitzPair n R) (q : FiniteLocalAxioms.Configuration S.Site)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r) (σ : GlobalState S.siteBasis) :
    let g := f.configuration a
    let p := g.ambientConfiguration S (f.configuration_isBounded a)
    let T := g.discardedSide
    let hT : Bornology.IsBounded T := discarded_isBounded f a
    let X := radialSites S T hT
    let A := X (L+a)
    let G := X L
    let D := X a
    let hsmall : p.D ∪ p.E ⊆ D := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    ∀ [Finite {i // K.support i ⊆ A}] (B : Finset S.Site)
      (c : K.SphericalCompletion A B (A \ G)), c.IsCommuting K →
    K.LTQO (radialSites_mono S hT (show L ≤ L+a by linarith)) →
    (K.addCap A (B ∪ (A \ G)) c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) →
    p.Stronger q → q.support ⊆ G → D ⊆ q.D ∪ q.E → K.ZeroEnergy (σ.state A) →
    q.Extendible S.siteBasis (σ.state q.support) := by
  intro g p T hT X A G D hsmall _ B c hc hi ho hs hq hD hz
  have hGA : G ⊆ A := radialSites_mono S hT (show L ≤ L+a by linarith)
  refine ltqo_global_extendibility (X := A) (B := B) (V := A \ G) (G := G) (collar := D)
    K p q hs c hc hGA hq hi hsmall hD ho ?_ σ hz
  refine completed_term_cover_of_range (A := A) (B := B) (Z := G) (r := r) K S.position
    c.disjoint hGA p (hs.support_subset.trans hq) c.cap c.cap_projection hdiam ?_
  have gap := hemisphere_configuration_gap ha hr f S (f.configuration_isBounded a)
  exact fun x hx y _ hy => gap x hx y hy

/-- A finite list of three LTQO assumptions and one spherical LTQO
assumption on the radii from Corollary 10.13 gives extendibility of
the marginal of every global ground state. The stronger configuration is
the actual thin hemisphere pair. The geometric target may come from a
different pair, as happens after smooth replacement. -/
theorem standard_configuration_extendible
    {L ℓ r R : ℝ} (hℓ : 0 < ℓ) (hL : 3*ℓ < L) (hr : r ≤ ℓ)
    (f : HalfLipschitzPair n R) (q : FiniteLocalAxioms.Configuration S.Site)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r)
    (σ : GlobalState S.siteBasis) :
    let a := 4*ℓ
    let g := f.configuration a
    let p := g.ambientConfiguration S (f.configuration_isBounded a)
    let T := g.discardedSide
    let hT : Bornology.IsBounded T := discarded_isBounded f a
    let X := radialSites S T hT
    let S₀ := S.regionSites T hT
    ∀ [Finite {i // K.support i ⊆ X (L+ℓ)}] (B : Finset S.Site) (_hd : Disjoint B (X (L+ℓ))) (_hne : B.Nonempty)
      (_e : Basis S.siteBasis B ≃ Basis S.siteBasis (X (L+ℓ))),
    p.Stronger q → q.support ⊆ X (L-3*ℓ) → X a ⊆ q.D ∪ q.E →
    K.CommutingOn (X (L+ℓ)) → K.ZeroEnergy (σ.state (X (L+ℓ))) →
    K.LTQO (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith)) →
    K.LTQO (radialSites_mono S hT (show L-ℓ ≤ L by linarith)) →
    K.LTQO (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    SphericalLTQO K
      (Finset.sdiff_subset_sdiff_right (X L) (radialSites_mono S hT (show ℓ ≤ L-ℓ by linarith)))
      (Finset.sdiff_subset_sdiff_right (X L) (base_subset_radial S hT hℓ))
      (Finset.sdiff_subset : X L \ S₀ ⊆ X L)
      (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    q.Extendible S.siteBasis (σ.state q.support) := by
  intro a g p T hT X S₀ _ B hd hne e hs hq hcoll hc hz q₀ q₁ q₂ qs
  let A := X (L+ℓ)
  let Z := X (L-3*ℓ)
  let I₀ := X (L-2*ℓ)
  let I₁ := X (L-ℓ)
  let W := X L
  let D := X ℓ
  let D' := X a
  have hin {s t : ℝ} (h : s ≤ t) : X s ⊆ X t := radialSites_mono S hT h
  have hZI : Z ⊆ I₀ := hin (by linarith)
  have h₀ : I₀ ⊆ I₁ := hin (by linarith)
  have h₁ : I₁ ⊆ W := hin (by linarith)
  have h₂ : W ⊆ A := hin (by linarith)
  have hZA : Z ⊆ A := ((hZI.trans h₀).trans h₁).trans h₂
  have hS : S₀ = p.D ∪ p.E := by
    ext j
    exact (S.mem_regionSites _ _ j).trans (g.mem_ambientConfiguration_discardedSide S _ j).symm
  have hSD : S₀ ⊆ D := base_subset_radial S hT hℓ
  have hSZ : S₀ ⊆ Z := base_subset_radial S hT (by linarith)
  have hDD' : D ⊆ D' := hin (by dsimp [a]; linarith)
  have hDI : D ⊆ I₀ := hin (by linarith)
  classical
  let K₀ := K.onWindow A
  letI : Fintype {i // K.support i ⊆ A} := Fintype.ofFinite _
  have hdiam₀ (i : {j // K.support j ⊆ A}) := hdiam i.val
  have hz₀ := (K.zeroEnergy_onWindow (Finset.Subset.refl A) _).mpr hz
  have q₂' := K.ltqo_onWindow (Finset.Subset.refl A) q₂
  have hreach : K₀.canonicalExpansion (A \ I₀) ∩ (A : Set S.Site) ⊆ (A \ Z : Finset S.Site) := by
    refine canonicalExpansion_misses_inner (A := A) (Z := Z) (I := I₀) (r := r) K₀ S.position hZI hdiam₀ ?_
    have hneT : T.Nonempty := by
      change (f.configuration a).discardedSide.Nonempty
      rw [HalfLipschitzPair.configuration, Configuration.fromRegions_discardedSide]
      apply Set.Nonempty.mono (Metric.self_subset_thickening (by dsimp [a]; positivity) _)
      exact ⟨f.upper 0, 0, Metric.mem_closedBall_self (by norm_num), rfl⟩
    refine sublevel_range_separation (A := A) (Z := Z) (I := I₀) S.position hneT (show r ≤ (L-2*ℓ) - (L-3*ℓ) by linarith) ?_ ?_
    · exact fun y hy => (S.mem_regionSites _ _ y).mp hy
    · exact fun x _ hx => (S.mem_regionSites _ _ x).mpr hx
  obtain ⟨c,hcomm,hout⟩ := commuting_spherical_completion (A := A) (S := S₀) (D := D) (D' := D') (Z := Z) (I₀ := I₀)
    (I₁ := I₁) (W := W) (B := B) K₀ hd hne e (K.commuting_onWindow hc) hSD hDD' hDI
    hSZ hZI h₀ h₁ h₂ hreach (K.ltqo_onWindow (h₁.trans h₂) q₀) (K.ltqo_onWindow h₂ q₁) q₂'
    (K.spherical_onWindow qs) (σ.state A) hz₀
  have hsmall : p.D ∪ p.E ⊆ D' := hS ▸ hSD.trans hDD'
  have hDA : D' ⊆ A := hcoll.trans ((discarded_subset q).trans (hq.trans hZA))
  have hSA : S₀ ⊆ A := hSZ.trans hZA
  have hOut := radial_congr S (K₀.addCap A (B ∪ (A \ Z)) c.cap c.cap_projection)
    (union_sdiff_of_disjoint hd hDA)
    (show B ∪ (A \ S₀) = (B ∪ A) \ (p.D ∪ p.E) by rw [← hS]; exact union_sdiff_of_disjoint hd hSA)
    (h' := Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) hout
  refine ltqo_global_extendibility (X := A) (B := B) (V := A \ Z) (G := W) (collar := D') K₀ p q hs c hcomm h₂ (hq.trans ((hZI.trans h₀).trans h₁))
    q₂' hsmall hcoll hOut ?_ σ hz₀
  refine completed_term_cover_of_range (A := A) (B := B) (Z := Z) (r := r) K₀ S.position hd hZA p (hs.support_subset.trans hq)
    c.cap c.cap_projection hdiam₀ ?_
  have gap := hemisphere_configuration_gap (show 0 < a by dsimp [a]; positivity)
    (show r < a by dsimp [a]; linarith) f S (f.configuration_isBounded a)
  exact fun x hx y _ hy => gap x hx y hy

/-- For both configurations from the same original hemisphere pair, numerical
thickness and a sufficiently large outer radius supply all three geometric
conditions. The finite LTQO tests then suffice at each such radius. -/
theorem hemisphere_pair_extendible {ℓ r R r₀ : ℝ} (hℓ : 0 < ℓ) (hr : r ≤ ℓ)
    (hthick : 8*ℓ ≤ r₀) (f : HalfLipschitzPair n R)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r)
    (σ : GlobalState S.siteBasis) :
    let a := 4*ℓ
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let T := (f.configuration a).discardedSide
    let hT : Bornology.IsBounded T := discarded_isBounded f a
    let X := radialSites S T hT
    let S₀ := S.regionSites T hT
    ∃ (z : ℝ) (hz : 0 < z), ∀ (L : ℝ) (hL : z ≤ L-3*ℓ),
      ∀ [Finite {i // K.support i ⊆ X (L+ℓ)}] (B : Finset S.Site),
      Disjoint B (X (L+ℓ)) → B.Nonempty → (Basis S.siteBasis B ≃ Basis S.siteBasis (X (L+ℓ))) →
      K.CommutingOn (X (L+ℓ)) → K.ZeroEnergy (σ.state (X (L+ℓ))) →
      K.LTQO (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith)) →
      K.LTQO (radialSites_mono S hT (show L-ℓ ≤ L by linarith)) →
      K.LTQO (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
      SphericalLTQO K
        (Finset.sdiff_subset_sdiff_right (X L) (radialSites_mono S hT (show ℓ ≤ L-ℓ by linarith)))
        (Finset.sdiff_subset_sdiff_right (X L) (base_subset_radial S hT hℓ))
        (Finset.sdiff_subset : X L \ S₀ ⊆ X L)
        (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
      q.Extendible S.siteBasis (σ.state q.support) := by
  intro a q T hT X S₀
  have ha : 0 < a := by dsimp [a]; positivity
  have hsize : 2*a ≤ r₀ := by dsimp [a]; linarith
  obtain ⟨hs,hside,z,hz,hout⟩ := hemisphere_window_geometry f S ha hsize
  refine ⟨z,hz,?_⟩
  intro L hL _ B hd hne e hc hσ q₀ q₁ q₂ qs
  exact standard_configuration_extendible S K hℓ (show 3*ℓ < L by linarith) hr f q hdiam σ
    B hd hne e hs (hout _ hL) hside hc hσ q₀ q₁ q₂ qs

end ExtendibilityPaper.SectionTen
