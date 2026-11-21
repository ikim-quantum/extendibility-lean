import ExtendibilityPaper.SectionTen.ManuscriptReplacementWindowSwap
import ExtendibilityPaper.SectionTen.StandardConfigurationRecovery

/-! The finite list of LTQO conditions of Section 10 on the windows of the
smooth replacement.

The paragraph after Theorem `thm:LTQO_local_extendibility` defines the
regions with the smooth replacement `f̃`: `D̃Ẽ = Ba_a(f̃(S_+))`, with
`2a ≤ c_sm r₀`, and the outer windows `(D̃Ẽ)^{+x}`. This file runs the chain
of Corollary `corollary:spherical_completion_consolidated` and Theorem
`thm:LTQO_local_extendibility` on those windows: three LTQO tests at the
radii `L-2ℓ`, `L-ℓ`, `L` and one spherical LTQO test give extendibility of
the original configuration `λ(r₀, f)`.

The chain is first proved for any bounded geometric configuration with a
range gap around `C`; the original pair and the replacement are instances. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.MicroRecipe Set Metric

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

private theorem ltqo_congr' {A B A' B' : Finset S.Site} (hA : A = A') (hB : B = B')
    {h : A ⊆ B} {h' : A' ⊆ B'} (hL : K.LTQO h) : K.LTQO h' := by
  subst A'; subst B'; exact hL

private theorem union_sdiff_of_disjoint' {α : Type*} [DecidableEq α] {B A V : Finset α}
    (hd : Disjoint B A) (h : V ⊆ A) : B ∪ (A \ V) = (B ∪ A) \ V := by
  ext x
  have hdis := Finset.disjoint_left.mp hd
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hb | ⟨ha, hv⟩)
    · exact ⟨Or.inl hb, fun hv => hdis hb (h hv)⟩
    · exact ⟨Or.inr ha, hv⟩
  · rintro ⟨hb | ha, hv⟩
    · exact Or.inl hb
    · exact Or.inr ⟨ha, hv⟩

private theorem discarded_subset' {α : Type*} [DecidableEq α]
    (q : FiniteLocalAxioms.Configuration α) : q.D ∪ q.E ⊆ q.support := by
  intro x hx
  simp only [FiniteLocalAxioms.Configuration.support, Finset.mem_union] at hx ⊢
  tauto

/-- Corollary 10.13 and Theorem 10.16 on the radial windows of an arbitrary
bounded configuration `g` whose part `C` has a range gap `γ > r`. The
collar radius is `4ℓ` and the LTQO radii are `L-2ℓ`, `L-ℓ`, `L`. -/
theorem configuration_extendible_of_radial_windows
    {L ℓ r γ : ℝ} (hℓ : 0 < ℓ) (hL : 3*ℓ < L) (hr : r ≤ ℓ) (hγ : r < γ)
    (g : Configuration (Ambient (n+1))) (hg : Bornology.IsBounded g.support)
    (hT : Bornology.IsBounded g.discardedSide) (hneT : g.discardedSide.Nonempty)
    (gap : ∀ x ∈ g.C, ∀ y, dist x y < γ → y ∈ g.support)
    (q : FiniteLocalAxioms.Configuration S.Site)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r)
    (σ : GlobalState S.siteBasis) :
    let p := g.ambientConfiguration S hg
    let X := radialSites S g.discardedSide hT
    let S₀ := S.regionSites g.discardedSide hT
    ∀ [Finite {i // K.support i ⊆ X (L+ℓ)}] (B : Finset S.Site) (_hd : Disjoint B (X (L+ℓ)))
      (_hne : B.Nonempty) (_e : Basis S.siteBasis B ≃ Basis S.siteBasis (X (L+ℓ))),
    p.Stronger q → q.support ⊆ X (L-3*ℓ) → X (4*ℓ) ⊆ q.D ∪ q.E →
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
  intro p X S₀ _ B hd hne e hs hq hcoll hc hz q₀ q₁ q₂ qs
  let A := X (L+ℓ)
  let Z := X (L-3*ℓ)
  let I₀ := X (L-2*ℓ)
  let I₁ := X (L-ℓ)
  let W := X L
  let D := X ℓ
  let D' := X (4*ℓ)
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
  have hDD' : D ⊆ D' := hin (by linarith)
  have hDI : D ⊆ I₀ := hin (by linarith)
  classical
  let K₀ := K.onWindow A
  let : Fintype {i // K.support i ⊆ A} := Fintype.ofFinite _
  have hdiam₀ (i : {j // K.support j ⊆ A}) := hdiam i.val
  have hz₀ := (K.zeroEnergy_onWindow (Finset.Subset.refl A) _).mpr hz
  have q₂' := K.ltqo_onWindow (Finset.Subset.refl A) q₂
  have hreach : K₀.canonicalExpansion (A \ I₀) ∩ (A : Set S.Site) ⊆ (A \ Z : Finset S.Site) := by
    refine canonicalExpansion_misses_inner (A := A) (Z := Z) (I := I₀) (r := r) K₀ S.position
      hZI hdiam₀ ?_
    refine sublevel_range_separation (A := A) (Z := Z) (I := I₀) S.position hneT
      (show r ≤ (L-2*ℓ) - (L-3*ℓ) by linarith) ?_ ?_
    · exact fun y hy => (S.mem_regionSites _ _ y).mp hy
    · exact fun x _ hx => (S.mem_regionSites _ _ x).mpr hx
  obtain ⟨c,hcomm,hout⟩ := commuting_spherical_completion (A := A) (S := S₀) (D := D)
    (D' := D') (Z := Z) (I₀ := I₀) (I₁ := I₁) (W := W) (B := B) K₀ hd hne e
    (K.commuting_onWindow hc) hSD hDD' hDI hSZ hZI h₀ h₁ h₂ hreach
    (K.ltqo_onWindow (h₁.trans h₂) q₀) (K.ltqo_onWindow h₂ q₁) q₂'
    (K.spherical_onWindow qs) (σ.state A) hz₀
  have hsmall : p.D ∪ p.E ⊆ D' := hS ▸ hSD.trans hDD'
  have hDA : D' ⊆ A := hcoll.trans ((discarded_subset' q).trans (hq.trans hZA))
  have hSA : S₀ ⊆ A := hSZ.trans hZA
  have hOut := ltqo_congr' S (K₀.addCap A (B ∪ (A \ Z)) c.cap c.cap_projection)
    (union_sdiff_of_disjoint' hd hDA)
    (show B ∪ (A \ S₀) = (B ∪ A) \ (p.D ∪ p.E) by
      rw [← hS]; exact union_sdiff_of_disjoint' hd hSA)
    (h' := Finset.sdiff_subset_sdiff_right (B ∪ A) hsmall) hout
  refine ltqo_global_extendibility (X := A) (B := B) (V := A \ Z) (G := W) (collar := D') K₀
    p q hs c hcomm h₂ (hq.trans ((hZI.trans h₀).trans h₁)) q₂' hsmall hcoll hOut ?_ σ hz₀
  refine completed_term_cover_of_range (A := A) (B := B) (Z := Z) (r := r) K₀ S.position hd hZA
    p (hs.support_subset.trans hq) c.cap c.cap_projection hdiam₀ ?_
  intro x hx y _ hy
  by_contra! hbad
  apply hy
  apply (g.mem_ambientConfiguration_support S hg y).mpr
  exact gap _ ((g.mem_ambientConfiguration_C S hg x).mp hx) _ (hbad.trans_lt hγ)

/-- **Local extendibility of `λ(r₀, f)` from the LTQO tests on the windows of
its smooth replacement.** With `D̃Ẽ = Ba_{4ℓ}(f̃(S_+))`, `8ℓ ≤ c_sm r₀`, range
`r ≤ ℓ` and `L ≥ 2R + 3ℓ`, the LTQO tests of `(D̃Ẽ)^{+x}` with collar `ℓ` at
`x = L-2ℓ, L-ℓ, L` and the `(D̃Ẽ, ℓ, L-2ℓ)`-spherical LTQO test give
extendibility of the marginal of every global ground state. -/
theorem replacement_pair_extendible [NeZero n] {ℓ r R r₀ L : ℝ} (hℓ : 0 < ℓ) (hr : r ≤ ℓ)
    (hr₀ : 0 < r₀) (hrR : r₀ ≤ R/2) (hthick : 8*ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hL : 2*R ≤ L-3*ℓ) (f : HalfLipschitzPair n R) (F : SmoothDiskEmbedding (n+1))
    (hF : IsSmoothReplacement F f r₀)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r)
    (σ : GlobalState S.siteBasis) :
    let g := F.configuration (Fin.last n) (4*ℓ)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let hT := F.discardedSide_isBounded (Fin.last n) (4*ℓ)
    let X := radialSites S g.discardedSide hT
    let S₀ := S.regionSites g.discardedSide hT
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
  intro g q hT X S₀ _ B hd hne e hc hσ q₀ q₁ q₂ qs
  have ha : 0 < 4*ℓ := by positivity
  have hR : 0 < R := by linarith
  have hstrong := hF.stronger (4*ℓ) ha (by linarith)
  have hneT : g.discardedSide.Nonempty := by
    change (F.configuration (Fin.last n) (4*ℓ)).discardedSide.Nonempty
    rw [F.configuration_discardedSide]
    exact (F.upperPatch_nonempty _).mono (self_subset_thickening ha _)
  have hsupp := (uniform_large_window f hr₀ hrR hneT hstrong.discarded_subset (L-3*ℓ) hL).1
  have hq : q.support ⊆ X (L-3*ℓ) :=
    (f.configuration r₀).ambientConfiguration_support_subset S _ _ hsupp
  have hcoll : X (4*ℓ) ⊆ q.D ∪ q.E := by
    intro i hi
    refine ((f.configuration r₀).mem_ambientConfiguration_discardedSide S _ i).mpr ?_
    have h2 := (hF.stronger (4*ℓ+4*ℓ) (by linarith) (by linarith)).discarded_subset
    exact h2 (F.thickening_discardedSide_subset _ (4*ℓ) (4*ℓ) ((S.mem_regionSites _ _ i).mp hi))
  exact configuration_extendible_of_radial_windows S K hℓ (by linarith) hr
    (show r < 4*ℓ by linarith) g (F.configuration_support_isBounded _ _) hT hneT
    (fun x hx y hxy => F.configuration_gap _ ha hx hxy) q hdiam σ B hd hne e
    (hstrong.ambientConfiguration S _ _) hq hcoll hc hσ q₀ q₁ q₂ qs

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.configuration_extendible_of_radial_windows,
      ``ExtendibilityPaper.SectionTen.replacement_pair_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
