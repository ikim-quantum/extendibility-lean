import ExtendibilityPaper.SectionTen.AbstractCompletionChain
import ExtendibilityPaper.SectionTen.ManuscriptReplacementWindowAudit
import ExtendibilityPaper.SectionTen.RoundPreparationSequential

/-! The Section 10 chain on physical windows with an abstract purifier.

The statements of `StandardConfigurationRecovery`, `WindowCorollary` and
`ManuscriptReplacementWindowExtendibility` take the auxiliary system of the
spherical completion as a block of sites of the same spin system. Here it is
one fresh site, adjoined in the proof, so no hypothesis mentions unused
physical sites or the size of a physical Hilbert space.

* `radial_windows_extendible`: Corollary 10.13 and Theorem 10.16 on the
  radial windows of any bounded configuration with a range gap.
* `standard_pair_extendible`, `replacement_pair_extendible_abstract`: the
  original pair and its smooth replacement.
* `replacement_window_ground_state_abstract`: Theorem 10.16 itself, where the
  given completion lives on the window and the fresh site.
* `density_preparation_of_replacement_ltqo`: the second item after Lemma
  10.17, from the LTQO tests of every scheduled pair. -/

noncomputable section
set_option maxHeartbeats 400000
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.MicroRecipe Set Metric

section Cover
universe u
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {ι M : Type*}

/-- The term cover of Theorem 10.16 for the original interaction terms: a
term that is not on the retained side meets `C`, and the range gap of `C`
keeps it inside the configuration. -/
theorem term_cover_of_gap [PseudoMetricSpace M] (K : LocalHamiltonian H ι) (pos : Ω → M)
    {r : ℝ} {A : Finset Ω} (p : FiniteLocalAxioms.Configuration Ω)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (pos x) (pos y) ≤ r)
    (hsep : ∀ x ∈ p.C, ∀ y ∈ A, y ∉ p.support → r < dist (pos x) (pos y)) :
    ∀ i, K.Q i ≠ 1 → K.support i ⊆ A \ p.D →
      K.support i ⊆ (A \ p.support) ∪ p.input ∨ K.support i ⊆ p.input ∪ p.C := by
  intro i hn hi
  by_cases hl : K.support i ⊆ (A \ p.support) ∪ p.input
  · exact Or.inl hl
  obtain ⟨x, hx, hxn⟩ := Finset.not_subset.mp hl
  have hxA := Finset.mem_sdiff.mp (hi hx)
  have hxC : x ∈ p.C := by
    by_contra hC
    apply hxn
    by_cases hs : x ∈ p.support
    · simp only [FiniteLocalAxioms.Configuration.support, Finset.mem_union] at hs
      simp only [FiniteLocalAxioms.Configuration.input, Finset.mem_union, Finset.mem_sdiff]
      rcases hs with hb | hc | hd | he
      · exact Or.inr (Or.inl hb)
      · exact (hC hc).elim
      · exact (hxA.2 hd).elim
      · exact Or.inr (Or.inr he)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA.1, hs⟩)
  right
  intro y hy
  have hyA := Finset.mem_sdiff.mp (hi hy)
  have hys : y ∈ p.support := by
    by_contra hns
    exact (not_lt_of_ge (hdiam i hn x hx y hy)) (hsep x hxC y hyA.1 hns)
  simp only [FiniteLocalAxioms.Configuration.support, Finset.mem_union] at hys
  simp only [FiniteLocalAxioms.Configuration.input, Finset.mem_union]
  rcases hys with hb | hc | hd | he
  · exact Or.inl (Or.inl hb)
  · exact Or.inr hc
  · exact (hyA.2 hd).elim
  · exact Or.inl (Or.inr he)

end Cover

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- **Corollary 10.13 and Theorem 10.16 on radial windows, with no physical
purifier.** For a bounded configuration `g` whose part `C` has a range gap
`γ > r`, the LTQO tests at `L-2ℓ`, `L-ℓ`, `L`, the spherical LTQO test,
commutation and one global ground state give extendibility of every weaker
configuration inside the window of radius `L-3ℓ`. -/
theorem radial_windows_extendible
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
    ∀ [Finite {i // K.support i ⊆ X (L+ℓ)}],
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
  intro p X S₀ _ hs hq hcoll hc hz q₀ q₁ q₂ qs
  have hin {s t : ℝ} (h : s ≤ t) : X s ⊆ X t := radialSites_mono S hT h
  have hS : S₀ = p.D ∪ p.E := by
    ext j
    exact (S.mem_regionSites _ _ j).trans (g.mem_ambientConfiguration_discardedSide S _ j).symm
  have hsep : ShellSeparated K (X (L+ℓ)) (X (L-2*ℓ)) (X (L-3*ℓ)) := by
    intro i hn _ x hx hxs y hy hyZ
    have hlt := sublevel_range_separation (A := X (L+ℓ)) (Z := X (L-3*ℓ)) (I := X (L-2*ℓ))
      S.position hneT (show r ≤ (L-2*ℓ) - (L-3*ℓ) by linarith)
      (fun y hy => (S.mem_regionSites _ _ y).mp hy)
      (fun x _ hx => (S.mem_regionSites _ _ x).mpr hx) x hxs y hyZ
    exact (not_lt_of_ge (hdiam i hn x hx y hy)) hlt
  have hcover := term_cover_of_gap (A := X (L+ℓ)) K S.position p hdiam (by
    intro x hx y _ hy
    by_contra! hbad
    apply hy
    apply (g.mem_ambientConfiguration_support S hg y).mpr
    exact gap _ ((g.mem_ambientConfiguration_C S hg x).mp hx) _ (hbad.trans_lt hγ))
  have h := abstract_chain_extendible (H := S.siteBasis) K (S₀ := S₀) (D := X ℓ)
    (D' := X (4*ℓ)) (Z := X (L-3*ℓ)) (I₀ := X (L-2*ℓ)) (I₁ := X (L-ℓ)) (W := X L)
    (A := X (L+ℓ)) p q hS hs hq hcoll (base_subset_radial S hT hℓ) (hin (by linarith))
    (hin (by linarith)) (base_subset_radial S hT (by linarith)) (hin (by linarith))
    (hin (by linarith)) (hin (by linarith)) (hin (by linarith)) hc hsep hcover q₀ q₁ q₂ qs
    (σ.state (X (L+ℓ))) hz
  have hsub : q.support ⊆ X (L+ℓ) := hq.trans (hin (by linarith))
  have hcons : restrictState (H := S.siteBasis) hsub (σ.state (X (L+ℓ))) = σ.state q.support :=
    σ.consistent hsub
  have h' : q.Extendible S.siteBasis (restrictState (H := S.siteBasis) hsub (σ.state (X (L+ℓ)))) :=
    h
  rw [hcons] at h'
  exact h'

/-- **Local extendibility of `λ(r₀, f)` from the LTQO tests on the windows
of the original pair, with no physical purifier.** -/
theorem standard_pair_extendible {ℓ r R r₀ : ℝ} (hℓ : 0 < ℓ) (hr : r ≤ ℓ)
    (hthick : 8*ℓ ≤ r₀) (f : HalfLipschitzPair n R)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r)
    (σ : GlobalState S.siteBasis) :
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let T := (f.configuration (4*ℓ)).discardedSide
    let hT : Bornology.IsBounded T := discarded_isBounded f (4*ℓ)
    let X := radialSites S T hT
    let S₀ := S.regionSites T hT
    ∃ (z : ℝ) (_ : 0 < z), ∀ (L : ℝ) (_ : z ≤ L-3*ℓ),
      ∀ [Finite {i // K.support i ⊆ X (L+ℓ)}],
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
  intro q T hT X S₀
  have ha : 0 < 4*ℓ := by positivity
  obtain ⟨hs, hside, z, hz, hout⟩ := hemisphere_window_geometry f S ha (by linarith : 2*(4*ℓ) ≤ r₀)
  have hneT : T.Nonempty := by
    change (f.configuration (4*ℓ)).discardedSide.Nonempty
    rw [HalfLipschitzPair.configuration, Configuration.fromRegions_discardedSide]
    apply Set.Nonempty.mono (Metric.self_subset_thickening ha _)
    exact ⟨f.upper 0, 0, Metric.mem_closedBall_self (by norm_num), rfl⟩
  refine ⟨z, hz, ?_⟩
  intro L hL _ hc hσ q₀ q₁ q₂ qs
  exact radial_windows_extendible S K hℓ (by linarith) hr (show r < 4*ℓ by linarith)
    (f.configuration (4*ℓ)) (f.configuration_isBounded _) hT hneT
    (fun x hx y hxy => f.configuration_gap ha hx hxy) q hdiam σ hs (hout _ hL) hside hc hσ
    q₀ q₁ q₂ qs

/-- **Local extendibility of `λ(r₀, f)` from the LTQO tests on the windows
of its smooth replacement, with no physical purifier.** -/
theorem replacement_pair_extendible_abstract [NeZero n] {ℓ r R r₀ L : ℝ} (hℓ : 0 < ℓ)
    (hr : r ≤ ℓ) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R/2)
    (hthick : 8*ℓ ≤ rawRecipeReplacementConstant n*r₀) (hL : 2*R ≤ L-3*ℓ)
    (f : HalfLipschitzPair n R) (F : SmoothDiskEmbedding (n+1))
    (hF : IsSmoothReplacement F f r₀)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ r)
    (σ : GlobalState S.siteBasis) :
    let g := F.configuration (Fin.last n) (4*ℓ)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let hT := F.discardedSide_isBounded (Fin.last n) (4*ℓ)
    let X := radialSites S g.discardedSide hT
    let S₀ := S.regionSites g.discardedSide hT
    ∀ [Finite {i // K.support i ⊆ X (L+ℓ)}],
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
  intro g q hT X S₀ _ hc hσ q₀ q₁ q₂ qs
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
  exact radial_windows_extendible S K hℓ (by linarith) hr (show r < 4*ℓ by linarith) g
    (F.configuration_support_isBounded _ _) hT hneT
    (fun x hx y hxy => F.configuration_gap _ ha hx hxy) q hdiam σ
    (hstrong.ambientConfiguration S _ _) hq hcoll hc hσ q₀ q₁ q₂ qs

/-- **Theorem 10.16 on radial windows with an abstract purifier.** The
commuting spherical completion of assumption (2) is a Hamiltonian on the
window `A = X(L+a)` and one fresh site of arbitrary finite basis `Aux`, with
its cap on the fresh site and the outer collar `A ∖ X(L)`. With the inner
LTQO test of the original Hamiltonian and the outer LTQO test of the
completion, every zero-energy state of the window has an extendible marginal
on each weaker configuration inside `X(L)`. -/
theorem radial_window_ground_state_abstract {a L r γ : ℝ} (ha : 0 < a) (hγ : r < γ)
    (g : Configuration (Ambient (n+1))) (hg : Bornology.IsBounded g.support)
    (hT : Bornology.IsBounded g.discardedSide)
    (gap : ∀ x ∈ g.C, ∀ y, dist x y < γ → y ∈ g.support)
    (q : FiniteLocalAxioms.Configuration S.Site) :
    let p := g.ambientConfiguration S hg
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
    ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
      (c : (LocalHamiltonian.adjoin K₀ Aux).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet G)),
    c.IsCommuting (LocalHamiltonian.adjoin K₀ Aux) → K₀.LTQO hGA →
    ((LocalHamiltonian.adjoin K₀ Aux).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet G))
      c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right ({none} ∪ liftSet A)
        (((isLift_liftSet D).subset_iff (isLift_discarded p)).mpr hsmall)) →
    p.Stronger q → ∀ (hinner : q.support ⊆ G), D ⊆ q.D ∪ q.E →
    ∀ (ρ : QState (Basis S.siteBasis A)), K₀.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (H := S.siteBasis) (hinner.trans hGA) ρ) := by
  intro p X A G D K₀ hGA hsmall _ hdiam Aux _ _ c hc hi ho hs hinner hD ρ hρ
  have hVp : Disjoint (A \ G) p.support :=
    Finset.disjoint_left.mpr fun x hx hp =>
      (Finset.mem_sdiff.mp hx).2 (hinner (hs.support_subset hp))
  have hcover := term_cover_of_gap (A := A) K₀ S.position p hdiam (by
    intro x hx y _ hy
    by_contra! hbad
    apply hy
    apply (g.mem_ambientConfiguration_support S hg y).mpr
    exact gap _ ((g.mem_ambientConfiguration_C S hg x).mp hx) _ (hbad.trans_lt hγ))
  exact abstract_ltqo_local_extendibility (H := S.siteBasis) (K := K₀) (Aux := Aux) (X := A)
    (V := A \ G) (G := G) (Z := A) (collar := D)
    ((isLift_liftSet A).sdiff (isLift_liftSet G)) p q hs c hc hGA (Finset.Subset.refl A)
    hinner hi hsmall hD ho hVp hcover ρ hρ

/-- **Theorem 10.16 for `λ(r₀, f)` on the windows of its smooth replacement,
with an abstract purifier.** With `2a ≤ c_sm r₀` and `L ≥ 2R`, assumptions
(1) and (2) on the windows of `λ(a, f̃)` give extendibility of the original
configuration. The completion uses one fresh site of arbitrary basis. -/
theorem replacement_window_ground_state_abstract [NeZero n] {a r r₀ R L : ℝ}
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
    ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
      (c : (LocalHamiltonian.adjoin K₀ Aux).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet (X L))),
    c.IsCommuting (LocalHamiltonian.adjoin K₀ Aux) → K₀.LTQO hGA →
    ((LocalHamiltonian.adjoin K₀ Aux).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet (X L)))
      c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right ({none} ∪ liftSet A)
        (((isLift_liftSet (X a)).subset_iff (isLift_discarded p)).mpr hsmall)) →
    ∀ (ρ : QState (Basis S.siteBasis A)), K₀.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (H := S.siteBasis) (hq.trans hGA) ρ) := by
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
  intro _ hdiam Aux _ _ c hc hi ho
  exact radial_window_ground_state_abstract S K ha hr g (F.configuration_support_isBounded _ a)
    hT (fun x hx y hxy => F.configuration_gap _ ha hx hxy) q hdiam Aux c hc hi ho
    (hstrong.ambientConfiguration S _ _) hq hD

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.radial_windows_extendible,
      ``ExtendibilityPaper.SectionTen.standard_pair_extendible,
      ``ExtendibilityPaper.SectionTen.replacement_pair_extendible_abstract,
      ``ExtendibilityPaper.SectionTen.radial_window_ground_state_abstract,
      ``ExtendibilityPaper.SectionTen.replacement_window_ground_state_abstract] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
