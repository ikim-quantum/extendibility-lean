import ExtendibilityPaper.SectionTen.ManuscriptCompletionRange

/-! Proposition 10.7 and Corollaries 10.12–10.13 on radial windows of an
arbitrary bounded region, with the exact shift by the interaction range.

`A` is any nonempty bounded region, `X(x)` the sites of `A^{+x}`, and `r`
bounds the distances inside nonidentity terms. The completion lives on
`X(L+ℓ)` and one abstract site.

* The cap of the commuting completion acts on the abstract site and
  `A^{[z, L+ℓ)}` for any `z` with `r ≤ (L-2ℓ) - z`. The choice
  `z = L-2ℓ-r` is Corollary `corollary:commuting_case`, and `z = L-3ℓ` with
  LTQO outside `A^{+4ℓ}` is Corollary
  `corollary:spherical_completion_consolidated`.
* The hypotheses are commutation and one zero-energy state on `X(L+ℓ)`, the
  LTQO tests at `x = L-2ℓ, L-ℓ, L` and the spherical LTQO test. The test at
  `x = L+ℓ`, whose window is `A^{+(L+2ℓ)}`, is not used. -/

noncomputable section
set_option maxHeartbeats 2000000
open Set Metric

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- **Proposition 10.7 on radial windows.** A spherical completion of
`H_{A^{+ρ}}` with cap on `A^{[x, ρ)}` and one abstract site has a commuting
completion with cap on `A^{[x-r, ρ)}` and the same ground states. -/
theorem radial_upgrade_completion {T : Set (Ambient (n+1))} (hT : Bornology.IsBounded T)
    (hneT : T.Nonempty) {ρ₀ x r : ℝ} (hr0 : 0 ≤ r)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ a ∈ K.support i, ∀ b ∈ K.support i,
      dist (S.position a) (S.position b) ≤ r) :
    let X := radialSites S T hT
    let A := X ρ₀
    let K₀ := K.onWindow A
    ∀ [Finite {i // K.support i ⊆ A}] (Aux : Type) [Fintype Aux] [DecidableEq Aux]
      (c : (LocalHamiltonian.adjoin K₀ Aux).SphericalCompletion (liftSet A) {none}
        (liftSet (A \ X x))),
    K.CommutingOn A →
    ∃ c' : (LocalHamiltonian.adjoin K₀ Aux).SphericalCompletion (liftSet A) {none}
        (liftSet (A \ X (x-r))),
      c'.IsCommuting (LocalHamiltonian.adjoin K₀ Aux) ∧
      ∀ (W : Finset (Option S.Site)), {none} ∪ liftSet (A \ X (x-r)) ⊆ W →
        ∀ σ : QState (Basis (AdjoinFamily S.siteBasis Aux) W),
          ((LocalHamiltonian.adjoin K₀ Aux).addCap (liftSet A) ({none} ∪ liftSet (A \ X (x-r)))
            c'.cap c'.cap_projection).ZeroEnergy σ ↔
          ((LocalHamiltonian.adjoin K₀ Aux).addCap (liftSet A) ({none} ∪ liftSet (A \ X x))
            c.cap c.cap_projection).ZeroEnergy σ := by
  intro X A K₀ _ Aux _ _ c hc
  let _ : Fintype {i // K.support i ⊆ A} := Fintype.ofFinite _
  refine abstract_upgrade_completion (H := S.siteBasis) K₀ Aux c (K.commuting_onWindow hc)
    (Finset.sdiff_subset_sdiff_right A (radialSites_mono S hT (by linarith)))
    Finset.sdiff_subset ?_
  intro i hi hq hnd y hy
  obtain ⟨x₀, hx₀s, hx₀V⟩ := Finset.not_disjoint_iff.mp hnd
  refine Finset.mem_sdiff.mpr ⟨hi hy, fun hyU => ?_⟩
  have hylt := (mem_thickening_iff_infDist_lt hneT).mp ((S.mem_regionSites _ _ y).mp hyU)
  have htri : infDist (S.position x₀) T ≤ infDist (S.position y) T +
      dist (S.position x₀) (S.position y) := infDist_le_infDist_add_dist
  have hd := hdiam i.val hq x₀ hx₀s y hy
  apply (Finset.mem_sdiff.mp hx₀V).2
  exact (S.mem_regionSites _ _ x₀).mpr ((mem_thickening_iff_infDist_lt hneT).mpr (by linarith))

/-- **The commuting completion on radial windows, with the cap collar
`A^{[z, L+ℓ)}` and LTQO outside `A^{+d'}`.** -/
theorem radial_commuting_completion {T : Set (Ambient (n+1))} (hT : Bornology.IsBounded T)
    (hneT : T.Nonempty) {L ℓ r z d' : ℝ} (hℓ : 0 < ℓ) (hL : 3*ℓ ≤ L) (hr0 : 0 ≤ r)
    (hz : 0 < z) (hzr : r ≤ (L-2*ℓ) - z) (hd' : ℓ ≤ d')
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ a ∈ K.support i, ∀ b ∈ K.support i,
      dist (S.position a) (S.position b) ≤ r) :
    let X := radialSites S T hT
    let S₀ := S.regionSites T hT
    let A := X (L+ℓ)
    let K₀ := K.onWindow A
    ∀ [Finite {i // K.support i ⊆ A}],
    K.CommutingOn A → ∀ (ρ : QState (Basis S.siteBasis A)), K.ZeroEnergy ρ →
    K.LTQO (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith)) →
    K.LTQO (radialSites_mono S hT (show L-ℓ ≤ L by linarith)) →
    K.LTQO (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    SphericalLTQO K
      (Finset.sdiff_subset_sdiff_right (X L) (radialSites_mono S hT (show ℓ ≤ L-ℓ by linarith)))
      (Finset.sdiff_subset_sdiff_right (X L) (base_subset_radial S hT hℓ))
      (Finset.sdiff_subset : X L \ S₀ ⊆ X L)
      (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    ∃ c : (LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)).SphericalCompletion (liftSet A)
        {none} (liftSet A \ liftSet (X z)),
      c.IsCommuting (LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)) ∧
      ((LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)).addCap (liftSet A)
        ({none} ∪ (liftSet A \ liftSet (X z))) c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A)
            (liftSet_mono ((base_subset_radial S hT hℓ).trans (radialSites_mono S hT hd'))))) := by
  intro X S₀ A K₀ _ hc ρ hzρ q₀ q₁ q₂ qs
  have hin {s t : ℝ} (h : s ≤ t) : X s ⊆ X t := radialSites_mono S hT h
  have hsep : ShellSeparated K (X (L+ℓ)) (X (L-2*ℓ)) (X z) := by
    intro i hn _ x hx hxs y hy hyZ
    have hlt := sublevel_range_separation (A := X (L+ℓ)) (Z := X z) (I := X (L-2*ℓ))
      S.position hneT hzr (fun y hy => (S.mem_regionSites _ _ y).mp hy)
      (fun x _ hx => (S.mem_regionSites _ _ x).mpr hx) x hxs y hyZ
    exact (not_lt_of_ge (hdiam i hn x hx y hy)) hlt
  exact abstract_commuting_completion_window (H := S.siteBasis) K (S := S₀) (D := X ℓ)
    (D' := X d') (Z := X z) (I₀ := X (L-2*ℓ)) (I₁ := X (L-ℓ)) (W := X L) (A := X (L+ℓ))
    hc (base_subset_radial S hT hℓ) (hin hd') (hin (by linarith))
    (base_subset_radial S hT hz) (hin (by linarith)) (hin (by linarith)) (hin (by linarith))
    (hin (by linarith)) hsep q₀ q₁ q₂ qs ρ hzρ

/-- **Corollary 10.12 on radial windows.** The cap of the commuting
completion acts on the abstract site and `A^{[L-2ℓ-r, L+ℓ)}`, and the
completion satisfies `(A^{[ℓ,∞)}, A^{[0,ℓ)})`-LTQO. -/
theorem radial_corollary_commuting_case {T : Set (Ambient (n+1))}
    (hT : Bornology.IsBounded T) (hneT : T.Nonempty) {L ℓ r : ℝ} (hℓ : 0 < ℓ) (hL : 3*ℓ < L)
    (hr0 : 0 ≤ r) (hr : r ≤ ℓ)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ a ∈ K.support i, ∀ b ∈ K.support i,
      dist (S.position a) (S.position b) ≤ r) :
    let X := radialSites S T hT
    let S₀ := S.regionSites T hT
    let A := X (L+ℓ)
    let K₀ := K.onWindow A
    ∀ [Finite {i // K.support i ⊆ A}],
    K.CommutingOn A → ∀ (ρ : QState (Basis S.siteBasis A)), K.ZeroEnergy ρ →
    K.LTQO (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith)) →
    K.LTQO (radialSites_mono S hT (show L-ℓ ≤ L by linarith)) →
    K.LTQO (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    SphericalLTQO K
      (Finset.sdiff_subset_sdiff_right (X L) (radialSites_mono S hT (show ℓ ≤ L-ℓ by linarith)))
      (Finset.sdiff_subset_sdiff_right (X L) (base_subset_radial S hT hℓ))
      (Finset.sdiff_subset : X L \ S₀ ⊆ X L)
      (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    ∃ c : (LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)).SphericalCompletion (liftSet A)
        {none} (liftSet A \ liftSet (X (L-2*ℓ-r))),
      c.IsCommuting (LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)) ∧
      ((LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)).addCap (liftSet A)
        ({none} ∪ (liftSet A \ liftSet (X (L-2*ℓ-r)))) c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A)
            (liftSet_mono (base_subset_radial S hT hℓ)))) :=
  radial_commuting_completion S K hT hneT hℓ hL.le hr0 (by linarith) (by linarith) le_rfl hdiam

/-- **Corollary 10.13 on radial windows.** With `L' = L-3ℓ` and `ℓ' = 4ℓ`, the
cap acts on the abstract site and `A^{[L', L'+ℓ')}`, and the completion
satisfies `(A^{[ℓ',∞)}, A^{[0,ℓ')})`-LTQO. -/
theorem radial_corollary_consolidated {T : Set (Ambient (n+1))}
    (hT : Bornology.IsBounded T) (hneT : T.Nonempty) {L ℓ r : ℝ} (hℓ : 0 < ℓ) (hL : 3*ℓ < L)
    (hr0 : 0 ≤ r) (hr : r ≤ ℓ)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ a ∈ K.support i, ∀ b ∈ K.support i,
      dist (S.position a) (S.position b) ≤ r) :
    let X := radialSites S T hT
    let S₀ := S.regionSites T hT
    let A := X (L+ℓ)
    let K₀ := K.onWindow A
    ∀ [Finite {i // K.support i ⊆ A}],
    K.CommutingOn A → ∀ (ρ : QState (Basis S.siteBasis A)), K.ZeroEnergy ρ →
    K.LTQO (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith)) →
    K.LTQO (radialSites_mono S hT (show L-ℓ ≤ L by linarith)) →
    K.LTQO (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    SphericalLTQO K
      (Finset.sdiff_subset_sdiff_right (X L) (radialSites_mono S hT (show ℓ ≤ L-ℓ by linarith)))
      (Finset.sdiff_subset_sdiff_right (X L) (base_subset_radial S hT hℓ))
      (Finset.sdiff_subset : X L \ S₀ ⊆ X L)
      (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) →
    ∃ c : (LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)).SphericalCompletion (liftSet A)
        {none} (liftSet A \ liftSet (X (L-3*ℓ))),
      c.IsCommuting (LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)) ∧
      ((LocalHamiltonian.adjoin K₀ (Basis S.siteBasis A)).addCap (liftSet A)
        ({none} ∪ (liftSet A \ liftSet (X (L-3*ℓ)))) c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A)
            (liftSet_mono ((base_subset_radial S hT hℓ).trans
              (radialSites_mono S hT (show ℓ ≤ 4*ℓ by linarith)))))) :=
  radial_commuting_completion S K hT hneT hℓ hL.le hr0 (by linarith) (by linarith)
    (by linarith) hdiam

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.radial_upgrade_completion,
      ``ExtendibilityPaper.SectionTen.radial_commuting_completion,
      ``ExtendibilityPaper.SectionTen.radial_corollary_commuting_case,
      ``ExtendibilityPaper.SectionTen.radial_corollary_consolidated] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
