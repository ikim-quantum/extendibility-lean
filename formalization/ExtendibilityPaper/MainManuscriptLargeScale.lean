import ExtendibilityPaper.MainHalfLipschitzRecovery
import ExtendibilityPaper.MainHalfLipschitzLargeSmoothRecovery
import ExtendibilityPaper.Geometry.HalfLipschitzPairLinking
import ExtendibilityPaper.Geometry.SmoothDiskLinking

/-!
# Large-scale main theorems with the manuscript's literal definitions

Hypotheses and conclusions here use the manuscript's own linking-degree
definitions for every abstract degree `D : SphereDegree (Ambient (n+1))`:
the microscopic family is `manuscriptConfigurations n D micro r` and the smooth
target is `F.manuscriptSmoothConfiguration D i a`, both built from
`linkingInterior D`. All constants (`C`, `T`, `c A S`, `G`, `ε`) are chosen
before `D` and are independent of the degree. Each statement is a thin
corollary of the proved half-Lipschitz / scheduled results, via
`manuscriptConfigurations_eq` and `manuscriptSmoothConfiguration_eq`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.ManuscriptLargeScale
open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe Set Metric
universe u uI uA

/-- Microscopic extendibility of a global state over the manuscript family `Λ(micro, r)`. -/
abbrev ManuscriptMicroExtendible {n : ℕ} (D : SphereDegree (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
    (g : GlobalState H.siteBasis) (micro r : ℝ) : Prop :=
  GlobalSource.IsExtendible g (manuscriptConfigurations n D micro r)

theorem manuscriptMicroExtendible_iff {n : ℕ} (D : SphereDegree (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
    (g : GlobalState H.siteBasis) (micro r : ℝ) :
    ManuscriptMicroExtendible D H g micro r ↔ HalfLipschitzMicroExtendible H g micro r := by
  unfold ManuscriptMicroExtendible HalfLipschitzMicroExtendible
  rw [manuscriptConfigurations_eq]

theorem manuscriptFiniteExtendible_iff {n : ℕ} (D : SphereDegree (Ambient (n+1)))
    {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
    {U : Set (Ambient (n+1))} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (micro r : ℝ) :
    FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) ↔
      FiniteSource.IsExtendible hU σ (halfLipschitzConfigurations n micro r) := by
  rw [manuscriptConfigurations_eq]

/-! ## T10 / T11 -/

theorem larger_micro_thickness (n : ℕ) :
    ∃C : ℝ, 0<C ∧
      ∀ (D : SphereDegree (Ambient (n+1)))
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0 < micro → 0<r →
        micro≤(MainScales.constants (n+1)).microscopic*r → C*r≤a →
        ManuscriptMicroExtendible D H g micro r → ManuscriptMicroExtendible D H g a R := by
  obtain ⟨C,hC,h⟩ := HalfLipschitzRecovery.larger_micro_thickness.{u} n
  refine ⟨C,hC,fun D H g micro r a R hm hr hs hl hg => ?_⟩
  exact (manuscriptMicroExtendible_iff D H g a R).2
    (h H g micro r a R hm hr hs hl ((manuscriptMicroExtendible_iff D H g micro r).1 hg))

theorem larger_micro_ratio_bound (n : ℕ) :
    ∃C : ℝ, 0<C ∧ ∀α : ℝ, 0<α →
      ∀ (D : SphereDegree (Ambient (n+1)))
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
        (micro r R : ℝ), 0 < micro → 0<r →
        micro≤(MainScales.constants (n+1)).microscopic*r → (C/α)*r≤R →
        ManuscriptMicroExtendible D H g micro r → ManuscriptMicroExtendible D H g (α*R) R := by
  obtain ⟨C,hC,h⟩ := HalfLipschitzRecovery.larger_micro_ratio_bound.{u} n
  refine ⟨C,hC,fun α hα D H g micro r R hm hr hs hl hg => ?_⟩
  exact (manuscriptMicroExtendible_iff D H g _ R).2
    (h α hα H g micro r R hm hr hs hl ((manuscriptMicroExtendible_iff D H g micro r).1 hg))

theorem larger_micro_all_dimensions (n : ℕ) {α : ℝ} (hα : 0<α) :
    ∃T : ℝ, 0<T ∧ T=MainLargerMicroScales.C (n+1)/α ∧
      ∀ (D : SphereDegree (Ambient (n+1)))
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0 < micro → 0<r →
        micro≤(MainScales.constants (n+1)).microscopic*r →
        T*r≤R → α*R≤a →
        ManuscriptMicroExtendible D H g micro r → ManuscriptMicroExtendible D H g a R := by
  obtain ⟨T,hT,hTe,h⟩ := HalfLipschitzRecovery.larger_micro_all_dimensions.{u} n hα
  refine ⟨T,hT,hTe,fun D H g micro r a R hm hr hs hl hl' hg => ?_⟩
  exact (manuscriptMicroExtendible_iff D H g a R).2
    (h H g micro r a R hm hr hs hl hl' ((manuscriptMicroExtendible_iff D H g micro r).1 hg))

/-! ## T9 -/

/-- Constants precede the degree, system, state, microscopic radii and shapes. -/
def ManuscriptUniformRecovery (n : ℕ) (c A S : ℝ) : Prop :=
  ∀ (D : SphereDegree (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
    (micro r : ℝ), 0 < micro → 0<r → micro≤c*r →
      ManuscriptMicroExtendible D H g micro r →
    ∀ (F : SmoothDiskEmbedding (n+1)) (i : Fin (n+1)) (R : ℝ),
      F.IsTameBoundary R → HasReach (F.equator i) R →
    ∀ (a : ℝ), A*r≤a → S*a≤R →
      ((F.manuscriptSmoothConfiguration D i a).ambientConfiguration H
        (by rw [F.manuscriptSmoothConfiguration_eq]; exact F.configuration_isBounded i a)).Extendible
        H.siteBasis (g.state ((F.manuscriptSmoothConfiguration D i a).ambientConfiguration H
          (by rw [F.manuscriptSmoothConfiguration_eq]; exact F.configuration_isBounded i a)).support)

theorem uniform_tame_smooth_recovery (n : ℕ) :
    ManuscriptUniformRecovery.{u} n (MainLargeSmoothScales.microscopic (n+1))
      (MainLargeSmoothScales.thicknessMultiplier (n+1))
      (MainLargeSmoothScales.reachMultiplier (n+1)) := by
  intro D H g micro r hmicro hr hsmall hglobal F i R htame hΓ a hthick hreach
  have key := HalfLipschitzLargeSmoothRecovery.uniform_tame_smooth_recovery.{u} n H g micro r
    hmicro hr hsmall ((manuscriptMicroExtendible_iff D H g micro r).1 hglobal) F i R htame hΓ a
    hthick hreach
  have aux : ∀ (c : Configuration (Ambient (n+1))) (h : c = F.configuration i a)
      (hb : Bornology.IsBounded c.support),
      (c.ambientConfiguration H hb).Extendible H.siteBasis
        (g.state (c.ambientConfiguration H hb).support) := by
    intro c h hb
    subst h
    exact key
  exact aux _ (F.manuscriptSmoothConfiguration_eq D i a) _

theorem exists_uniform_tame_smooth_recovery (n : ℕ) :
    ∃ c A S : ℝ, 0<c ∧ 0<A ∧ 0<S ∧ ManuscriptUniformRecovery.{u} n c A S :=
  ⟨_,_,_,MainLargeSmoothScales.microscopic_pos (n+1),
    MainLargeSmoothScales.thicknessMultiplier_pos (n+1),
    MainLargeSmoothScales.reachMultiplier_pos (n+1),uniform_tame_smooth_recovery n⟩

/-! ## T12 / T14: the guard `G` is chosen before the degree. -/

theorem exists_manuscript_recovery_guard {n : ℕ} (F : SmoothDiskEmbedding (n+1))
    (i : Fin (n+1)) {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (ha : 0<a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n+1)*a≤R) :
    ∃ G : ℝ, 0<G ∧ ∀ D : SphereDegree (Ambient (n+1)),
      ∃ hsupport : (F.manuscriptSmoothConfiguration D i a).support⊆closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0<r) (_hmicro : 0 < micro)
        (_hsmall : micro≤MainLargeSmoothScales.microscopic (n+1)*r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier (n+1)*r≤a)
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
        ((F.manuscriptSmoothConfiguration D i a).ambientConfiguration H
          (hU.subset (hsupport.trans hguard))).Extendible H.siteBasis
          (FiniteSource.reference hU σ (F.manuscriptSmoothConfiguration D i a)
            (hsupport.trans hguard)) := by
  obtain ⟨G,hG,hsupport,hrec⟩ := F.exists_halfLipschitz_recovery_guard.{u} i htame hΓ ha hreach
  refine ⟨G,hG,fun D => ?_⟩
  have h := F.manuscriptSmoothConfiguration_eq D i a
  generalize F.manuscriptSmoothConfiguration D i a = c at h ⊢
  subst h
  refine ⟨hsupport,?_⟩
  intro r micro hr hmicro hsmall hthick H U hU hguard σ hσ
  exact hrec r micro hr hmicro hsmall hthick H U hU hguard σ
    ((manuscriptFiniteExtendible_iff D hU σ micro r).1 hσ)

theorem exists_manuscript_recovery_guard_with_exterior {n : ℕ} (F : SmoothDiskEmbedding (n+1))
    (i : Fin (n+1)) {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (ha : 0<a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n+1)*a≤R) :
    ∃ G : ℝ, 0<G ∧ ∀ D : SphereDegree (Ambient (n+1)),
      ∃ hsupport : (F.manuscriptSmoothConfiguration D i a).support⊆closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0<r) (_hmicro : 0 < micro)
        (_hsmall : micro≤MainLargeSmoothScales.microscopic (n+1)*r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier (n+1)*r≤a)
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
        FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u,0,uA} H.siteBasis
          ((F.manuscriptSmoothConfiguration D i a).ambientConfiguration H
            (hU.subset (hsupport.trans hguard)))
          (FiniteSource.reference hU σ (F.manuscriptSmoothConfiguration D i a)
            (hsupport.trans hguard)) := by
  obtain ⟨G,hG,hsupport,hrec⟩ :=
    F.exists_halfLipschitz_recovery_guard_with_exterior.{u,uA} i htame hΓ ha hreach
  refine ⟨G,hG,fun D => ?_⟩
  have h := F.manuscriptSmoothConfiguration_eq D i a
  generalize F.manuscriptSmoothConfiguration D i a = c at h ⊢
  subst h
  refine ⟨hsupport,?_⟩
  intro r micro hr hmicro hsmall hthick H U hU hguard σ hσ
  exact hrec r micro hr hmicro hsmall hthick H U hU hguard σ
    ((manuscriptFiniteExtendible_iff D hU σ micro r).1 hσ)

/-! ## T13: finite catalog -/

/-- Recovery of one configuration inside a guard region, with the support proof abstracted.
Stating the catalog transport through this abbreviation (rather than inlining the dependent
`reference` term at an opaque configuration `c j`) avoids a `whnf` blow-up in the elaborator. -/
abbrev ConfigurationRecovers {n : ℕ} (c : Configuration (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (U : Set (Ambient (n+1)))
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) (hg : c.support ⊆ U) : Prop :=
  (c.ambientConfiguration H (hU.subset hg)).Extendible H.siteBasis
    (FiniteSource.reference hU σ c hg)

/-- Exterior-recovery analogue of `ConfigurationRecovers`. -/
abbrev ConfigurationExteriorRecovers {n : ℕ} (c : Configuration (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (U : Set (Ambient (n+1)))
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) (hg : c.support ⊆ U) : Prop :=
  FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u,0,uA} H.siteBasis
    (c.ambientConfiguration H (hU.subset hg)) (FiniteSource.reference hU σ c hg)

/-- Transport of the catalog conclusion along `c j = c' j`. -/
theorem catalog_transport {n : ℕ} {ι : Type uI} (c c' : ι → Configuration (Ambient (n+1)))
    (h : c = c') (G ε : ℝ) (D : SphereDegree (Ambient (n+1)))
    (hs : ∀ j, (c' j).support ⊆ closedBall 0 G)
    (hrec : ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0 < micro → micro≤(MainScales.constants (n+1)).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
      ∀j, ConfigurationRecovers (c' j) H U hU σ ((hs j).trans hguard)) :
    ∃hsupport : ∀j, (c j).support ⊆ closedBall 0 G,
      ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0 < micro → micro≤(MainScales.constants (n+1)).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
      ∀j, ConfigurationRecovers (c j) H U hU σ ((hsupport j).trans hguard) := by
  subst h
  exact ⟨hs, hrec⟩

/-- Transport of the exterior-recovery catalog conclusion along `c = c'`. -/
theorem catalog_exterior_transport.{uA'} {n : ℕ} {ι : Type uI}
    (c c' : ι → Configuration (Ambient (n+1)))
    (h : c = c') (G ε : ℝ) (D : SphereDegree (Ambient (n+1)))
    (hs : ∀ j, (c' j).support ⊆ closedBall 0 G)
    (hrec : ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0 < micro → micro≤(MainScales.constants (n+1)).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
      ∀j, ConfigurationExteriorRecovers.{u,uA'} (c' j) H U hU σ ((hs j).trans hguard)) :
    ∃hsupport : ∀j, (c j).support ⊆ closedBall 0 G,
      ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0 < micro → micro≤(MainScales.constants (n+1)).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
      ∀j, ConfigurationExteriorRecovers.{u,uA'} (c j) H U hU σ ((hsupport j).trans hguard) := by
  subst h
  exact ⟨hs, hrec⟩

section Catalog
variable {n : ℕ} {ι : Type uI} [Fintype ι]
variable (F : ι → SmoothDiskEmbedding (n+1)) (i : ι → Fin (n+1)) (R a : ι → ℝ)
variable (htame : ∀j, (F j).IsTameBoundary (R j))
variable (hreach : ∀j, HasReach ((F j).equator (i j)) (R j))
variable (ha : ∀j, 0<a j) (haR : ∀j, a j≤R j/4)

include htame hreach ha haR in
theorem exists_catalog_recovery_guard :
    ∃G ε : ℝ, 0<G ∧ 0<ε ∧ ∀ D : SphereDegree (Ambient (n+1)),
      ∃hsupport : ∀j, ((F j).manuscriptSmoothConfiguration D (i j) (a j)).support⊆closedBall 0 G,
      ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0 < micro → micro≤(MainScales.constants (n+1)).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
      ∀j, (((F j).manuscriptSmoothConfiguration D (i j) (a j)).ambientConfiguration H
          (hU.subset ((hsupport j).trans hguard))).Extendible H.siteBasis
        (FiniteSource.reference hU σ ((F j).manuscriptSmoothConfiguration D (i j) (a j))
          ((hsupport j).trans hguard)) := by
  obtain ⟨G,ε,hG,hε,hsupport,hrec⟩ :=
    SmoothDiskEmbedding.exists_catalog_recovery_guard.{u,uI} F i R a htame hreach ha haR
  refine ⟨G,ε,hG,hε,fun D => ?_⟩
  refine catalog_transport (fun j => (F j).manuscriptSmoothConfiguration D (i j) (a j))
    (fun j => (F j).configuration (i j) (a j))
    (funext fun j => (F j).manuscriptSmoothConfiguration_eq D (i j) (a j)) G ε D hsupport ?_
  intro r hr hε' micro hmicro hsmall H U hU hguard σ hσ
  exact hrec r hr hε' micro hmicro hsmall H U hU hguard σ
    (Geometry.MicroRecipe.FiniteSource.halfLipschitz_to_scheduled
      ((manuscriptFiniteExtendible_iff D hU σ micro r).1 hσ))

include htame hreach ha haR in
theorem exists_catalog_recovery_guard_with_exterior :
    ∃G ε : ℝ, 0<G ∧ 0<ε ∧ ∀ D : SphereDegree (Ambient (n+1)),
      ∃hsupport : ∀j, ((F j).manuscriptSmoothConfiguration D (i j) (a j)).support⊆closedBall 0 G,
      ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0 < micro → micro≤(MainScales.constants (n+1)).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (manuscriptConfigurations n D micro r) →
      ∀j, FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u,0,uA} H.siteBasis
        (((F j).manuscriptSmoothConfiguration D (i j) (a j)).ambientConfiguration H
          (hU.subset ((hsupport j).trans hguard)))
        (FiniteSource.reference hU σ ((F j).manuscriptSmoothConfiguration D (i j) (a j))
          ((hsupport j).trans hguard)) := by
  obtain ⟨G,ε,hG,hε,hsupport,hrec⟩ :=
    SmoothDiskEmbedding.exists_catalog_recovery_guard_with_exterior.{u,uI,uA}
      F i R a htame hreach ha haR
  refine ⟨G,ε,hG,hε,fun D => ?_⟩
  refine catalog_exterior_transport.{u,uI,uA} (fun j => (F j).manuscriptSmoothConfiguration D (i j) (a j))
    (fun j => (F j).configuration (i j) (a j))
    (funext fun j => (F j).manuscriptSmoothConfiguration_eq D (i j) (a j)) G ε D hsupport ?_
  intro r hr hε' micro hmicro hsmall H U hU hguard σ hσ
  exact hrec r hr hε' micro hmicro hsmall H U hU hguard σ
    (Geometry.MicroRecipe.FiniteSource.halfLipschitz_to_scheduled
      ((manuscriptFiniteExtendible_iff D hU σ micro r).1 hσ))

end Catalog

end ExtendibilityPaper.ManuscriptLargeScale

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ManuscriptLargeScale.manuscriptMicroExtendible_iff,
      ``ExtendibilityPaper.ManuscriptLargeScale.manuscriptFiniteExtendible_iff,
      ``ExtendibilityPaper.ManuscriptLargeScale.larger_micro_thickness,
      ``ExtendibilityPaper.ManuscriptLargeScale.larger_micro_ratio_bound,
      ``ExtendibilityPaper.ManuscriptLargeScale.larger_micro_all_dimensions,
      ``ExtendibilityPaper.ManuscriptLargeScale.uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_manuscript_recovery_guard,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_manuscript_recovery_guard_with_exterior,
      ``ExtendibilityPaper.ManuscriptLargeScale.catalog_transport,
      ``ExtendibilityPaper.ManuscriptLargeScale.catalog_exterior_transport,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_catalog_recovery_guard,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_catalog_recovery_guard_with_exterior] do
    unless (←getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
