import ExtendibilityPaper.SectionNine.ReverseRecipePhysicalConclusionProposition
import ExtendibilityPaper.SectionNine.ReverseEquatorMaterialRecipe
import ExtendibilityPaper.MainLargerMicroRecovery

/-! Scaled reverse extendibility for the scheduled configuration family.

Physical dimension `n₀+2`. Let `σ` be a global state that is extendible
on the standard configurations of thickness `micro` and radius `r`, with
`micro≤microscopic*r`, the hypothesis of the forward theorem. Then `σ`
is reverse extendible on every standard configuration of thickness
`a≥reverseThreshold n₀*r` and any radius. With the forward theorem it is
extendible and reverse extendible on all configurations of thickness
`s*micro` and radius `s*r` for `s≥commonThreshold n₀*ρ` when `r≤ρ*micro`. The threshold depends only on
the dimension and on the ratio `ρ`. The reference is the reduced global
state on the finite site labels of the configuration itself.

Here the target family is `standardScheduledConfigurations`. The manuscript
also allows arbitrary pairs of half-Lipschitz hemisphere maps.

The state hypotheses are microscopic extendibility and a uniform bound on
the dimension of unit balls. The two-hole presentation of each doubled
source follows by gluing the completed arms across the equatorial slab.

Scale reset. Proposition 9.12 is used with the step bound
`micro≤r/(294912*(2*depth)^2)`, which is `4*micro≤microscopic*r`, four
times stronger than the hypothesis of the forward theorem. The stronger
bound is not assumed. The forward theorem gives extendibility at the
thickness `C*r` and every radius; at the radius
`resetRadiusFactor n₀*r=4*C*r/microscopic` the step bound holds with
equality, and Proposition 9.12 is applied at this pair of scales. The
price is the factor `resetRadiusFactor n₀` in the threshold.

`reverse_of_thickness_step` is the statement without the reset, under the
step bound, with the smaller threshold `recipeThreshold n₀`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry FiniteSystem
universe u

/-- Reverse extendibility of the reduced global state on the finite site
labels of every configuration of a family. -/
def IsReverseExtendible {d : ℕ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient d))
    (σ : GlobalState H.siteBasis) (Γ : Set (MicroRecipe.Configuration (Geometry.Ambient d))) :
    Prop :=
  ∀ q ∈ Γ, ∀ hq : Bornology.IsBounded q.support,
    ReverseExtendible ((QChannel.reindex
      ((q.ambientConfiguration H hq).supportCoordinates H.siteBasis)).mapState
      (σ.state (q.ambientConfiguration H hq).support))

/-- Reverse extendibility on the standard configurations of thickness `a`
and radius `R`. -/
abbrev MicroReverseExtendible {d : ℕ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient d))
    (σ : GlobalState H.siteBasis) (a R : ℝ) : Prop :=
  IsReverseExtendible H σ (MicroRecipe.standardScheduledConfigurations d a R)

variable {n₀ : ℕ}

/-- The geometric hypothesis of Theorem 9.13. Every certified pair of
completed arms in dimension `n₀+2`, with holes tame at the working
radius, has an outer ball with clearance in which its doubled source has
an unmarked presentation as a disk with two holes. -/
def CertifiedSourcesPresented (n₀ : ℕ) : Prop :=
  ∀ {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
    {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a : ℝ} {ha : 0 < a}
    (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha (holeRadiusFactor (n₀+2)*a)),
    ∃ (c : Geometry.Ambient (n₀+2)) (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball c L),
      closure q.support ⊆ closedBall c (L-2*(holeRadiusFactor (n₀+2)*a)) ∧
      Nonempty (CertifiedSourcePresentation Z hL big)

/-- Presentations in every outer ball give the geometric hypothesis. -/
theorem certifiedSourcesPresented_of_all
    (all : ∀ {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
      {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a : ℝ} {ha : 0 < a}
      (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha (holeRadiusFactor (n₀+2)*a))
      {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball c L),
      Nonempty (CertifiedSourcePresentation Z hL big)) :
    CertifiedSourcesPresented n₀ := by
  intro F J Gu Gl q p₀ a ha Z
  obtain ⟨L,hL,big,clear⟩ := exists_enclosure F (Fin.last (n₀+1)) (certified_arms_twentieth Z) ha
    (0 : Geometry.Ambient (n₀+2)) (mul_pos (holeRadiusFactor_pos (n₀+2)) ha)
  exact ⟨0,L,hL,big,clear,all Z hL big⟩

section Constants

/-- The thickness threshold of the recipe in units of the microscopic
radius. -/
def recipeThreshold (n₀ : ℕ) : ℝ := rawRecipeSmoothThreshold (n₀+1) (6*recipeMultiplier n₀) 4

theorem recipeThreshold_pos (n₀ : ℕ) : 0 < recipeThreshold n₀ :=
  rawRecipeSmoothThreshold_pos (n₀+1) (mul_pos (by norm_num) (recipeMultiplier_pos n₀))

/-- The reset radius in units of the microscopic radius. -/
def resetRadiusFactor (n₀ : ℕ) : ℝ :=
  4*MainLargerMicroScales.C (n₀+2)/(MainScales.constants (n₀+2)).microscopic

theorem resetRadiusFactor_pos (n₀ : ℕ) : 0 < resetRadiusFactor n₀ :=
  div_pos (mul_pos (by norm_num) (MainLargerMicroScales.C_pos (n₀+2)))
    (MainScales.constants (n₀+2)).microscopic_pos

/-- The thickness threshold of reverse extendibility in units of the
microscopic radius. -/
def reverseThreshold (n₀ : ℕ) : ℝ := recipeThreshold n₀*resetRadiusFactor n₀

theorem reverseThreshold_pos (n₀ : ℕ) : 0 < reverseThreshold n₀ :=
  mul_pos (recipeThreshold_pos n₀) (resetRadiusFactor_pos n₀)

/-- The common thickness threshold of extendibility and reverse
extendibility. -/
def commonThreshold (n₀ : ℕ) : ℝ := max (MainLargerMicroScales.C (n₀+2)) (reverseThreshold n₀)

theorem commonThreshold_pos (n₀ : ℕ) : 0 < commonThreshold n₀ :=
  lt_max_of_lt_right (reverseThreshold_pos n₀)

/-- The fourfold microscopic bound is the step bound of the circuits. -/
theorem step_of_fourfold {micro r : ℝ}
    (h : 4*micro≤(MainScales.constants (n₀+2)).microscopic*r) :
    micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)) := by
  have colors : (0 : ℝ) < (MainScales.colors (n₀+2) : ℝ) := by
    exact_mod_cast MainScales.colors_pos (n₀+2)
  have depth : ((2*Hairpin.depth n₀ : ℕ):ℝ)=2*(MainScales.colors (n₀+2) : ℝ) := by
    push_cast
    rfl
  change 4*micro≤1/(294912*(MainScales.colors (n₀+2) : ℝ)^2)*r at h
  have eq : r*(1/(294912*(2*(MainScales.colors (n₀+2) : ℝ))^2))=
      1/(294912*(MainScales.colors (n₀+2) : ℝ)^2)*r/4 := by
    field_simp
    ring
  rw [depth,eq]
  linarith

end Constants

/-- The two-hole presentation is available in every enclosure of a certified
source. Choosing one with clearance gives the geometry for the reverse theorem. -/
theorem certifiedSourcesPresented (n : ℕ) : CertifiedSourcesPresented n := by
  apply certifiedSourcesPresented_of_all (n₀ := n)
  intro F J Gu Gl q p₀ a ha Z c L hL big
  exact certifiedPair_puncturedPresentation Z hL big

section Arms
variable {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a τ : ℝ} {ha : 0 < a}

/-- Proposition 9.12 on the actual certified annuli used in Theorem 9.13.
The doubled source, both readout arms, and their common sector state are
constructed from the geometry and the local extendibility hypothesis. -/
theorem reverse_of_certified_annuli
    (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha τ) (hτ : τ≤a/160)
    {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball c L)
    (clear : closure q.support ⊆ closedBall c (L-2*τ))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)))
    (free : ∀ s : H.Site, H.position s∉frontier q.support)
    (hp₀ : Bornology.IsBounded p₀.support) {r : ℝ} (hr : 0 < r)
    (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/16))
    {micro : ℝ} (hμ : 0 < micro) (σ : GlobalState H.siteBasis)
    (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex
      ((p₀.ambientConfiguration H hp₀).supportCoordinates H.siteBasis)).mapState
      (σ.state (p₀.ambientConfiguration H hp₀).support)) := by
  obtain ⟨Q⟩ := certifiedPair_puncturedPresentation Z hL big
  exact reverse_extendible_of_certified_arms Z hτ hL big clear Q H free hp₀ hr hs hμ σ
    extendible step D dim

end Arms

section Thickness
variable {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))} {σ : GlobalState H.siteBasis}
  {micro r a R : ℝ}

/-- Reverse extendibility at every large thickness, under the step bound
at the microscopic scale. -/
theorem reverse_of_thickness_step (present : CertifiedSourcesPresented n₀)
    (hμ : 0 < micro) (hr : 0 < r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (hlarge : recipeThreshold n₀*r≤a) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    MicroReverseExtendible H σ a R := by
  intro q hq hbound
  have hdim : n₀+2≠1 := by omega
  simp only [MicroRecipe.standardScheduledConfigurations,ite_eq_right hdim] at hq
  obtain ⟨p,rfl⟩ := hq
  exact raw_recipe_reverse_extendible hr p hlarge (fun Z => present Z) H hμ σ extendible step D dim

/-- Reverse extendibility at every large thickness, under the microscopic
bound of the forward theorem. -/
theorem reverse_of_thickness (present : CertifiedSourcesPresented n₀)
    (hμ : 0 < micro) (hr : 0 < r)
    (hsmall : micro≤(MainScales.constants (n₀+2)).microscopic*r)
    (hlarge : reverseThreshold n₀*r≤a) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    MicroReverseExtendible H σ a R := by
  have hC := MainLargerMicroScales.C_pos (n₀+2)
  have hm := (MainScales.constants (n₀+2)).microscopic_pos
  -- The reset scales.
  have reset : MicroExtendible H σ (MainLargerMicroScales.C (n₀+2)*r) (resetRadiusFactor n₀*r) :=
    LargerMicroRecovery.larger_micro_of_thickness hμ hr hsmall le_rfl extendible
  have fourfold : 4*(MainLargerMicroScales.C (n₀+2)*r)≤
      (MainScales.constants (n₀+2)).microscopic*(resetRadiusFactor n₀*r) := by
    have eq : (MainScales.constants (n₀+2)).microscopic*(resetRadiusFactor n₀*r)=
        4*(MainLargerMicroScales.C (n₀+2)*r) := by
      unfold resetRadiusFactor
      field_simp
    rw [eq]
  have hlarge' : recipeThreshold n₀*(resetRadiusFactor n₀*r)≤a := by
    have eq : recipeThreshold n₀*(resetRadiusFactor n₀*r)=reverseThreshold n₀*r := by
      unfold reverseThreshold
      ring
    rw [eq]
    exact hlarge
  exact reverse_of_thickness_step present (mul_pos hC hr) (mul_pos (resetRadiusFactor_pos n₀) hr)
    (step_of_fourfold fourfold) hlarge' reset D dim

/-- Extendibility and reverse extendibility at the same large thickness. -/
theorem forward_and_reverse_of_thickness (present : CertifiedSourcesPresented n₀)
    (hμ : 0 < micro) (hr : 0 < r)
    (hsmall : micro≤(MainScales.constants (n₀+2)).microscopic*r)
    (hlarge : commonThreshold n₀*r≤a) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    MicroExtendible H σ a R ∧ MicroReverseExtendible H σ a R := by
  have forward : MainLargerMicroScales.C (n₀+2)*r≤a :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans hlarge
  have backward : reverseThreshold n₀*r≤a :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le).trans hlarge
  exact ⟨LargerMicroRecovery.larger_micro_of_thickness hμ hr hsmall forward extendible,
    reverse_of_thickness present hμ hr hsmall backward extendible D dim⟩

end Thickness

/-- Theorem 9.13. For every bound `ρ` on the ratio of the microscopic
radius to the microscopic thickness there is a threshold `s*`, depending
only on the dimension and on `ρ`, such that a global state extendible on
the standard configurations of thickness `micro` and radius `r` is
extendible and reverse extendible on the standard configurations of
thickness `s*micro` and radius `s*r` for every `s≥s*`. -/
theorem reverse_extendible_scaled_standard (n₀ : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧ sStar=commonThreshold n₀*ρ ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
        {micro r : ℝ}, 0 < micro → 0 < r →
        micro≤(MainScales.constants (n₀+2)).microscopic*r → r≤ρ*micro →
        MicroExtendible H σ micro r →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, sStar ≤ s →
          MicroExtendible H σ (s*micro) (s*r) ∧ MicroReverseExtendible H σ (s*micro) (s*r) := by
  refine ⟨commonThreshold n₀*ρ,mul_pos (commonThreshold_pos n₀) hρ,rfl,?_⟩
  intro H σ micro r hμ hr hsmall ratio extendible D dim s hs
  have hlarge : commonThreshold n₀*r≤ s*micro :=
    calc
      commonThreshold n₀*r≤commonThreshold n₀*(ρ*micro) :=
        mul_le_mul_of_nonneg_left ratio (commonThreshold_pos n₀).le
      _=commonThreshold n₀*ρ*micro := by ring
      _≤ s*micro := mul_le_mul_of_nonneg_right hs hμ.le
  exact forward_and_reverse_of_thickness (certifiedSourcesPresented n₀) hμ hr hsmall hlarge extendible D dim

/-- Theorem 9.13 with constants chosen before all systems, states and
scales: the threshold `s*=commonThreshold n₀*(r/micro)` is the product of
a dimension-only constant and the ratio of the two microscopic scales. -/
theorem exists_reverse_scale_constant (n₀ : ℕ) :
    ∃ T : ℝ, 0 < T ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
        {micro r : ℝ}, 0 < micro → 0 < r →
        micro≤(MainScales.constants (n₀+2)).microscopic*r →
        MicroExtendible H σ micro r →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, T*(r/micro) ≤ s →
          MicroExtendible H σ (s*micro) (s*r) ∧ MicroReverseExtendible H σ (s*micro) (s*r) := by
  refine ⟨commonThreshold n₀,commonThreshold_pos n₀,?_⟩
  intro H σ micro r hμ hr hsmall extendible D dim s hs
  have hlarge : commonThreshold n₀*r≤ s*micro := by
    have scaled := mul_le_mul_of_nonneg_right hs hμ.le
    have eq : commonThreshold n₀*(r/micro)*micro=commonThreshold n₀*r := by
      field_simp
    rw [eq] at scaled
    exact scaled
  exact forward_and_reverse_of_thickness (certifiedSourcesPresented n₀) hμ hr hsmall hlarge extendible D dim

/-- The scheduled-family threshold in the scale variables of the manuscript. A bound on
`r₂/r₀` works for every intermediate radius `r₁ ≤ r₂`. The threshold is
chosen before the system, state and three physical scales. -/
theorem reverse_extendible_at_manuscript_scales (n₀ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀ ≤ (MainScales.constants (n₀+2)).microscopic*r₁ → r₁ ≤ r₂ → r₂ ≤ ρ*r₀ →
        MicroExtendible H σ r₀ r₁ →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, sStar ≤ s →
          MicroExtendible H σ (s*r₀) (s*r₁) ∧ MicroReverseExtendible H σ (s*r₀) (s*r₁) := by
  obtain ⟨sStar,hStar,_,scaled⟩ := reverse_extendible_scaled_standard.{u} n₀ hρ
  exact ⟨sStar,hStar,fun H σ _ _ _ h₀ h₁ small hier bound =>
    scaled H σ h₀ h₁ small (hier.trans bound)⟩

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_certified_annuli,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.certifiedSourcesPresented,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_at_manuscript_scales,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.certifiedSourcesPresented_of_all,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.step_of_fourfold,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_thickness_step,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_thickness,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.forward_and_reverse_of_thickness,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_scaled_standard,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_reverse_scale_constant] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_scaled_standard
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.exists_reverse_scale_constant
