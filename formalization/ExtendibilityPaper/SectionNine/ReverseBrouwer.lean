import ExtendibilityPaper.SectionNine.ReverseRecipePhysicalConclusionProposition
import ExtendibilityPaper.MainBrouwerLargerMicroRecovery
import ExtendibilityPaper.Geometry.HalfLipschitzPairSmoothReplacement
import ExtendibilityPaper.Geometry.HalfLipschitzPairBoundedness
import ExtendibilityPaper.Quantum.HalfLipschitzMicroHypothesis

/-! Theorem 9.13 for the manuscript family, from a presentation of the sources.

The family is `BrouwerFrontend.configurations n r₀ r₁`: the configurations
of all half-Lipschitz pairs of radius `r₁` at thickness `r₀`, with the
interior defined by the integer linking degree. The physical dimension is
`n+1`. The theorems of this file are for `n=n₀+1`, physical dimension at
least two. Dimension one, `n=0`, is not addressed.

`MicroReverseExtendible H σ a R` is reverse extendibility of the reduced
global state on the finite site labels of every configuration of the
family at thickness `a` and radius `R`.

Geometry. For a half-Lipschitz pair `p` of radius `R` and a thickness
`b≤R/2`, `HalfLipschitzPair.exists_smoothReplacement_all_thicknesses`
gives one disk `F` which is tame with equator reach at radius `2*k*b` and
whose configuration at every thickness up to `k*b` is stronger than
`p.configuration b`. `exists_certified_arms_of_disk` is the part of
`exists_thickness_family_certified_arms` that uses only such a disk: at a
thickness `a` with `12a` at most the tame radius, the certified completed
arms exist over `F` relative to any configuration that the configuration
of `F` at thickness `2a` is stronger than. The thickness is then chosen
with no site on the frontier of the support.

Hypotheses on the state. Extendibility on the manuscript family at the
microscopic scales, with `r₀≤microscopic*r₁`, and a uniform bound on the
dimension of unit balls. The scheduled hypothesis consumed by Proposition
9.12 follows from `BrouwerFrontend.microExtendible_iff` and
`HalfLipschitzMicroExtendible.native`. The fourfold step bound is obtained
by the scale reset of `ReverseScaledStandard`: the forward theorem gives
extendibility on the manuscript family at thickness `C*r₁` and radius
`resetFactor n₀*r₁`, where the step bound holds with equality.

Hypothesis on the geometry. `SourcesPresented n₀` is the statement of
`ReversePhysical.CertifiedSourcesPresented n₀`, written here so that this
file does not import its proof. `ReverseBrouwerTheorem` supplies it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace ExtendibilityPaper.SectionNine.ReverseBrouwer
open ExtendibilityPaper.Geometry FiniteSystem ReversePhysical ReverseCompletedArm
universe u

/-- Reverse extendibility of the reduced global state on the finite site
labels of every configuration of the manuscript family at thickness `a`
and radius `R`, in physical dimension `n+1`. -/
def MicroReverseExtendible {n : ℕ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n+1)))
    (σ : GlobalState H.siteBasis) (a R : ℝ) : Prop :=
  ∀ q ∈ BrouwerFrontend.configurations n a R, ∀ hq : Bornology.IsBounded q.support,
    ReverseExtendible ((QChannel.reindex
      ((q.ambientConfiguration H hq).supportCoordinates H.siteBasis)).mapState
      (σ.state (q.ambientConfiguration H hq).support))

/-- The geometric hypothesis: the statement of
`ReversePhysical.CertifiedSourcesPresented n₀`. -/
abbrev SourcesPresented (n₀ : ℕ) : Prop :=
  ∀ {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
    {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a : ℝ} {ha : 0 < a}
    (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha (holeRadiusFactor (n₀+2)*a)),
    ∃ (c : Geometry.Ambient (n₀+2)) (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball c L),
      closure q.support ⊆ closedBall c (L-2*(holeRadiusFactor (n₀+2)*a)) ∧
      Nonempty (CertifiedSourcePresentation Z hL big)

/-- The certified completed arms over one tame disk at one thickness,
relative to any configuration that the configuration of the disk at twice
the thickness is stronger than. -/
theorem exists_certified_arms_of_disk {n : ℕ} {c S : ℝ} (cb : HoleTameCallback (n+1) c)
    (F : SmoothDiskEmbedding (n+1)) (hT : F.IsTameBoundary S)
    (hreach : HasReach (F.equator (Fin.last n)) S) {a : ℝ} (ha : 0 < a) (h12 : 12*a ≤ S)
    {p₀ : MicroRecipe.Configuration (Geometry.Ambient (n+1))}
    (hstrong : MicroRecipe.Configuration.Stronger (F.configuration (Fin.last n) (2*a)) p₀) :
    ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : MicroRecipe.Configuration (Geometry.Ambient (n+1))),
      CertifiedArmsAt F J Gu Gl q p₀ a ha (c*a) := by
  have hT12 : F.IsTameBoundary (12*a) := hT.mono (by positivity) h12
  have hreach12 : HasReach (F.equator (Fin.last n)) (12*a) := hreach.mono h12
  obtain ⟨hR,normal,hcurv,hTube⟩ := hT
  obtain ⟨Gu,Gl,q,hGu,hGl,Su,Sl,tu,tl,CA⟩ :=
    exists_certified_completedArms cb F (Fin.last n) normal hTube hcurv hreach ha h12
  have hocc := CA.occupied
  rw [show 4*(a/4)=a by ring] at hocc
  exact ⟨_,Gu,Gl,q,hT12,hreach12,CA.stronger.trans hstrong,CA.occupied.image,hocc,CA,hGu,hGl,
    Su,Sl,tu,tl⟩

section Constants

/-- The thickness threshold of a pair in units of the microscopic radius. -/
def pairThreshold (n₀ : ℕ) : ℝ := rawRecipeSmoothThreshold (n₀+1) (6*recipeMultiplier n₀) 4

theorem pairThreshold_pos (n₀ : ℕ) : 0 < pairThreshold n₀ :=
  rawRecipeSmoothThreshold_pos (n₀+1) (mul_pos (by norm_num) (recipeMultiplier_pos n₀))

/-- The reset radius in units of the microscopic radius. -/
def resetFactor (n₀ : ℕ) : ℝ :=
  4*MainLargerMicroScales.C (n₀+2)/(MainScales.constants (n₀+2)).microscopic

theorem resetFactor_pos (n₀ : ℕ) : 0 < resetFactor n₀ :=
  div_pos (mul_pos (by norm_num) (MainLargerMicroScales.C_pos (n₀+2)))
    (MainScales.constants (n₀+2)).microscopic_pos

/-- The thickness threshold of reverse extendibility in units of the
microscopic radius. -/
def reverseThreshold (n₀ : ℕ) : ℝ := pairThreshold n₀*resetFactor n₀

theorem reverseThreshold_pos (n₀ : ℕ) : 0 < reverseThreshold n₀ :=
  mul_pos (pairThreshold_pos n₀) (resetFactor_pos n₀)

/-- The common thickness threshold of extendibility and reverse
extendibility. -/
def scaleThreshold (n₀ : ℕ) : ℝ := max (MainLargerMicroScales.C (n₀+2)) (reverseThreshold n₀)

theorem scaleThreshold_pos (n₀ : ℕ) : 0 < scaleThreshold n₀ :=
  lt_max_of_lt_right (reverseThreshold_pos n₀)

/-- The fourfold microscopic bound is the step bound of the circuits. -/
theorem step_of_fourfold {n₀ : ℕ} {micro r : ℝ}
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

/-- The microscopic constant is at most one half. -/
theorem microscopic_le_half (d : ℕ) : (MainScales.constants d).microscopic≤1/2 := by
  have colors : (1 : ℝ)≤(MainScales.colors d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (MainScales.colors_pos d)
  have square : (1 : ℝ)≤(MainScales.colors d : ℝ)^2 := one_le_pow₀ colors
  change 1/(294912*(MainScales.colors d : ℝ)^2)≤1/2
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Under the microscopic bound the thickness is at most half the radius. -/
theorem thickness_le_half {d : ℕ} {r₀ r₁ : ℝ} (hr : 0 < r₁)
    (small : r₀≤(MainScales.constants d).microscopic*r₁) : r₀≤r₁/2 := by
  have h := mul_le_mul_of_nonneg_right (microscopic_le_half d) hr.le
  linarith

end Constants

variable {n₀ : ℕ}

section Pair
variable {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))} {σ : GlobalState H.siteBasis}
  {micro r a R : ℝ}

/-- Proposition 9.12 for one half-Lipschitz pair at a large thickness,
under the scheduled microscopic hypothesis and the step bound. The
reference is the reduced global state on the site labels of
`p.configuration a`. -/
theorem pair_reverse_extendible_step (present : SourcesPresented n₀)
    (p : MicroRecipe.HalfLipschitzPair (n₀+1) R) (hμ : 0 < micro) (hr : 0 < r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (hlarge : pairThreshold n₀*r≤a) (half : a≤R/2) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex
      (((p.configuration a).ambientConfiguration H
        (p.configuration_isBounded a)).supportCoordinates H.siteBasis)).mapState
      (σ.state ((p.configuration a).ambientConfiguration H
        (p.configuration_isBounded a)).support)) := by
  have hmr := mul_pos (recipeMultiplier_pos n₀) hr
  have hk := rawRecipeReplacementConstant_pos (n₀+1)
  have ha : 0 < a := (mul_pos (pairThreshold_pos n₀) hr).trans_le hlarge
  have hscale : 24*(recipeMultiplier n₀*r)≤rawRecipeReplacementConstant (n₀+1)*a := by
    have hh := mul_le_mul_of_nonneg_left hlarge hk.le
    dsimp [pairThreshold,rawRecipeSmoothThreshold] at hh
    rw [max_eq_right (by norm_num : (1:ℝ)≤4)] at hh
    have he : rawRecipeReplacementConstant (n₀+1)*
        (4*(6*recipeMultiplier n₀)/rawRecipeReplacementConstant (n₀+1)*r)=
        24*(recipeMultiplier n₀*r) := by
      field_simp
      ring
    rw [he] at hh
    exact hh
  -- The replacement disk of the pair.
  obtain ⟨F,htame,hreach,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses ha half
  have hS : 24*(recipeMultiplier n₀*r)≤2*rawRecipeReplacementConstant (n₀+1)*a := by
    nlinarith [mul_pos hk ha]
  have hT := htame.mono (by positivity) hS
  have hreach' := hreach.mono hS
  -- A thickness with no site on the frontier of the support.
  obtain ⟨t,window,free⟩ := ReverseSiteFreeThickness.exists_site_free_thickness F
    (Fin.last (n₀+1)) H hmr.le (by linarith : recipeMultiplier n₀*r < 2*(recipeMultiplier n₀*r))
  have ht : 0 < t := hmr.trans window.1
  have hstrong := (hrecipe (2*t) (by positivity) (by linarith [window.2])).1
  obtain ⟨J,Gu,Gl,q,Z₀⟩ := exists_certified_arms_of_disk (holeTameCallback (n₀+2)) F hT hreach'
    ht (by linarith [window.2]) hstrong
  have freeq := Z₀.site_free free
  have τpos : 0 < holeRadiusFactor (n₀+2)*t := mul_pos (holeRadiusFactor_pos (n₀+2)) ht
  have Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q (p.configuration a) t ht
      (holeRadiusFactor (n₀+2)*t) :=
    Z₀.mono τpos (mul_le_mul_of_nonneg_right (holeRadiusFactor_le_tame (n₀+2)) ht.le)
  obtain ⟨c,L,hL,big,clear,⟨presentation⟩⟩ := present Z
  exact reverse_extendible_of_certified_arms Z (holeRadiusFactor_mul_le ht (n₀+2)) hL big clear
    presentation H freeq (p.configuration_isBounded a) hr (working_scale window.1) hμ σ extendible
    step D dim

/-- Reverse extendibility on the manuscript family at every large
thickness, under the scheduled microscopic hypothesis and the step
bound. -/
theorem reverse_of_thickness_step (present : SourcesPresented n₀) (hμ : 0 < micro) (hr : 0 < r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (hlarge : pairThreshold n₀*r≤a) (half : a≤R/2) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    MicroReverseExtendible (n:=n₀+1) H σ a R := by
  intro q hq hbound
  rw [BrouwerFrontend.configurations_eq] at hq
  obtain ⟨p,rfl⟩ := hq
  exact pair_reverse_extendible_step present p hμ hr step hlarge half extendible D dim

/-- Reverse extendibility on the manuscript family at every large
thickness, from extendibility on the manuscript family at the
microscopic scales. -/
theorem reverse_of_thickness (present : SourcesPresented n₀) (hμ : 0 < micro) (hr : 0 < r)
    (hsmall : micro≤(MainScales.constants (n₀+2)).microscopic*r)
    (hlarge : reverseThreshold n₀*r≤a) (half : a≤R/2)
    (extendible : BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    MicroReverseExtendible (n:=n₀+1) H σ a R := by
  have hC := MainLargerMicroScales.C_pos (n₀+2)
  -- The reset scales on the manuscript family.
  have reset : BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ (MainLargerMicroScales.C (n₀+2)*r)
      (resetFactor n₀*r) :=
    BrouwerLargerMicroRecovery.larger_micro_of_thickness hμ hr hsmall le_rfl extendible
  -- The scheduled hypothesis consumed by Proposition 9.12.
  have scheduled : MicroExtendible H σ (MainLargerMicroScales.C (n₀+2)*r) (resetFactor n₀*r) :=
    HalfLipschitzMicroExtendible.native ((BrouwerFrontend.microExtendible_iff H σ _ _).1 reset)
  have fourfold : 4*(MainLargerMicroScales.C (n₀+2)*r)≤
      (MainScales.constants (n₀+2)).microscopic*(resetFactor n₀*r) := by
    have eq : (MainScales.constants (n₀+2)).microscopic*(resetFactor n₀*r)=
        4*(MainLargerMicroScales.C (n₀+2)*r) := by
      have hm := (MainScales.constants (n₀+2)).microscopic_pos
      unfold resetFactor
      field_simp
    rw [eq]
  have hlarge' : pairThreshold n₀*(resetFactor n₀*r)≤a := by
    have eq : pairThreshold n₀*(resetFactor n₀*r)=reverseThreshold n₀*r := by
      unfold reverseThreshold
      ring
    rw [eq]
    exact hlarge
  exact reverse_of_thickness_step present (mul_pos hC hr) (mul_pos (resetFactor_pos n₀) hr)
    (step_of_fourfold fourfold) hlarge' half scheduled D dim

/-- Extendibility and reverse extendibility on the manuscript family at
the same large thickness. -/
theorem forward_and_reverse_of_thickness (present : SourcesPresented n₀)
    (hμ : 0 < micro) (hr : 0 < r)
    (hsmall : micro≤(MainScales.constants (n₀+2)).microscopic*r)
    (hlarge : scaleThreshold n₀*r≤a) (half : a≤R/2)
    (extendible : BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ a R ∧
      MicroReverseExtendible (n:=n₀+1) H σ a R := by
  have forward : MainLargerMicroScales.C (n₀+2)*r≤a :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans hlarge
  have backward : reverseThreshold n₀*r≤a :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le).trans hlarge
  exact ⟨BrouwerLargerMicroRecovery.larger_micro_of_thickness hμ hr hsmall forward extendible,
    reverse_of_thickness present hμ hr hsmall backward half extendible D dim⟩

end Pair

/-- Theorem 9.13 for the manuscript family, from a presentation of the
sources. The threshold depends only on the dimension and on the bound `ρ`
of `r₂/r₀`, and is chosen before the spin system, the state and the three
scales. -/
theorem scaled_of_presented (n₀ : ℕ) (present : SourcesPresented n₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧ sStar=scaleThreshold n₀*ρ ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀≤(MainScales.constants (n₀+2)).microscopic*r₁ → r₁≤r₂ → r₂≤ρ*r₀ →
        BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ r₀ r₁ →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, sStar ≤ s →
          BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ (s*r₀) (s*r₁) ∧
            MicroReverseExtendible (n:=n₀+1) H σ (s*r₀) (s*r₁) := by
  have hStar : 0 < scaleThreshold n₀*ρ := mul_pos (scaleThreshold_pos n₀) hρ
  refine ⟨scaleThreshold n₀*ρ,hStar,rfl,?_⟩
  intro H σ r₀ r₁ r₂ h₀ h₁ small hier bound extendible D dim s hs
  have hs0 : 0 < s := hStar.trans_le hs
  have hlarge : scaleThreshold n₀*r₁ ≤ s*r₀ :=
    calc
      scaleThreshold n₀*r₁ ≤ scaleThreshold n₀*(ρ*r₀) :=
        mul_le_mul_of_nonneg_left (hier.trans bound) (scaleThreshold_pos n₀).le
      _=scaleThreshold n₀*ρ*r₀ := by ring
      _≤ s*r₀ := mul_le_mul_of_nonneg_right hs h₀.le
  have half : s*r₀ ≤ s*r₁/2 :=
    calc
      s*r₀ ≤ s*(r₁/2) := mul_le_mul_of_nonneg_left (thickness_le_half h₁ small) hs0.le
      _=s*r₁/2 := by ring
  exact forward_and_reverse_of_thickness present h₀ h₁ small hlarge half extendible D dim

end ExtendibilityPaper.SectionNine.ReverseBrouwer

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseBrouwer.exists_certified_arms_of_disk,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.pair_reverse_extendible_step,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_of_thickness_step,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_of_thickness,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.forward_and_reverse_of_thickness,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.scaled_of_presented] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseBrouwer.scaled_of_presented
