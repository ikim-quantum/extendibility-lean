import ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
import ExtendibilityPaper.SectionNine.ReverseSiteFreeThicknessRecipe

/-! # Certified completed arms of Theorem 9.13

The two holes are the default holes of `ReverseArmMetricDisk` about the two
poles of the last coordinate. With the threshold
`rawRecipeSmoothThreshold n (6*m) 4*r ≤ b` the replacement disk `F` of a
standard configuration is tame with radius `24*m*r`, so `12*a` is at most
the tame radius for every thickness `a` up to `2*m*r`. At each such
thickness the default holes are images of smooth disks `Gu` and `Gl`, the
completed arms hold on these two disks with separation `a/4`, and the
resulting configuration is stronger than the original one.

Tameness of the holes enters through `HoleTameCallback c`: every smooth
disk whose image is a default hole of thickness `a` is tame at radius
`c*a`. The callback is applied to the same disks `Gu` and `Gl`. The data at
one thickness are collected in `CertifiedArmsAt`.

For a spin system the thickness is selected strictly between `m*r` and
`2*m*r` such that no site lies on the frontier of the support. The disk `F`
does not depend on the spin system and no state enters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Set Metric

namespace ExtendibilityPaper.SectionNine
open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe
  ReverseParallelCore ReverseCompletedArm
  ReverseCompletedArmTameness ReverseArmHeightWall ReverseArmMetricDisk
universe u

/-- Tameness of the default holes with factor `c`: every smooth disk whose
image is the default hole of thickness `a` about a pole of a disk of tame
radius at least `12*a`, whose near patch has reach the tame radius, is tame
as an embedded hypersurface at radius `c*a`. -/
def HoleTameCallback (d : ℕ) [NeZero d] (c : ℝ) : Prop :=
  ∀ (F : SmoothDiskEmbedding d) (n : Ambient d) (_ : ‖n‖ = 1)
    (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
    (_ : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
    (_ : F.toImmersedRegion.CurvatureBound normal R) (_ : HasReach (nearPatch F n) R)
    {a : ℝ} (ha : 0 < a) (_ : 12*a ≤ R) (G : SmoothDiskEmbedding d),
    G.image = defaultHole F n a ha → G.IsTameBoundary (c*a)

/-- The certified completed arms over the disk `F` at thickness `a`,
relative to a reference configuration `p₀`. The holes `Gu` and `Gl` are
smooth disks whose images are the default holes about the two poles. They
are tame at radius `τ`, they are admissible holes with a metric wall, and
the completed arms hold on them with separation `a/4`. -/
structure CertifiedArmsAt {n : ℕ} (F J Gu Gl : SmoothDiskEmbedding (n+1))
    (q p₀ : Configuration (Ambient (n+1))) (a : ℝ) (ha : 0 < a) (τ : ℝ) : Prop where
  tame : F.IsTameBoundary (12*a)
  reach : HasReach (F.equator (Fin.last n)) (12*a)
  stronger : Configuration.Stronger q p₀
  core : J.image = q.C
  occupied : OccupiedCut J (Fin.last n) q a
  arms : CompletedArms F (Fin.last n) a (a/4) J q Gu Gl
  upper_image : Gu.image = defaultHole F (EuclideanSpace.single (Fin.last n) (1:ℝ)) a ha
  lower_image : Gl.image = defaultHole F (-EuclideanSpace.single (Fin.last n) (1:ℝ)) a ha
  upper_sandwich : MetricSandwich F (EuclideanSpace.single (Fin.last n) (1:ℝ)) a (5*a/4)
    (3*a/2 + a/1024) Gu.image
  lower_sandwich : MetricSandwich F (-EuclideanSpace.single (Fin.last n) (1:ℝ)) a (5*a/4)
    (3*a/2 + a/1024) Gl.image
  upper_tame : Gu.IsTameBoundary τ
  lower_tame : Gl.IsTameBoundary τ

namespace CertifiedArmsAt
variable {n : ℕ} {F J Gu Gl : SmoothDiskEmbedding (n+1)} {q p₀ : Configuration (Ambient (n+1))}
  {a τ : ℝ} {ha : 0 < a}

theorem tau_pos (Z : CertifiedArmsAt F J Gu Gl q p₀ a ha τ) : 0 < τ := Z.upper_tame.1

/-- The tame radius of the holes may be lowered. -/
theorem mono (Z : CertifiedArmsAt F J Gu Gl q p₀ a ha τ) {τ' : ℝ} (hτ' : 0 < τ') (le : τ' ≤ τ) :
    CertifiedArmsAt F J Gu Gl q p₀ a ha τ' :=
  { Z with
    upper_tame := Z.upper_tame.mono hτ' le
    lower_tame := Z.lower_tame.mono hτ' le }

/-- A thickness with no site on the frontier of the support of the disk
has no site on the frontier of the support of the certified arms. -/
theorem site_free (Z : CertifiedArmsAt F J Gu Gl q p₀ a ha τ)
    {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
    (free : ∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last n) a).support) :
    ∀ s : H.Site, H.position s ∉ frontier q.support :=
  completedArms_site_free Z.arms free

end CertifiedArmsAt

/-- The certified completed arms over one tame disk at one thickness. The
default holes about the two poles of the coordinate `i` are images of
smooth disks, both disks are tame at radius `c*a` by the callback, and the
completed arms hold on them with separation `a/4`. -/
theorem exists_certified_completedArms {d : ℕ} [NeZero d] {c : ℝ}
    (cb : HoleTameCallback d c) (F : SmoothDiskEmbedding d) (i : Fin d)
    (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hΓ : HasReach (F.equator i) R)
    {a : ℝ} (ha : 0 < a) (hR : 12*a ≤ R) :
    ∃ (Gu Gl : SmoothDiskEmbedding d) (q : Configuration (Ambient d)),
      Gu.image = defaultHole F (EuclideanSpace.single i (1:ℝ)) a ha ∧
      Gl.image = defaultHole F (-EuclideanSpace.single i (1:ℝ)) a ha ∧
      MetricSandwich F (EuclideanSpace.single i (1:ℝ)) a (5*a/4) (3*a/2 + a/1024) Gu.image ∧
      MetricSandwich F (-EuclideanSpace.single i (1:ℝ)) a (5*a/4) (3*a/2 + a/1024) Gl.image ∧
      Gu.IsTameBoundary (c*a) ∧ Gl.IsTameBoundary (c*a) ∧
      CompletedArms F i a (a/4)
        (F.smoothInnerDisk normal (by linarith : 0 < R) hTube ha (by linarith : a ≤ R/4) hc)
        q Gu Gl := by
  have hR0 : 0 < R := by linarith
  have htame : F.IsTameBoundary R := ⟨hR0,normal,hc,hTube⟩
  have hru : HasReach (nearPatch F (EuclideanSpace.single i (1:ℝ) : Ambient d)) R := by
    rw [nearPatch_pole F i]
    exact F.upperPatch_hasReach i htame hΓ
  have hrl : HasReach (nearPatch F (-(EuclideanSpace.single i (1:ℝ) : Ambient d))) R := by
    rw [nearPatch_neg_pole F i]
    exact F.lowerPatch_hasReach i htame hΓ
  obtain ⟨Gu,hGu,Su⟩ := exists_defaultHole_disk F (EuclideanSpace.single i (1:ℝ) : Ambient d)
    (norm_pole i) normal hTube hc hru ha hR
  obtain ⟨Gl,hGl,Sl⟩ := exists_defaultHole_disk F (-(EuclideanSpace.single i (1:ℝ) : Ambient d))
    (norm_neg_pole i) normal hTube hc hrl ha hR
  obtain ⟨q,hq⟩ := completedArms_of_metricSandwich F normal i hTube hc hR0 ha
    (by linarith : 8*a ≤ R) (by positivity : (0:ℝ) < a/4) (by linarith : a + a/4 ≤ 5*a/4)
    (by linarith : 3*a/2 + a/1024 < 2*a) (by linarith : a + a/4 ≤ 5*a/4)
    (by linarith : 3*a/2 + a/1024 < 2*a) Gu Gl Su Sl
  exact ⟨Gu,Gl,q,hGu,hGl,Su,Sl,cb F _ (norm_pole i) normal hTube hc hru ha hR Gu hGu,
    cb F _ (norm_neg_pole i) normal hTube hc hrl ha hR Gl hGl,hq⟩

/-- The replacement disk of a standard configuration with the certified
completed arms at every thickness up to `2*m*r`. The disk is the same for
all thicknesses and is tame with radius `24*m*r`. -/
theorem exists_thickness_family_certified_arms {n : ℕ} {c m r b R : ℝ}
    (cb : HoleTameCallback (n+1) c) (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (6*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (24*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (24*(m*r)) ∧
      ∀ a (ha : 0 < a), a ≤ 2*(m*r) →
        ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
          CertifiedArmsAt F J Gu Gl q p.configuration a ha (c*a) := by
  have hmr := mul_pos hm hr
  have hk := rawRecipeReplacementConstant_pos n
  have hscale : 24*(m*r) ≤ rawRecipeReplacementConstant n*b := by
    have hh := mul_le_mul_of_nonneg_left hlarge hk.le
    dsimp [rawRecipeSmoothThreshold] at hh
    rw [max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hh
    have he : rawRecipeReplacementConstant n*(4*(6*m)/rawRecipeReplacementConstant n*r) =
        24*(m*r) := by field_simp; ring
    rw [he] at hh
    exact hh
  have hSa : 24*(m*r) ≤ 2*rawRecipeReplacementConstant n*b := by
    nlinarith [mul_pos hk p.thickness_pos]
  obtain ⟨F,htame,hreach,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses
  have hT : F.IsTameBoundary (24*(m*r)) := htame.mono (by positivity) hSa
  have hreach' : HasReach (F.equator (Fin.last n)) (24*(m*r)) :=
    fun x hx => hreach x (thickening_mono hSa _ hx)
  refine ⟨F,hT,hreach',?_⟩
  intro a ha ha2
  have h12 : 12*a ≤ 24*(m*r) := by linarith
  obtain ⟨hstrong,_,_⟩ := hrecipe (2*a) (by positivity) (by linarith)
  have hT12 : F.IsTameBoundary (12*a) := hT.mono (by positivity) h12
  have hreach12 : HasReach (F.equator (Fin.last n)) (12*a) :=
    fun x hx => hreach' x (thickening_mono h12 _ hx)
  obtain ⟨hR,normal,hcurv,hTube⟩ := hT
  obtain ⟨Gu,Gl,q,hGu,hGl,Su,Sl,tu,tl,CA⟩ :=
    exists_certified_completedArms cb F (Fin.last n) normal hTube hcurv hreach' ha h12
  have hocc := CA.occupied
  rw [show 4*(a/4) = a by ring] at hocc
  exact ⟨_,Gu,Gl,q,hT12,hreach12,CA.stronger.trans hstrong,CA.occupied.image,hocc,CA,hGu,hGl,
    Su,Sl,tu,tl⟩

/-- The certified completed arms of Theorem 9.13 at a site-free thickness.
The replacement disk `F` is fixed by the standard configuration. For every
spin system there is a thickness `a` strictly between `m*r` and `2*m*r`
such that no site lies on the frontier of the support, with the certified
completed arms over `F` at this thickness. The holes are tame at radius
`c*a` and the separation is `a/4`. -/
theorem exists_site_free_certified_arms {n : ℕ} {c m r b R : ℝ}
    (cb : HoleTameCallback (n+1) c) (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (6*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (24*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (24*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ (a : ℝ) (ha : 0 < a), a ∈ Ioo (m*r) (2*(m*r)) ∧
          (∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last n) a).support) ∧
          ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
            CertifiedArmsAt F J Gu Gl q p.configuration a ha (c*a) ∧
            ∀ s : H.Site, H.position s ∉ frontier q.support := by
  have hmr := mul_pos hm hr
  obtain ⟨F,hT,hreach,family⟩ := exists_thickness_family_certified_arms cb hm hr p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,free⟩ := ReverseSiteFreeThickness.exists_site_free_thickness F (Fin.last n) H
    hmr.le (by linarith : m*r < 2*(m*r))
  have ha0 : 0 < a := hmr.trans ha.1
  obtain ⟨J,Gu,Gl,q,Z⟩ := family a ha0 ha.2.le
  exact ⟨a,ha0,ha,free,J,Gu,Gl,q,Z,Z.site_free free⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.CertifiedArmsAt.mono,
      ``ExtendibilityPaper.SectionNine.CertifiedArmsAt.site_free,
      ``ExtendibilityPaper.SectionNine.exists_certified_completedArms,
      ``ExtendibilityPaper.SectionNine.exists_thickness_family_certified_arms,
      ``ExtendibilityPaper.SectionNine.exists_site_free_certified_arms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.exists_site_free_certified_arms
