import ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel
import ExtendibilityPaper.Geometry.SmoothLevelFamilyTubeLocal
import ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity
import ExtendibilityPaper.Geometry.NormalTubeMetric

/-!
# A uniform actual normal tube for a moving compact regular level

The source is the fixed original level. Its transported points and actual
normalized gradients define the tube. Local injectivity follows by adding
the scalar level coordinate and applying the inverse function theorem;
compactness then supplies one positive tube width for the whole family.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

abbrev Level (g : E → ℝ) (a : ℝ) := {x : E // g x = a}

variable (H : P → E ≃ₘ[ℝ] E) (g : E → ℝ) (a : ℝ)

/-- The normal tube uses the fixed original source and the actual moving normal. -/
def tube (t : P) (xs : Level g a × ℝ) : E :=
  H t xs.1.val + xs.2 •
    SmoothLevel.normal (SmoothDiffeomorphTransportedLevel.function H g t) (H t xs.1.val)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem tube_zero (t : P) (x : Level g a) : tube H g a t (x,0) = H t x.val := by
  simp only [tube,zero_smul,add_zero]

/-- The actual change from fixed source coordinates to moving ambient coordinates. -/
def sourceMap (q : (P × Level g a) × ℝ) : (P × E) × ℝ :=
  ((q.1.1,H q.1.1 q.1.2.val),q.2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace E] in
theorem sourceMap_injective : Function.Injective (sourceMap H g a) := by
  rintro ⟨⟨t,x⟩,s⟩ ⟨⟨u,y⟩,r⟩ he
  have htu : t=u := congrArg (fun q => q.1.1) he
  subst u
  have hxy : x=y := Subtype.ext ((H t).injective (congrArg (fun q => q.1.2) he))
  have hsr : s=r := congrArg Prod.snd he
  subst y
  subst r
  rfl

omit [CompleteSpace E] in
theorem continuous_sourceMap
    (hH : ContDiff ℝ ∞ (fun p : P × E => H p.1 p.2)) : Continuous (sourceMap H g a) := by
  have hc : Continuous (fun q : (P × Level g a) × ℝ => (q.1.1,q.1.2.val)) :=
    continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_fst.snd)
  exact (continuous_fst.fst.prodMk (hH.continuous.comp hc)).prodMk continuous_snd

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The added scalar coordinate is literally the same level value everywhere. -/
theorem augmentedMap_sourceMap (q : (P × Level g a) × ℝ) :
    SmoothLevelFamily.augmentedMap
      (fun p : P × E => SmoothDiffeomorphTransportedLevel.function H g p.1 p.2)
      (sourceMap H g a q) = (CompactFamilyTubeInjectivity.totalMap (tube H g a) q,a) := by
  apply Prod.ext
  · rfl
  · exact (SmoothDiffeomorphTransportedLevel.function_apply H g q.1.1 q.1.2.val).trans
      q.1.2.property

/-- Exact relabeling from the original level to each current level. -/
def levelEquiv (t : P) : Level g a ≃ Level (SmoothDiffeomorphTransportedLevel.function H g t) a where
  toFun x := ⟨H t x.val,(SmoothDiffeomorphTransportedLevel.function_apply H g t x.val).trans x.property⟩
  invFun y := ⟨(H t).symm y.val,y.property⟩
  left_inv x := Subtype.ext ((H t).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((H t).apply_symm_apply y.val)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
variable (hH : ContDiff ℝ ∞ (fun p : P × E => H p.1 p.2))
  (hg : ContDiff ℝ ∞ g)
include hH hg

theorem continuousAt_total_tube (t : P) (x : Level g a)
    (hx : 0 < ‖fderiv ℝ g x.val‖) :
    ContinuousAt (CompactFamilyTubeInjectivity.totalMap (tube H g a)) ((t,x),0) := by
  have hp := SmoothDiffeomorphTransportedLevel.norm_fderiv_pos_apply H g hg t x.val hx
  have hc := (SmoothLevelFamily.contDiffAt_augmentedMap
    (SmoothDiffeomorphTransportedLevel.contDiff_joint H g hH hg)
    (p := (t,H t x.val)) hp).continuousAt
  exact (hc.comp_of_eq
    ((continuous_sourceMap H g a hH).continuousAt (x:=((t,x),0))) rfl).fst

/-- Local injectivity of the tube is derived from the actual augmented
derivative, not supplied as a geometric certificate. -/
theorem exists_injOn_nhds_total_tube (t : P) (x : Level g a)
    (hx : 0 < ‖fderiv ℝ g x.val‖) :
    ∃ V ∈ 𝓝 ((t,x),0), InjOn (CompactFamilyTubeInjectivity.totalMap (tube H g a)) V := by
  have hp := SmoothDiffeomorphTransportedLevel.norm_fderiv_pos_apply H g hg t x.val hx
  obtain ⟨U,hU,hu,hi⟩ := SmoothLevelFamily.exists_injOn_open_augmentedMap
    (SmoothDiffeomorphTransportedLevel.contDiff_joint H g hH hg)
    (p := (t,H t x.val)) hp
  refine ⟨sourceMap H g a ⁻¹' U,
    (hU.preimage (continuous_sourceMap H g a hH)).mem_nhds hu,?_⟩
  intro q hq z hz he
  apply sourceMap_injective H g a
  apply hi hq hz
  rw [augmentedMap_sourceMap,augmentedMap_sourceMap]
  exact Prod.ext he rfl

/-- One positive width works for the total tube and for every moving slice. -/
theorem exists_uniform_tube {K : Set P} (hK : IsCompact K)
    (hlevel : IsCompact {x | g x = a})
    (hreg : ∀ x, g x = a → 0 < ‖fderiv ℝ g x‖) :
    ∃ r : ℝ, 0 < r ∧
      InjOn (CompactFamilyTubeInjectivity.totalMap (tube H g a))
        ((K ×ˢ univ) ×ˢ Ioo (-r) r) ∧
      ∀ t ∈ K, InjOn (tube H g a t) (univ ×ˢ Ioo (-r) r) := by
  let : CompactSpace (Level g a) := isCompact_iff_compactSpace.mp hlevel
  apply CompactFamilyTubeInjectivity.exists_uniform_slice_strip hK (tube H g a)
  · intro t _ x
    exact continuousAt_total_tube H g a hH hg t x (hreg x.val x.property)
  · intro t _ x y he
    apply Subtype.ext
    apply (H t).injective
    change H t x.val = H t y.val
    simpa only [tube_zero] using he
  · intro t _ x
    exact exists_injOn_nhds_total_tube H g a hH hg t x (hreg x.val x.property)

/-- The same derived tube, now on the literal current physical level set. -/
theorem exists_uniform_currentLevel_normalMap {K : Set P} (hK : IsCompact K)
    (hlevel : IsCompact {x | g x = a})
    (hreg : ∀ x, g x = a → 0 < ‖fderiv ℝ g x‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K,
      InjOn (NormalTube.normalMap
        (fun z : Level (SmoothDiffeomorphTransportedLevel.function H g t) a => z.val)
        (fun z => SmoothLevel.normal (SmoothDiffeomorphTransportedLevel.function H g t) z.val))
        (univ ×ˢ Ioo (-r) r) := by
  obtain ⟨r,hr,_,hi⟩ := exists_uniform_tube H g a hH hg hK hlevel hreg
  refine ⟨r,hr,?_⟩
  intro t ht x hx y hy he
  have hxx : H t ((levelEquiv H g a t).symm x.1).val = x.1.val :=
    (H t).apply_symm_apply x.1.val
  have hyy : H t ((levelEquiv H g a t).symm y.1).val = y.1.val :=
    (H t).apply_symm_apply y.1.val
  have he' : tube H g a t ((levelEquiv H g a t).symm x.1,x.2) =
      tube H g a t ((levelEquiv H g a t).symm y.1,y.2) := by
    simpa only [tube,hxx,hyy,NormalTube.normalMap] using he
  have hh := hi t ht ⟨mem_univ _,hx.2⟩ ⟨mem_univ _,hy.2⟩ he'
  apply Prod.ext
  · apply (levelEquiv H g a t).symm.injective
    exact congrArg Prod.fst hh
  · exact congrArg (fun p : Level g a × ℝ => p.2) hh

/-- A prescribed positive upper bound can be kept without changing the
actual moving source, normal, or tube map. -/
theorem exists_uniform_currentLevel_normalMap_le {K : Set P} (hK : IsCompact K)
    (hlevel : IsCompact {x | g x = a})
    (hreg : ∀ x, g x = a → 0 < ‖fderiv ℝ g x‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ∀ t ∈ K,
      InjOn (NormalTube.normalMap
        (fun z : Level (SmoothDiffeomorphTransportedLevel.function H g t) a => z.val)
        (fun z => SmoothLevel.normal (SmoothDiffeomorphTransportedLevel.function H g t) z.val))
        (univ ×ˢ Ioo (-r) r) := by
  obtain ⟨r,hr,hi⟩ := exists_uniform_currentLevel_normalMap H g a hH hg hK hlevel hreg
  refine ⟨min r ε,lt_min hr hε,min_le_right _ _,?_⟩
  intro t ht
  apply (hi t ht).mono
  intro x hx
  exact ⟨hx.1,lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hx.2.1,
    lt_of_lt_of_le hx.2.2 (min_le_left _ _)⟩

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.tube_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.sourceMap_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.continuous_sourceMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.augmentedMap_sourceMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.levelEquiv,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.continuousAt_total_tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_injOn_nhds_total_tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_uniform_tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap_le] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
