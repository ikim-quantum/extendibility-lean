import ExtendibilityPaper.SectionNine.ShorteningExistence

/-! Transport the microscopic hypothesis under a change of Euclidean frame.
Site labels, Hilbert spaces and the global state are exactly the same. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin
open Geometry Geometry.MicroRecipe Set Metric
variable {d : ℕ}
local notation "V" => Geometry.Ambient (d+2)

def reframe (H : AmbientSpinSystem V) (e : V ≃ₗᵢ[ℝ] V) : AmbientSpinSystem V where
  Site := H.Site
  dim := H.dim
  dim_pos := H.dim_pos
  position i := e (H.position i)
  finite_on_compact K h := (H.finite_on_compact (e ⁻¹' K) (e.toHomeomorph.isCompact_preimage.mpr h))

private theorem image_thick (e : V ≃ₗᵢ[ℝ] V) (a : ℝ) (S : Set V) :
    thickening a (e '' S) = e '' thickening a S := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := mem_thickening_iff.mp hx
    refine ⟨e.symm x,mem_thickening_iff.mpr ⟨y,hy,?_⟩,e.apply_symm_apply x⟩
    rwa [←e.dist_map (e.symm x) y,e.apply_symm_apply]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,h⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨e z,⟨_,hz,rfl⟩,by simpa using h⟩

private def moveRecipe {a R : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : StandardNearIdentityRecipe E V a R) (e : V ≃ₗᵢ[ℝ] V) : StandardNearIdentityRecipe E V a R where
  lens := q.lens
  chart := q.chart.trans e.toHomeomorph
  horizontal := e.toLinearIsometry.comp q.horizontal
  localBase x := e (q.localBase x)
  localNormal x := e (q.localNormal x)
  agrees := by intro p hp; change e (q.chart p) = _; rw [q.agrees hp,map_add,map_smul]
  equator := q.equator
  equator_norm := q.equator_norm
  radius_pos := q.radius_pos
  thickness_pos := q.thickness_pos
  thickness_le := q.thickness_le
  lower_nearflat := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist ((R/6)⁻¹ • e (q.chart (x,q.lens.lower x)) - e (q.horizontal x))
      ((R/6)⁻¹ • e (q.chart (y,q.lens.lower y)) - e (q.horizontal y)) ≤ _
    simp only [←map_smul e,←map_sub e,e.dist_map]
    exact q.lower_nearflat.dist_le_mul x hx y hy
  upper_nearflat := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist ((R/6)⁻¹ • e (q.chart (x,q.lens.upper x)) - e (q.horizontal x))
      ((R/6)⁻¹ • e (q.chart (y,q.lens.upper y)) - e (q.horizontal y)) ≤ _
    simp only [←map_smul e,←map_sub e,e.dist_map]
    exact q.upper_nearflat.dist_le_mul x hx y hy

private theorem move_recipe_sets {a R : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : StandardNearIdentityRecipe E V a R) (e : V ≃ₗᵢ[ℝ] V) :
    (moveRecipe q e).configuration.B = e '' q.configuration.B ∧
    (moveRecipe q e).configuration.C = e '' q.configuration.C ∧
    (moveRecipe q e).configuration.D = e '' q.configuration.D ∧
    (moveRecipe q e).configuration.E = e '' q.configuration.E := by
  change (q.lens.configurationOfMap (e ∘ q.chart) a).B = _ ∧ _
  unfold StandardNearIdentityRecipe.configuration
  change (q.lens.configurationOfMap (e ∘ q.chart) a).B = _ ∧
    (q.lens.configurationOfMap (e ∘ q.chart) a).C = _ ∧
    (q.lens.configurationOfMap (e ∘ q.chart) a).D = _ ∧
    (q.lens.configurationOfMap (e ∘ q.chart) a).E = _
  simp only [GraphLens.pushforwardConfiguration,GraphLens.configurationOfMap,Set.image_comp,image_thick,
    Set.image_sdiff e.injective,Set.image_inter e.injective,Set.image_union,and_self]

private theorem finite_config_ext {Ω : Type*} [DecidableEq Ω]
    {p q : FiniteLocalAxioms.Configuration Ω}
    (hB : p.B=q.B) (hC : p.C=q.C) (hD : p.D=q.D) (hE : p.E=q.E) : p=q := by
  cases p; cases q; cases hB; cases hC; cases hD; cases hE; rfl

theorem microExtendible_reframe (H : AmbientSpinSystem V) (e : V ≃ₗᵢ[ℝ] V)
    (g : GlobalState H.siteBasis) {micro R : ℝ} (hg : MicroExtendible H g micro R) :
    MicroExtendible (reframe H e) g micro R := by
  intro cfg hcfg hb
  have hdim : d+2 ≠ 1 := by omega
  simp only [standardScheduledConfigurations,if_neg hdim] at hcfg
  obtain ⟨q,rfl⟩ := hcfg
  let q' := moveRecipe q e.symm
  have hadm : q'.configuration ∈ standardScheduledConfigurations (d+2) micro R := by
    simp only [standardScheduledConfigurations,if_neg hdim]
    exact ⟨q',rfl⟩
  let hb' := (standardScheduledConfigurations_support_bounded hadm).choose_spec.2
  have hbd : Bornology.IsBounded q'.configuration.support := isBounded_ball.subset hb'
  obtain ⟨hB,hC,hD,hE⟩ := move_recipe_sets q e.symm
  have htest {S S' : Set V} (hs : S' = e.symm '' S) (i : H.Site) :
      H.position i ∈ S' ↔ (reframe H e).position i ∈ S := by
    rw [hs]
    constructor
    · rintro ⟨z,hz,he⟩
      change e (H.position i) ∈ S
      rwa [←he,e.apply_symm_apply]
    · intro h
      exact ⟨e (H.position i),h,e.symm_apply_apply _⟩
  have heq : q'.configuration.ambientConfiguration H hbd =
      q.configuration.ambientConfiguration (reframe H e) hb := by
    apply finite_config_ext <;> apply Finset.ext <;> intro i
    · exact (q'.configuration.mem_ambientConfiguration_B H hbd i).trans ((htest hB i).trans
        (q.configuration.mem_ambientConfiguration_B (reframe H e) hb i).symm)
    · exact (q'.configuration.mem_ambientConfiguration_C H hbd i).trans ((htest hC i).trans
        (q.configuration.mem_ambientConfiguration_C (reframe H e) hb i).symm)
    · exact (q'.configuration.mem_ambientConfiguration_D H hbd i).trans ((htest hD i).trans
        (q.configuration.mem_ambientConfiguration_D (reframe H e) hb i).symm)
    · exact (q'.configuration.mem_ambientConfiguration_E H hbd i).trans ((htest hE i).trans
        (q.configuration.mem_ambientConfiguration_E (reframe H e) hb i).symm)
  have h := hg q'.configuration hadm hbd
  rw [heq] at h
  exact h

end ExtendibilityPaper.SectionNine.Hairpin
