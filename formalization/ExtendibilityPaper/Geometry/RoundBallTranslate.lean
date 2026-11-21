import ExtendibilityPaper.Geometry.TameGrowthScheduleProvenance
import ExtendibilityPaper.Geometry.TameGrowthPhysicalCircuit

/-!
# Translation of canonical microscopic gates

Both the positive-dimensional graph recipe and the point-horizontal recipe
are invariant under physical translation. The four configuration regions,
and hence the entire geometric gate, are transported exactly. Consequently
the canonical family used by the round-ball construction applies at every
ambient center.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem thickening_translate (c : F) (a : ℝ) (A : Set F) :
    thickening a ((fun x => c+x) '' A) = (fun x => c+x) '' thickening a A := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := mem_thickening_iff.mp hx
    refine ⟨x-c,mem_thickening_iff.mpr ⟨y,hy,?_⟩,by abel⟩
    have he : dist (x-c) y = dist x (c+y) := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    rwa [he]
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hz
    exact mem_thickening_iff.mpr ⟨c+y,⟨y,hy,rfl⟩,by simpa only [dist_add_left] using hd⟩

namespace Configuration

/-- Translate all four literal configuration regions by the same vector. -/
def translate (q : Configuration F) (c : F) : Configuration F where
  B := (fun x => c+x) '' q.B
  C := (fun x => c+x) '' q.C
  D := (fun x => c+x) '' q.D
  E := (fun x => c+x) '' q.E
  disjoint_BC := (Set.disjoint_image_iff (add_right_injective c)).mpr q.disjoint_BC
  disjoint_BD := (Set.disjoint_image_iff (add_right_injective c)).mpr q.disjoint_BD
  disjoint_BE := (Set.disjoint_image_iff (add_right_injective c)).mpr q.disjoint_BE
  disjoint_CD := (Set.disjoint_image_iff (add_right_injective c)).mpr q.disjoint_CD
  disjoint_CE := (Set.disjoint_image_iff (add_right_injective c)).mpr q.disjoint_CE
  disjoint_DE := (Set.disjoint_image_iff (add_right_injective c)).mpr q.disjoint_DE

@[simp] theorem support_translate (q : Configuration F) (c : F) :
    (q.translate c).support = (fun x => c+x) '' q.support := by
  simp only [support,translate,Set.image_union]

@[simp] theorem input_translate (q : Configuration F) (c : F) :
    (q.translate c).input = (fun x => c+x) '' q.input := by
  simp only [input,translate,Set.image_union]

@[simp] theorem output_translate (q : Configuration F) (c : F) :
    (q.translate c).output = (fun x => c+x) '' q.output := by
  simp only [output,translate,Set.image_union]

@[simp] theorem toGate_translate (q : Configuration F) (c : F) :
    (q.translate c).toGate = q.toGate.image (fun x => c+x) := by
  have hs := q.support_translate c
  have hi := q.input_translate c
  have ho := q.output_translate c
  unfold toGate Gate.image
  congr 1

end Configuration

private theorem configuration_ext {p q : Configuration F}
    (hB : p.B = q.B) (hC : p.C = q.C) (hD : p.D = q.D) (hE : p.E = q.E) : p = q := by
  cases p
  cases q
  cases hB
  cases hC
  cases hD
  cases hE
  rfl

theorem GraphLens.configurationOfMap_translate (g : GraphLens E) (Φ : E × ℝ → F)
    (a : ℝ) (c : F) :
    g.configurationOfMap (fun p => c+Φ p) a = (g.configurationOfMap Φ a).translate c := by
  change g.configurationOfMap ((fun x => c+x) ∘ Φ) a = _
  apply configuration_ext <;>
    simp only [GraphLens.configurationOfMap,Configuration.translate,Set.image_comp,
      thickening_translate,Set.image_sdiff (add_right_injective c),Set.image_union,
      Set.image_inter (add_right_injective c)]

/-- Translation adds a constant to the normalized deviation, so it keeps
the exact half-Lipschitz condition. -/
theorem normalizedSheetDeviation_translate {r : ℝ} (h : E → F) (v : E →ₗᵢ[ℝ] F)
    (hh : LipschitzOnWith (1/2) (normalizedSheetDeviation r h v) (closedBall 0 1)) (c : F) :
    LipschitzOnWith (1/2) (normalizedSheetDeviation r (fun x => c+h x) v) (closedBall 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [normalizedSheetDeviation,smul_add,add_sub_assoc,dist_add_left] using
    hh.dist_le_mul x hx y hy

namespace StandardNearIdentityRecipe
variable {a R : ℝ}

/-- Translate the physical chart and base, leaving all lens and normal data
unchanged. The half-Lipschitz bounds are preserved exactly. -/
def translate (q : StandardNearIdentityRecipe E F a R) (c : F) :
    StandardNearIdentityRecipe E F a R where
  lens := q.lens
  chart := q.chart.trans (Homeomorph.addLeft c)
  horizontal := q.horizontal
  localBase x := c+q.localBase x
  localNormal := q.localNormal
  agrees := by
    intro p hp
    change c+q.chart p = (c+q.localBase p.1)+p.2 • q.localNormal p.1
    rw [q.agrees hp,add_assoc]
  equator := q.equator
  equator_norm := q.equator_norm
  radius_pos := q.radius_pos
  thickness_pos := q.thickness_pos
  thickness_le := q.thickness_le
  lower_nearflat := normalizedSheetDeviation_translate _ _ q.lower_nearflat c
  upper_nearflat := normalizedSheetDeviation_translate _ _ q.upper_nearflat c

@[simp] theorem configuration_translate (q : StandardNearIdentityRecipe E F a R) (c : F) :
    (q.translate c).configuration = q.configuration.translate c :=
  q.lens.configurationOfMap_translate q.chart a c

@[simp] theorem referenceCenter_translate (q : StandardNearIdentityRecipe E F a R) (c : F) :
    (q.translate c).referenceCenter = c+q.referenceCenter := rfl

end StandardNearIdentityRecipe

namespace StandardPointNearIdentityRecipe
variable [Subsingleton E] {a R : ℝ}

/-- Physical translation preserves the actual endpoint distance in the
one-dimensional recipe. -/
def translate (q : StandardPointNearIdentityRecipe E F a R) (c : F) :
    StandardPointNearIdentityRecipe E F a R where
  lens := q.lens
  chart := q.chart.trans (Homeomorph.addLeft c)
  localBase x := c+q.localBase x
  localNormal := q.localNormal
  agrees := by
    intro p hp
    change c+q.chart p = (c+q.localBase p.1)+p.2 • q.localNormal p.1
    rw [q.agrees hp,add_assoc]
  thickness_pos := q.thickness_pos
  gap_enclosed := by
    change dist (c+q.chart (0,q.lens.upper 0)) (c+q.chart (0,q.lens.lower 0))+a ≤ R
    simpa only [dist_add_left] using q.gap_enclosed

@[simp] theorem configuration_translate (q : StandardPointNearIdentityRecipe E F a R) (c : F) :
    (q.translate c).configuration = q.configuration.translate c :=
  q.lens.configurationOfMap_translate q.chart a c

@[simp] theorem lowerEndpoint_translate (q : StandardPointNearIdentityRecipe E F a R) (c : F) :
    (q.translate c).lowerEndpoint = c+q.lowerEndpoint := rfl

@[simp] theorem upperEndpoint_translate (q : StandardPointNearIdentityRecipe E F a R) (c : F) :
    (q.translate c).upperEndpoint = c+q.upperEndpoint := rfl

@[simp] theorem endpointGap_translate (q : StandardPointNearIdentityRecipe E F a R) (c : F) :
    (q.translate c).endpointGap = q.endpointGap := by
  simp only [endpointGap,lowerEndpoint_translate,upperEndpoint_translate,dist_add_left]

end StandardPointNearIdentityRecipe

theorem standardNearIdentityConfigurations_translate {a R : ℝ} {cfg : Configuration F}
    (hcfg : cfg ∈ standardNearIdentityConfigurations E F a R) (c : F) :
    cfg.translate c ∈ standardNearIdentityConfigurations E F a R := by
  obtain ⟨q,rfl⟩ := hcfg
  exact ⟨q.translate c,q.configuration_translate c⟩

theorem standardPointNearIdentityConfigurations_translate [Subsingleton E]
    {a R : ℝ} {cfg : Configuration F}
    (hcfg : cfg ∈ standardPointNearIdentityConfigurations E F a R) (c : F) :
    cfg.translate c ∈ standardPointNearIdentityConfigurations E F a R := by
  obtain ⟨q,rfl⟩ := hcfg
  exact ⟨q.translate c,q.configuration_translate c⟩

/-- The same canonical microscopic family works at every ambient center,
including the point-horizontal case in dimension one. -/
theorem standardScheduledConfigurations_translate {d : ℕ} {micro radius : ℝ}
    {cfg : Configuration (Ambient d)}
    (hcfg : cfg ∈ standardScheduledConfigurations d micro radius) (c : Ambient d) :
    cfg.translate c ∈ standardScheduledConfigurations d micro radius := by
  by_cases hd : d = 1
  · simp only [standardScheduledConfigurations,ite_eq_left hd] at hcfg ⊢
    exact standardPointNearIdentityConfigurations_translate hcfg c
  · simp only [standardScheduledConfigurations,ite_eq_right hd] at hcfg ⊢
    exact standardNearIdentityConfigurations_translate hcfg c

theorem exists_standardScheduledConfiguration_translate {d : ℕ} {micro radius : ℝ}
    {cfg : Configuration (Ambient d)}
    (hcfg : cfg ∈ standardScheduledConfigurations d micro radius) (c : Ambient d) :
    ∃ cfg' ∈ standardScheduledConfigurations d micro radius,
      cfg'.toGate = cfg.toGate.image (fun x => c+x) ∧
      cfg'.support = (fun x => c+x) '' cfg.support :=
  ⟨cfg.translate c,standardScheduledConfigurations_translate hcfg c,
    cfg.toGate_translate c,cfg.support_translate c⟩

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_translate,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.configuration_translate,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_translate,
      ``ExtendibilityPaper.Geometry.MicroRecipe.exists_standardScheduledConfiguration_translate] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
