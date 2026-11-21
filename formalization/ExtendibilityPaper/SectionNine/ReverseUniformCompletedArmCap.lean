import ExtendibilityPaper.SectionNine.ReverseUniformCompletedArmLens

/-! # Controlled caps of the actual smooth replacement disk

The smooth disk of the rounded replacement lens is parametrized by the unit
ball through the radial map onto the standard rounded cylinder and the graph
map of the lens. For this parametrization the stereographic cap about either
pole of the last coordinate is a band of explicit width around the equator.
At thickness `a₀` the cap `{-4a₀/5 ≤ latitude}` satisfies the two cap
conditions with separation `a₀/20`: boundary points outside the flat part
are at distance at least `3a₀/8` from the near patch, and the cap stays
within `3a₀/2` of it. Nothing about the parametrization is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm
open ExtendibilityPaper.Geometry RoundBall SmoothedRoundedLens ReverseCompletedArm

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "F₀" => diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "Λ" =>
  smoothedRoundedLensAmbientDiffeomorph hρ (by linarith : 0 < b) f g hf hg hfg horder
local notation "Dc" => standardRoundedCylinderDiffeomorph (E := Ambient d) hη hηsmall hb
local notation "wl" => wall ρ f g hf hg

theorem diskEmbedding_boundaryMap (x : Boundary (d+1)) :
    (F₀).boundaryMap x = ambientEquiv d (Λ (Dc (CanonicalAmbientSplit.split d x.val))) := by
  rw [diskEmbedding, SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_apply]
  rfl

theorem diskEmbedding_boundary_dist (x y : Boundary (d+1)) :
    dist ((F₀).boundaryMap x) ((F₀).boundaryMap y) =
      dist (Λ (Dc (CanonicalAmbientSplit.split d x.val)))
        (Λ (Dc (CanonicalAmbientSplit.split d y.val))) := by
  rw [diskEmbedding_boundaryMap, diskEmbedding_boundaryMap, (ambientEquiv d).dist_map]

/-- A unit vector at signed latitude at most `-c` is sent by the lens at
distance at least `21c/40` from the image of every unit vector of
nonnegative signed latitude. The sign selects the pole. -/
theorem lens_far (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) {p p₀ : W} (hp : ‖p‖ = 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : τ*p.snd ≤ -c) (h0 : 0 ≤ τ*p₀.snd) (hcb : 3/4*c ≤ b - η) :
    21/40*c ≤ dist (Λ (Dc p)) (Λ (Dc p₀)) := by
  have hb0 : 0 < b := by linarith
  have hd := wall_dist hρ f g hf hg (Λ (Dc p)) (Λ (Dc p₀))
  rcases hτ with rfl | rfl
  · have hps : p.snd ≤ -c := by linarith
    have hfar := cylinder_far hη hηsmall hb hp (c := c)
      (by rw [abs_of_nonpos (by linarith)]; linarith) hc0 hcb
    have hneg : (Dc p).snd ≤ 0 :=
      (standardRoundedCylinderDiffeomorph_snd_nonpos_iff hη hηsmall hb p).mpr (by linarith)
    rw [abs_of_nonpos hneg] at hfar
    have hpos : 0 ≤ (Dc p₀).snd :=
      (standardRoundedCylinderDiffeomorph_snd_nonneg_iff hη hηsmall hb p₀).mpr (by linarith)
    have h1 := wall_lens_le hρ hb0 f g hf hg hfg horder (Dc p) hneg
    have h2 := wall_lens_ge hρ hb0 f g hf hg hfg horder (Dc p₀) hpos
    have habs : 3/4*c ≤ |wl (Λ (Dc p)) - wl (Λ (Dc p₀))| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  · have hps : c ≤ p.snd := by linarith
    have hfar := cylinder_far hη hηsmall hb hp (c := c)
      (by rw [abs_of_nonneg (by linarith)]; linarith) hc0 hcb
    have hpos : 0 ≤ (Dc p).snd :=
      (standardRoundedCylinderDiffeomorph_snd_nonneg_iff hη hηsmall hb p).mpr (by linarith)
    rw [abs_of_nonneg hpos] at hfar
    have hneg : (Dc p₀).snd ≤ 0 :=
      (standardRoundedCylinderDiffeomorph_snd_nonpos_iff hη hηsmall hb p₀).mpr (by linarith)
    have h1 := wall_lens_ge hρ hb0 f g hf hg hfg horder (Dc p) hpos
    have h2 := wall_lens_le hρ hb0 f g hf hg hfg horder (Dc p₀) hneg
    have habs : 3/4*c ≤ |wl (Λ (Dc p)) - wl (Λ (Dc p₀))| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith

/-- A unit vector at latitude at most `c` from the equator is sent by the
lens within `55c/32` of the image of a unit vector on the equator. -/
theorem lens_near (hρb : ρ ≤ b/8) {p : W} (hp : ‖p‖ = 1) {c : ℝ} (hc : |p.snd| ≤ c)
    (hc2 : c ≤ 1/2) (hcb : 5/4*c ≤ b/4) :
    ∃ p₀ : W, ‖p₀‖ = 1 ∧ p₀.snd = 0 ∧ dist (Λ (Dc p)) (Λ (Dc p₀)) ≤ 55/32*c := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hq1,hq2⟩ := cylinder_near hη hηsmall hb hp hc hc2 (by linarith)
  let p₀ : W := WithLp.toLp 2 ((Dc p).fst,0)
  have hp₀ : ‖p₀‖ = 1 := by
    change ‖WithLp.toLp 2 ((Dc p).fst,(0:ℝ))‖ = 1
    rw [WithLp.norm_toLp_fst]
    exact hq1
  have hfix : Dc p₀ = p₀ :=
    standardRoundedCylinderDiffeomorph_fixes_equator hη hηsmall hb ⟨hq1,rfl⟩
  refine ⟨p₀,hp₀,rfl,?_⟩
  rw [hfix]
  have h := lens_side_dist hρ hb0 f g hf hg hfg horder (Dc p) hq1 (hq2.trans hcb) hρb
  linarith

/-- The controlled cap of the replacement disk about a pole of the last
coordinate. The sign `τ` selects the upper or the lower pole. -/
theorem diskEmbedding_capControl (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (n : Ambient (d+1))
    (hn : ‖n‖ = 1) (hlast : ∀ x : Ambient (d+1), ⟪n,x⟫_ℝ = τ * x (Fin.last d))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha8 : a₀ ≤ 1/8) (hab : a₀ ≤ b/4) (hρb : ρ ≤ b/8) :
    ∃ ρs ηs : ℝ, CapControl (F₀) n hn a₀ (a₀/20) (3/8*a₀) ρs ηs := by
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c = 4/5*a₀ := ⟨_,rfl⟩
  obtain ⟨cf,hcf⟩ : ∃ cf : ℝ, cf = 3/4*a₀ := ⟨_,rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcf0 : 0 < cf := by rw [hcf]; positivity
  have hc1 : c ≤ 1/10 := by rw [hc]; linarith
  have hcf1 : cf ≤ 3/32 := by rw [hcf]; linarith
  have hdiff : c - cf = a₀/20 := by rw [hc, hcf]; ring
  have hτabs (y : ℝ) : |τ*y| = |y| := by
    rcases hτ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
  let ρs := Real.sqrt ((1+c)/(1-c))
  have hρs2 : ρs^2 = (1+c)/(1-c) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hρs0 : 0 < ρs := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  let ηs := 1 - (1+cf)/(1-cf)*((1-c)/(1+c))
  have hηs : ηs = 2*(c-cf)/((1-cf)*(1+c)) := by
    have h1 : (1:ℝ)-cf ≠ 0 := by linarith
    have h2 : (1:ℝ)+c ≠ 0 := by linarith
    change 1 - (1+cf)/(1-cf)*((1-c)/(1+c)) = _
    field_simp
    ring
  have hflat : ρs^2*(1-ηs) = (1+cf)/(1-cf) := by
    have h1 : (1:ℝ)-cf ≠ 0 := by linarith
    have h2 : (1:ℝ)+c ≠ 0 := by linarith
    have h3 : (1:ℝ)-c ≠ 0 := by linarith
    rw [hρs2]
    change (1+c)/(1-c)*(1-(1 - (1+cf)/(1-cf)*((1-c)/(1+c)))) = _
    field_simp
    ring
  have hnear_ne := nearPatch_nonempty (F₀) n hn
  refine ⟨ρs,ηs,?_,?_,hρs0,?_,?_,by positivity,?_,?_⟩
  · rw [hηs, hdiff]
    exact div_pos (by positivity) (mul_pos (by linarith) (by linarith))
  · rw [hηs, hdiff, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith
  · rw [hflat, le_div_iff₀ (by linarith)]
    linarith
  · nlinarith [sq_nonneg a₀]
  · intro p hout
    have hp1 : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hlt : ⟪n,p.val⟫_ℝ < -cf := by
      by_contra hcon
      have hge : -cf ≤ ⟪n,p.val⟫_ℝ := not_lt.mp hcon
      have hd : 0 < 1+⟪n,p.val⟫_ℝ := by linarith
      obtain ⟨hinv,hnorm⟩ := inverseStereo_hemisphereStereo_of_pos n hn hp1 hd
      apply hout (hemisphereStereo n hn p.val) _ (Subtype.ext hinv)
      rw [hnorm, hflat, div_le_div_iff₀ hd (by linarith)]
      nlinarith
    apply (Metric.le_infDist hnear_ne).mpr
    rintro _ ⟨x₀,hx₀,rfl⟩
    have hx₀' : 0 ≤ ⟪n,x₀.val⟫_ℝ := hx₀
    rw [diskEmbedding_boundary_dist]
    rw [hlast] at hlt hx₀'
    have hfar := lens_far d ρ hρ f g hf hg η b hfg horder hη hηsmall hb τ hτ
      (p := CanonicalAmbientSplit.split d p.val) (p₀ := CanonicalAmbientSplit.split d x₀.val)
      (by rw [CanonicalAmbientSplit.norm_split]; exact hp1) hcf0.le
      (by rw [CanonicalAmbientSplit.split_snd]; exact hlt.le)
      (by rw [CanonicalAmbientSplit.split_snd]; exact hx₀') (by linarith)
    rw [hcf] at hfar
    linarith
  · intro v hv
    let x : Boundary (d+1) := inverseStereoSphere n hn v
    have hinner : ⟪n,x.val⟫_ℝ = (1-‖v‖^2)/(1+‖v‖^2) := inverseStereo_inner n hn v
    have hx1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    change infDist ((F₀).boundaryMap x) (nearPatch (F₀) n) ≤ 3/2*a₀
    by_cases hpos : 0 ≤ ⟪n,x.val⟫_ℝ
    · have hmem : (F₀).boundaryMap x ∈ nearPatch (F₀) n := ⟨x,hpos,rfl⟩
      rw [infDist_zero_of_mem hmem]
      positivity
    · have hneg : ⟪n,x.val⟫_ℝ < 0 := not_le.mp hpos
      have hV : ‖v‖^2 ≤ (1+c)/(1-c) := by
        rw [← hρs2]
        exact pow_le_pow_left₀ (norm_nonneg v) hv 2
      rw [le_div_iff₀ (by linarith)] at hV
      have hge : -c ≤ ⟪n,x.val⟫_ℝ := by
        rw [hinner, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖v‖]
      have hsnd : |(CanonicalAmbientSplit.split d x.val).snd| ≤ c := by
        rw [CanonicalAmbientSplit.split_snd, ← hτabs, ← hlast, abs_of_neg hneg]
        linarith
      obtain ⟨p₀,hp₀,hz,hdist⟩ := lens_near d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρb
        (p := CanonicalAmbientSplit.split d x.val)
        (by rw [CanonicalAmbientSplit.norm_split]; exact hx1) hsnd (by linarith)
        (by rw [hc]; linarith)
      let x₀ : Boundary (d+1) := ⟨(CanonicalAmbientSplit.split d).symm p₀,
        mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hp₀)⟩
      have hmem : (F₀).boundaryMap x₀ ∈ nearPatch (F₀) n := by
        refine ⟨x₀,?_,rfl⟩
        change 0 ≤ ⟪n,(CanonicalAmbientSplit.split d).symm p₀⟫_ℝ
        rw [hlast, CanonicalAmbientSplit.split_symm_last, hz, mul_zero]
      refine (infDist_le_dist_of_mem hmem).trans ?_
      rw [diskEmbedding_boundary_dist]
      change dist _ (Λ (Dc (CanonicalAmbientSplit.split d
        ((CanonicalAmbientSplit.split d).symm p₀)))) ≤ _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rw [hc] at hdist
      linarith

end ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.lens_far,
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.lens_near,
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.diskEmbedding_capControl] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
