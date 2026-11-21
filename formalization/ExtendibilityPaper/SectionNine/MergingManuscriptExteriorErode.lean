import ExtendibilityPaper.SectionNine.MergingManuscriptPathDiffeomorph
import ExtendibilityPaper.SectionNine.MergingReadoutSeedLobes

/-! Eroded holes. For a compact set `X` of reach `ρ` and a window `Ω`, the
set `eroded Ω X w₀` of points of `Ω` at distance at least `w₀ < ρ` from `X`
has reach `w₀/2`, provided every point of `Ω` off `X` has its closed
`w₀`-ball inside `Ω`. A hole of `X` with reentrant corners becomes a
compact set of positive reach after erosion: the midpoint of two points at
distance `D` has distance at least `w₀ - D²/(4w₀)` from `X` and is moved
back to distance `w₀` along the ray from its nearest point. If `X` grows
within its closed `δ`-neighbourhood, the eroded set shrinks within its own
closed `δ`-neighbourhood. Hence an increasing reach path of bodies gives a
reach path of eroded holes, to which the path-to-disk theorems apply. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The points of the window at distance at least `w₀` from `X`. -/
def eroded (Ω X : Set E) (w₀ : ℝ) : Set E := {z | z∈Ω ∧ w₀ ≤ infDist z X}

theorem isClosed_eroded {Ω X : Set E} (hΩ : IsClosed Ω) (w₀ : ℝ) : IsClosed (eroded Ω X w₀) :=
  hΩ.inter (isClosed_le continuous_const (continuous_infDist_pt X))

theorem isCompact_eroded {Ω X : Set E} (hΩ : IsCompact Ω) (w₀ : ℝ) :
    IsCompact (eroded Ω X w₀) :=
  hΩ.of_isClosed_subset (isClosed_eroded hΩ.isClosed w₀) (fun _ hz => hz.1)

theorem eroded_anti {Ω X X' : Set E} (sub : X ⊆ X') (ne : X.Nonempty) (w₀ : ℝ) :
    eroded Ω X' w₀ ⊆ eroded Ω X w₀ := fun _ hz =>
  ⟨hz.1,hz.2.trans (infDist_le_infDist_of_subset sub ne)⟩

/-- A point of the window off `X` is moved to distance `w₀` from `X`. -/
theorem exists_eroded_near {Ω X : Set E} (hX : IsCompact X) (neX : X.Nonempty) {ρ w₀ δ : ℝ}
    (reach : HasReach X ρ) (hwρ : w₀ < ρ)
    (room : ∀ z∈Ω, 0 < infDist z X → closedBall z w₀ ⊆ Ω) {z : E} (hz : z∈Ω)
    (pos : 0 < infDist z X) (low : w₀-δ ≤ infDist z X) (hδ : 0 ≤ δ) :
    ∃ y∈eroded Ω X w₀, dist z y ≤ δ := by
  by_cases far : w₀ ≤ infDist z X
  · exact ⟨z,⟨hz,far⟩,by rw [dist_self]; exact hδ⟩
  rw [not_le] at far
  obtain ⟨p,hp,ep⟩ := hX.exists_infDist_eq_dist neX z
  obtain ⟨dd,hdd⟩ : ∃ dd : ℝ, infDist z X=dd := ⟨_,rfl⟩
  rw [hdd] at pos low far ep
  have hw₀ : 0 < w₀ := pos.trans far
  let u : E := (1/dd) • (z-p)
  have unit : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr pos.le)]
    rw [←dist_eq_norm,←ep]
    exact one_div_mul_cancel pos.ne'
  have back : p+dd • u=z := by
    simp only [u]
    rw [smul_smul,mul_one_div_cancel pos.ne',one_smul]
    abel
  have ray := NearestPoint.infDist_unit_ray hX ρ reach hp unit pos (far.trans hwρ)
    (by rw [back]; exact hdd)
  have level := ray w₀ ⟨hw₀,hwρ⟩
  have move : dist z (p+w₀ • u)=w₀-dd := by
    rw [←back,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,unit,mul_one,Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  refine ⟨p+w₀ • u,⟨room z hz (by rw [hdd]; exact pos) ?_,level.ge⟩,by rw [move]; linarith⟩
  rw [mem_closedBall,dist_comm,move]
  linarith

/-- **Reach of an eroded hole.** -/
theorem eroded_hasReach {Ω X : Set E} (hΩ : IsClosed Ω) (hX : IsCompact X) (neX : X.Nonempty)
    {ρ w₀ : ℝ} (reach : HasReach X ρ) (hw₀ : 0 < w₀) (hwρ : w₀ < ρ)
    (room : ∀ z∈Ω, 0 < infDist z X → closedBall z w₀ ⊆ Ω) :
    HasReach (eroded Ω X w₀) (w₀/2) := by
  apply hasReach_of_midpoint (isClosed_eroded hΩ w₀) (C:=1/(4*w₀)) (by positivity)
    (le_of_eq (by field_simp <;> ring))
  rintro y₁ ⟨Ω₁,f₁⟩ y₂ ⟨-,f₂⟩ close
  obtain ⟨D,hD⟩ : ∃ D : ℝ, dist y₁ y₂=D := ⟨_,rfl⟩
  rw [hD] at close ⊢
  have D0 : 0 ≤ D := hD ▸ dist_nonneg
  have low := infDist_midpoint_ge hw₀ f₁ f₂
  rw [hD] at low
  have small : D^2/(4*w₀) < w₀/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have inΩ : (1/2:ℝ) • (y₁+y₂)∈Ω := by
    apply room y₁ Ω₁ (hw₀.trans_le f₁)
    have e : (1/2:ℝ) • (y₁+y₂)-y₁=(1/2:ℝ) • (y₂-y₁) := by module
    rw [mem_closedBall,dist_eq_norm,e,norm_smul,Real.norm_of_nonneg (by norm_num),
      ←dist_eq_norm,dist_comm,hD]
    linarith
  obtain ⟨y,hy,near⟩ := exists_eroded_near hX neX reach hwρ room inΩ (by linarith) low
    (by positivity)
  exact ⟨y,hy,near.trans (le_of_eq (by ring))⟩

/-- **Erosion is Lipschitz in the body.** -/
theorem eroded_subset_cthickening {Ω X X' : Set E} (hX : IsCompact X) (neX : X.Nonempty)
    (hX' : IsCompact X') (sub : X ⊆ X') {ρ w₀ δ : ℝ} (reach' : HasReach X' ρ) (hwρ : w₀ < ρ)
    (room' : ∀ z∈Ω, 0 < infDist z X' → closedBall z w₀ ⊆ Ω) (hδ : 0 ≤ δ) (hδw : δ < w₀)
    (close : X' ⊆ cthickening δ X) : eroded Ω X w₀ ⊆ cthickening δ (eroded Ω X' w₀) := by
  rintro z ⟨hz,far⟩
  have neX' : X'.Nonempty := neX.mono sub
  have low : w₀-δ ≤ infDist z X' := by
    rw [le_infDist neX']
    intro x' hx'
    have near : infDist x' X ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ (mem_cthickening_iff.mp (close hx'))
    obtain ⟨x,hx,ex⟩ := hX.exists_infDist_eq_dist neX x'
    have tri := dist_triangle z x' x
    have := infDist_le_dist_of_mem (x:=z) hx
    linarith
  obtain ⟨y,hy,near⟩ := exists_eroded_near hX' neX' reach' hwρ room' hz (by linarith) low hδ
  exact mem_cthickening_of_dist_le z y δ _ hy near

end General

variable {d : ℕ}

/-- **An increasing reach path gives a reach path of eroded holes.** -/
theorem ReachPath.erode {B : ℝ → Set (Ambient d)} {R L w₀ : ℝ} (path : ReachPath B R L)
    (mono : ∀ t∈Icc (0:ℝ) 1, ∀ t'∈Icc (0:ℝ) 1, t ≤ t' → B t ⊆ B t') {Ω : Set (Ambient d)}
    (hΩ : IsCompact Ω) (hw₀ : 0 < w₀) (hwR : w₀ < R)
    (room : ∀ t∈Icc (0:ℝ) 1, ∀ z∈Ω, 0 < infDist z (B t) → closedBall z w₀ ⊆ Ω)
    (ne : (eroded Ω (B 1) w₀).Nonempty) :
    ReachPath (fun t => eroded Ω (B t) w₀) (w₀/2) L := by
  have one : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hτ : 0 < w₀/(2*(L+1)) := by
    have := path.speed
    positivity
  refine ⟨fun t _ => isCompact_eroded hΩ w₀,
    fun t ht => ne.mono (eroded_anti (mono t ht 1 one ht.2) (path.nonempty t ht) w₀),
    fun t ht => eroded_hasReach hΩ.isClosed (path.compact t ht) (path.nonempty t ht)
      (path.reach t ht) hw₀ hwR (room t ht),path.speed,
    fun t ht t' ht' le => Or.inr (eroded_anti (mono t ht t' ht' le) (path.nonempty t ht) w₀),?_⟩
  intro t ht t' ht' le
  refine ⟨?_,(eroded_anti (mono t ht t' ht' le) (path.nonempty t ht) w₀).trans
    (self_subset_cthickening _)⟩
  apply subset_cthickening_of_local (B:=fun t => eroded Ω (B t) w₀) path.speed hτ ?_ ht ht' le
  intro u hu u' hu' le' small
  have gap : 0 ≤ u'-u := sub_nonneg.mpr le'
  have bound : L*(u'-u) < w₀ := by
    have h1 : L*(u'-u) ≤ L*(w₀/(2*(L+1))) := mul_le_mul_of_nonneg_left small path.speed
    have h2 : L*(w₀/(2*(L+1))) ≤ w₀/2 := by
      rw [mul_div_assoc',div_le_div_iff₀ (by have := path.speed; positivity) (by norm_num)]
      nlinarith [path.speed]
    linarith
  exact eroded_subset_cthickening (path.compact u hu) (path.nonempty u hu) (path.compact u' hu')
    (mono u hu u' hu' le') (path.reach u' hu') hwR (room u' hu') (mul_nonneg path.speed gap) bound
    (path.close u hu u' hu' le').2

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.eroded_hasReach,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.eroded_subset_cthickening,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.ReachPath.erode] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
