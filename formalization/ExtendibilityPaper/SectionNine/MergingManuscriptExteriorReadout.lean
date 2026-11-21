import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorHole

/-! The complementary region of the exterior readout for the standard
merging configuration at a uniform small ratio.

`exterior_hole_disk` gives, for every physical sphere tame at `s` and every
trench radius `640m ≤ s`, a smooth disk `D` tame at `w/128` that lies in
the filled sphere together with the open `m`-neighbourhood of the middle
band, misses the closed `h`-neighbourhood of the caps outside that
band neighbourhood, contains the closed `t`-neighbourhood of the band for
`t+m/4+w₀ ≤ m`, and whose complement inside the filled sphere lies within
`h+w₀` of the caps. `exterior_hole_configuration` reads this at `m=h=a`:
the disk lies in `BCDE`, misses `B`, and contains the buffer
`cthickening (a/2+2r)` of the band. No hypothesis beyond the physical
sphere data and `640a ≤ s` is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- **The complementary hole at the standard parameters.** -/
theorem outer_hole_standard (ν : F.toImmersedRegion.UnitNormal) {s R m h w₀ w σ : ℝ}
    (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (curv : F.toImmersedRegion.CurvatureBound ν s) {A G : Set (Ambient d)} (hA : IsCompact A)
    (neA : A.Nonempty) (subA : A ⊆ range F.boundaryMap) (reachA : HasReach A R)
    (hG : IsCompact G) (neG : G.Nonempty) (subG : G ⊆ range F.boundaryMap)
    (reachG : HasReach G R) (hR : 0 < R) (hRs : R ≤ s/2) (hm : 0 < m) (hmR : m ≤ R/8)
    (sep : ∀ a∈A, ∀ g∈G, m/5 ≤ dist a g)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ m/4) (hlow : 9*m/10 ≤ h)
    (hhigh : h ≤ 11*m/10) (hw₀ : 0 < w₀) (hw₀m : w₀ ≤ m/1024) (hw : 0 < w)
    (hww : w ≤ w₀/16) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach (outerHole F G A (2*m) (9*m/10) m h w₀) (w₀/2) ∧
      SeedRoundifiable (outerHole F G A (2*m) (9*m/10) m h w₀) ∧
      (outerHole F G A (2*m) (9*m/10) m h w₀).Nonempty ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel (outerHole F G A (2*m) (9*m/10) m h w₀) w σ hσ ∧
        D.IsTameBoundary (w/128) ∧
        (∀ z∈D.image, z∉F.image → infDist z G < m) ∧
        (∀ z∈D.image, ¬(infDist z A ≤ h ∧ m ≤ infDist z G)) ∧
        (∀ z : Ambient d, infDist z G+w₀ ≤ m → z∈D.image) ∧
        (∀ z∈F.image, z∉D.image → infDist z A < h+w₀) := by
  have m2 : 0 < m^2 := by positivity
  have H : TrenchData F ν s G R m (2*m) (9*m/10) (m/64) (1/16) (m/256) :=
    { hs := hs
      tube := tube
      curv := curv
      compact := hG
      nonempty := neG
      sub := F.boundaryMap_range_eq_frontier ▸ subG
      hR := hR
      hRs := by linarith
      reachG := reachG
      hm := hm
      hmR := by linarith
      hmc := le_rfl
      hcs := by linarith
      hcm := by linarith
      h₁0 := by positivity
      hhR := by linarith
      hε := by positivity
      hεm := by linarith
      hμ := by norm_num
      hμ1 := by norm_num
      bound := by nlinarith
      hρ := by positivity
      hρμ := by linarith
      hρR := by linarith
      hρε := by nlinarith
      hρh := by nlinarith
      hρm := by nlinarith }
  have ratio : 2*(9*m/10)/s ≤ 1/4 := by
    rw [div_le_iff₀ hs]
    linarith
  have pyth : (9*m/10)^2+(m/4)^2*(1+2*(9*m/10)/s) < m^2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1+2*(9*m/10)/s ≤ 5/4) (sq_nonneg (m/4))
    nlinarith
  have prod : (h+m/64)*(m+m/64) ≤ (11*m/10+m/64)*(m+m/64) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨reach,seed,D,image,tame⟩ := H.outer_hole_disk hA neA subA reachA (ξ:=m/5) (ξ':=m/4)
    (Δ:=m/10) (ρ₂:=m/512) (h:=h) (w₀:=w₀) (by positivity) sep cover pyth (by positivity) hlow
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith)
    (by nlinarith) (by positivity) (by linarith) (by linarith) hw₀ (by linarith) (by linarith)
    hw hww hσ hσw
  have ne := H.outerHole_nonempty A h (by linarith : w₀ ≤ m)
  have inner : outerHole F G A (2*m) (9*m/10) m h w₀ ⊆ D.image := by
    rw [image]
    exact (self_subset_cthickening _).trans
      (cthickening_subset_smoothDistanceSublevel (isCompact_outerHole F G A _ _ _ _ _) w σ hσ
        (by linarith))
  refine ⟨reach,seed,ne,D,image,tame,?_,?_,fun z near => inner (H.near_mem_hole A h near hw₀.le),?_⟩
  · intro z hz out
    rw [image] at hz
    exact H.hole_outside (by linarith) hw.le hσ (by linarith) hz out
  · intro z hz lobe
    rw [image] at hz
    exact disjoint_left.mp (sublevel_eroded_disjoint (Ω:=cthickening (2*m) F.image)
      (X:=outerBody F G A (2*m) (9*m/10) m h) F.isCompact_image.cthickening ne hw.le hσ
      (by linarith)) hz (Or.inr lobe)
  · intro z hz notD
    exact H.inside_near hA neA cover pyth hlow hw₀ (by linarith) hz fun mem => notD (inner mem)

variable (i : Fin d)

/-- The eroded hole of the exterior readout at trench radius `m`, lobe
height `h` and erosion `w₀`. -/
def exteriorCore (m h w₀ : ℝ) : Set (Ambient d) :=
  outerHole F (offsetBand F i (m/5)) (capPair F i) (2*m) (9*m/10) m h w₀

theorem isCompact_exteriorCore (m h w₀ : ℝ) : IsCompact (exteriorCore F i m h w₀) :=
  isCompact_outerHole F _ _ _ _ _ _ _

/-- **The complementary region of the exterior readout is a tame disk**,
for every physical sphere and every trench radius `640m ≤ s`. -/
theorem exterior_hole_disk {s a m h w₀ w σ : ℝ} (P : Physical F i s a) (hm : 0 < m)
    (hms : 640*m ≤ s) (hlow : 9*m/10 ≤ h) (hhigh : h ≤ 11*m/10) (hw₀ : 0 < w₀)
    (hw₀m : w₀ ≤ m/1024) (hw : 0 < w) (hww : w ≤ w₀/16) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach (exteriorCore F i m h w₀) (w₀/2) ∧ SeedRoundifiable (exteriorCore F i m h w₀) ∧
      (exteriorCore F i m h w₀).Nonempty ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel (exteriorCore F i m h w₀) w σ hσ ∧
        D.IsTameBoundary (w/128) ∧
        D.image ⊆ F.image ∪ thickening m (F.boundaryMap '' band i) ∧
        Disjoint D.image
          (cthickening h (capPair F i) \ thickening m (F.boundaryMap '' band i)) ∧
        (∀ t : ℝ, 0 ≤ t → t+m/4+w₀ ≤ m → cthickening t (F.boundaryMap '' band i) ⊆ D.image) ∧
        F.image \ D.image ⊆ thickening (h+w₀) (capPair F i) := by
  obtain ⟨hs,ν,curv,tube⟩ := id P.tame
  have reachA : HasReach (capPair F i) (s/80) := fun x hx =>
    capPair_hasReach_half F i P.tame P.rims P.sep x (thickening_mono (by linarith) _ hx)
  have reachG := offsetBand_hasReach_wide F i P (by positivity : 0 < m/5) (by linarith)
  obtain ⟨neG,cover,-⟩ := offset_readout_disk_wide F i P hm hms hlow hhigh
    (w:=m/4096) (σ:=m/4096/1024) (by positivity) le_rfl (by positivity) le_rfl
  have inBand := offsetBand_subset_band F i (by positivity : 0 < m/5)
  obtain ⟨reach,seed,ne,D,image,tame,outside,lobes,near,inside⟩ :=
    outer_hole_standard F ν hs tube curv
    (isCompact_capPair F i) (capPair_nonempty F i) (capPair_subset_range F i) reachA
    (isCompact_offsetBand F i _) neG diff_subset reachG (by positivity) (by linarith) hm
    (by linarith) (fun a ha g hg => offsetBand_separated F i ha hg)
    (fun q hq notCap => cover q (by
      rw [←patches_cover F i] at hq
      exact hq.resolve_left notCap)) hlow hhigh hw₀ hw₀m hw hww hσ hσw
  refine ⟨reach,seed,ne,D,image,tame,?_,?_,?_,?_⟩
  · intro z hz
    by_cases zin : z∈F.image
    · exact Or.inl zin
    · exact Or.inr (thickening_subset_of_subset m inBand
        ((mem_thickening_iff_infDist_lt neG).mpr (outside z hz zin)))
  · rw [disjoint_left]
    rintro z hz ⟨cap,notBand⟩
    refine lobes z hz ⟨ENNReal.toReal_le_of_le_ofReal (by linarith) (mem_cthickening_iff.mp cap),
      ?_⟩
    by_contra lt
    rw [not_le] at lt
    exact notBand (thickening_subset_of_subset m inBand
      ((mem_thickening_iff_infDist_lt neG).mpr lt))
  · intro t ht0 ht z hz
    apply near
    have close : infDist z (F.boundaryMap '' band i) ≤ t :=
      ENNReal.toReal_le_of_le_ofReal ht0 (mem_cthickening_iff.mp hz)
    have step : infDist z (offsetBand F i (m/5))-m/4 ≤ infDist z (F.boundaryMap '' band i) := by
      refine (le_infDist (band_nonempty F i P.dim)).mpr fun γ hγ => ?_
      have tri := infDist_le_infDist_add_dist (s:=offsetBand F i (m/5)) (x:=z) (y:=γ)
      linarith [cover γ hγ]
    linarith
  · rintro z ⟨zin,notD⟩
    exact (mem_thickening_iff_infDist_lt (capPair_nonempty F i)).mpr (inside z zin notD)

/-- **The complementary region for the configuration at thickness `a`**,
for `640a ≤ s`: a tame disk inside `BCDE` that misses `B` and contains
the closed `(a/2+2r)`-neighbourhood of the middle band. -/
theorem exterior_hole_configuration {s a w₀ w σ r : ℝ} (P : Physical F i s a)
    (wide : 640*a ≤ s) (hw₀ : 0 < w₀) (hw₀a : w₀ ≤ a/1024) (hw : 0 < w) (hww : w ≤ w₀/16)
    (hσ : 0 < σ) (hσw : σ ≤ w/1024) (hr : 0 ≤ r) (margin : 2*r+w₀ ≤ a/4) :
    HasReach (exteriorCore F i a a w₀) (w₀/2) ∧ SeedRoundifiable (exteriorCore F i a a w₀) ∧
    (exteriorCore F i a a w₀).Nonempty ∧
    ∃ D : SmoothDiskEmbedding d,
      D.image=smoothDistanceSublevel (exteriorCore F i a a w₀) w σ hσ ∧
      D.IsTameBoundary (w/128) ∧
      D.image ⊆ (configuration F i a).support ∧
      Disjoint D.image (configuration F i a).B ∧
      cthickening (a/2+2*r) (F.boundaryMap '' band i) ⊆ D.image ∧
      Disjoint (thickening (2*r) D.imageᶜ) (thickening (a/2) (F.boundaryMap '' band i)) ∧
      F.image \ D.image ⊆ thickening (a+w₀) (capPair F i) := by
  have ha := P.ha
  obtain ⟨reach,seed,ne,D,image,tame,sub,lobes,buffer,inside⟩ := exterior_hole_disk F i P
    (m:=a) (h:=a) ha wide (by linarith) (by linarith) hw₀ hw₀a hw hww hσ hσw
  have buf := buffer (a/2+2*r) (by positivity) (by linarith)
  refine ⟨reach,seed,ne,D,image,tame,?_,?_,buf,?_,inside⟩
  · rw [support_eq_thickening F i ha]
    intro z hz
    rcases sub hz with zin|zin
    · exact self_subset_thickening ha _ zin
    · exact thickening_subset_of_subset a (band_subset_image F i) zin
  · rw [disjoint_left]
    intro z hz hb
    exact disjoint_left.mp lobes hz ⟨thickening_subset_cthickening _ _ hb.1,hb.2⟩
  · rw [disjoint_left]
    intro x hx inBand
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    obtain ⟨g,hg,hxg⟩ := mem_thickening_iff.mp inBand
    apply hy
    refine buf (mem_cthickening_of_dist_le y g _ _ hg ?_)
    have tri := dist_triangle y x g
    rw [dist_comm y x] at tri
    linarith

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.outer_hole_standard,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exterior_hole_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exterior_hole_configuration] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
