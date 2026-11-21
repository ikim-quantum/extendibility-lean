import ExtendibilityPaper.SectionNine.MergingAsymmetricReadoutCorrection
import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskSmooth
import ExtendibilityPaper.Geometry.NormalTubeSeparatedUnion
import ExtendibilityPaper.Geometry.SmoothDiskReach

/-! Positive reach of the asymmetric readout region of Theorem 9.16. For a
sphere tame at `s`, rims of reach `s`, caps separated by `s`, thickness
scale `a ≤ s/4`, cap height `h` and band clearance `m` with
`h/2+a/16 ≤ m`, `m+a/4 ≤ h ≤ 5a/4`, the filled sphere with the closed
`h`-neighborhood of the caps outside the open `m`-neighborhood of the band
has reach `a/4096`. Its smoothed neighborhoods are then regular domains
with tame boundary, they contain BC, and their witness buffers stay on the
selected sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
local notation "Γ" => F.boundaryMap '' band i

section Data
variable (ν : F.toImmersedRegion.UnitNormal) {s a h m : ℝ} (H : ReadoutData F i ν s a h m)
  (ht : F.IsTameBoundary s)
  (hsep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s ≤ dist p q)
include H ht hsep

theorem capPair_hasReach : HasReach (capPair F i) (s/2) := by
  have piece (j : Bool) : HasReach (capImage F i j) (s/2) := fun x hx =>
    cap_reach F i ht j (H.reach j) x (thickening_mono (by linarith [H.hs]) _ hx)
  exact HasReach.union_of_separated (piece false) (piece true)
    (fun p hp q hq => by linarith [hsep p hp q hq])

/-- At the midpoint of two close points of the region the cap constraint
fails by at most the squared distance over `a`, and the band constraint by
at most the squared distance over `4m`. -/
theorem midpoint_side {y₁ y₂ : Ambient d} (hy₁ : y₁∈readoutBody F i h m)
    (hy₂ : y₂∈readoutBody F i h m) (close : dist y₁ y₂ < a/2048) :
    ((1/2:ℝ) • (y₁+y₂)∈F.image ∨
      infDist ((1/2:ℝ) • (y₁+y₂)) (capPair F i) ≤ h+dist y₁ y₂^2/a) ∧
    m-dist y₁ y₂^2/(4*m) ≤ infDist ((1/2:ℝ) • (y₁+y₂)) Γ := by
  have hm := H.m_ge
  have ha := H.ha
  have hs := H.hs
  have mpos : 0 < m := by linarith
  have hh0 : 0 ≤ h := by linarith [H.gap]
  obtain ⟨P₁,G₁⟩ := (mem_readoutBody_iff F i H.dim hh0).mp hy₁
  obtain ⟨P₂,G₂⟩ := (mem_readoutBody_iff F i H.dim hh0).mp hy₂
  have G := infDist_midpoint_ge mpos G₁ G₂
  refine ⟨?_,G⟩
  set D := dist y₁ y₂ with hD
  have D0 : 0 ≤ D := dist_nonneg
  have Dsq : D^2 < (a/2048)^2 := pow_lt_pow_left₀ close D0 two_ne_zero
  have q1 : D^2/a ≤ a/4194304 := by
    rw [div_le_iff₀ ha]
    nlinarith
  have q0 : 0 ≤ D^2/a := by positivity
  have q2 : D^2/(4*m) ≤ D^2/a :=
    div_le_div_of_nonneg_left (sq_nonneg D) ha (by linarith)
  have toImage {y : Ambient d} (P : y∈F.image ∨ infDist y (capPair F i) ≤ h) :
      infDist y F.image ≤ h :=
    P.elim (fun hin => by rw [infDist_zero_of_mem hin]; exact hh0)
      (fun hc => (infDist_le_infDist_of_subset (capPair_subset_image F i)
        (capPair_nonempty F i)).trans hc)
  have viaImage (half : (infDist y₁ F.image+infDist y₂ F.image)/2 ≤ h/2) :
      (1/2:ℝ) • (y₁+y₂)∈F.image ∨
        infDist ((1/2:ℝ) • (y₁+y₂)) (capPair F i) ≤ h+D^2/a := by
    have imageNe : F.image.Nonempty := (capPair_nonempty F i).mono (capPair_subset_image F i)
    have ratio : s/(s-h) ≤ 2 := by
      rw [div_le_iff₀ (by linarith [H.has,H.top])]
      linarith [H.has,H.top]
    have ratio0 : 0 ≤ s/(s-h) := div_nonneg hs.le (by linarith [H.has,H.top])
    have bound := infDist_midpoint_le_of_reach F.isCompact_image imageNe hs (F.image_hasReach ht)
      (by linarith [H.has,H.top] : h < s) (toImage P₁) (toImage P₂)
      (by nlinarith [mul_le_mul_of_nonneg_right ratio D0,H.has])
    have sq : (s/(s-h)*D)^2 ≤ (2*D)^2 :=
      pow_le_pow_left₀ (mul_nonneg ratio0 D0) (mul_le_mul_of_nonneg_right ratio D0) 2
    have term : (s/(s-h)*D)^2/(4*s) ≤ D^2/a := by
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith [mul_nonneg (sq_nonneg D) (show 0 ≤ s-a by linarith [H.has]),
        mul_le_mul_of_nonneg_right sq ha.le]
    by_cases hin : (1/2:ℝ) • (y₁+y₂)∈F.image
    · exact Or.inl hin
    obtain ⟨q,hq,e⟩ := exists_frontier_nearest F.isCompact_image imageNe
      (fun inside => hin (interior_subset inside))
    rw [←F.boundaryMap_range_eq_frontier,←patches_cover F i] at hq
    rcases hq with hc|hb
    · right
      have := infDist_le_dist_of_mem (x:=(1/2:ℝ) • (y₁+y₂)) hc
      linarith
    · exfalso
      have := infDist_le_dist_of_mem (x:=(1/2:ℝ) • (y₁+y₂)) hb
      linarith [H.low]
  rcases P₁ with in₁|c₁
  · apply viaImage
    have := toImage P₂
    rw [infDist_zero_of_mem in₁]
    linarith
  rcases P₂ with in₂|c₂
  · apply viaImage
    have := toImage (Or.inr c₁)
    rw [infDist_zero_of_mem in₂]
    linarith
  right
  have room : 0 < s/2-h := by linarith [H.has,H.top]
  have ratio : s/2/(s/2-h) ≤ 8/3 := by
    rw [div_le_iff₀ room]
    linarith [H.has,H.top]
  have ratio0 : 0 ≤ s/2/(s/2-h) := div_nonneg (by linarith) room.le
  have bound := infDist_midpoint_le_of_reach (isCompact_capPair F i) (capPair_nonempty F i)
    (by linarith : 0 < s/2) (capPair_hasReach F i ν H ht hsep) (by linarith : h < s/2) c₁ c₂
    (by nlinarith [mul_le_mul_of_nonneg_right ratio D0,H.has])
  have sq : (s/2/(s/2-h)*D)^2 ≤ (8/3*D)^2 :=
    pow_le_pow_left₀ (mul_nonneg ratio0 D0) (mul_le_mul_of_nonneg_right ratio D0) 2
  have term : (s/2/(s/2-h)*D)^2/(4*(s/2)) ≤ D^2/a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_nonneg (sq_nonneg D) (show 0 ≤ 2*s-64*a/9 by linarith [H.has]),
      mul_le_mul_of_nonneg_right sq ha.le]
  linarith

/-- **Positive reach of the asymmetric readout region.** -/
theorem ReadoutData.hasReach : HasReach (readoutBody F i h m) (a/4096) := by
  have hm := H.m_ge
  have ha := H.ha
  apply hasReach_of_midpoint (isCompact_readoutBody F i h m).isClosed (C:=32/a) (by positivity)
    (by rw [show 8*(32/a)*(a/4096)=1/16 by field_simp; norm_num]; norm_num)
  intro y₁ hy₁ y₂ hy₂ close
  obtain ⟨P,G⟩ := midpoint_side F i ν H ht hsep hy₁ hy₂ (by linarith)
  set D := dist y₁ y₂ with hD
  have D0 : 0 ≤ D := dist_nonneg
  have Dsq : D^2 < (a/2048)^2 := pow_lt_pow_left₀ (by linarith) D0 two_ne_zero
  have q0 : 0 ≤ D^2/a := by positivity
  have qa : D^2/a*a=D^2 := div_mul_cancel₀ _ ha.ne'
  have q1 : D^2/a ≤ a/4194304 := by
    rw [div_le_iff₀ ha]
    nlinarith
  have q2 : D^2/(4*m) ≤ 2/3*(D^2/a) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 4*m)]
    nlinarith [mul_nonneg q0 (show 0 ≤ m-3*a/8 by linarith)]
  obtain ⟨y',hy',near⟩ := exists_near_point F i ν H (δ₁:=D^2/a) (δ₂:=D^2/(4*m)) q0
    (div_nonneg (sq_nonneg D) (by linarith)) (by linarith) P G
  refine ⟨y',hy',near.trans ?_⟩
  rw [show 32/a*D^2=32*(D^2/a) by ring]
  linarith

end Data

variable {s a h m : ℝ}

/-- **Reach from the physical hypotheses.** -/
theorem readoutBody_hasReach (hd : 2 ≤ d) (ht : F.IsTameBoundary s)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s)
    (hsep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s ≤ dist p q) (ha : 0 < a)
    (has : a ≤ s/4) (low : h/2+a/16 ≤ m) (gap : m+a/4 ≤ h) (top : h ≤ 5*a/4) :
    HasReach (readoutBody F i h m) (a/4096) := by
  obtain ⟨hs,ν,-,tube⟩ := id ht
  have H : ReadoutData F i (F.outwardNormal ν hs tube) s a h m :=
    ⟨hd,hs,F.outwardNormal_normalTube_injOn ν hs tube,
      fun p t bound => F.outwardNormal_mem_image_iff ν hs tube p bound,hΓ,ha,has,low,gap,top⟩
  exact H.hasReach F i _ ht hsep

/-- **The smoothed asymmetric region.** Its boundary is a regular level of
reach `w/128`, every disk parametrizing it is tame at `w/128`, it contains
B and C when `a ≤ h`, and it lies within `w+σ` of the physical region. -/
theorem smoothed_readout_regular (hd : 2 ≤ d) (ht : F.IsTameBoundary s)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s)
    (hsep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s ≤ dist p q) (ha : 0 < a)
    (has : a ≤ s/4) (low : h/2+a/16 ≤ m) (gap : m+a/4 ≤ h) (top : h ≤ 5*a/4) {w σ : ℝ}
    (hσ : 0 < σ) (hσw : σ ≤ w/64) (hw : 0 < w) (hwa : w ≤ a/32768) :
    IsCompact (smoothDistanceSublevel (readoutBody F i h m) w σ hσ) ∧
    frontier (smoothDistanceSublevel (readoutBody F i h m) w σ hσ)=
      {x | smoothDistance (readoutBody F i h m) σ hσ x=w} ∧
    HasReach (frontier (smoothDistanceSublevel (readoutBody F i h m) w σ hσ)) (w/128) ∧
    (∀ x∈frontier (smoothDistanceSublevel (readoutBody F i h m) w σ hσ),
      1/2 ≤ ‖fderiv ℝ (smoothDistance (readoutBody F i h m) σ hσ) x‖) ∧
    (∀ D : SmoothDiskEmbedding d,
      D.image=smoothDistanceSublevel (readoutBody F i h m) w σ hσ → D.IsTameBoundary (w/128)) ∧
    (a ≤ h → (configuration F i a).B ∪ (configuration F i a).C ⊆
      smoothDistanceSublevel (readoutBody F i h m) w σ hσ) ∧
    smoothDistanceSublevel (readoutBody F i h m) w σ hσ ⊆
      cthickening (w+σ) (readoutBody F i h m) := by
  have reach := readoutBody_hasReach F i hd ht hΓ hsep ha has low gap top
  have hS := isCompact_readoutBody F i h m
  have hh0 : 0 ≤ h := by linarith
  have hne : (readoutBody F i h m).Nonempty := by
    obtain ⟨x,hx⟩ := readoutBody_nonempty F i ht hh0 (by linarith : h < s)
    exact ⟨x,hx.1,fun mem => hx.2 (thickening_mono (by linarith) _ mem)⟩
  have hwR : w ≤ a/4096/8 := by linarith
  have edge := frontier_smoothDistanceSublevel hS (a/4096) reach hw hwR σ hσ hσw
  have hreg := fun (x : Ambient d) (hx : smoothDistance (readoutBody F i h m) σ hσ x=w) =>
    smoothDistance_level_regular hS (a/4096) reach hw hwR σ hσ hσw hx
  refine ⟨isCompact_smoothDistanceSublevel hS hne w σ hσ,edge,?_,?_,?_,?_,
    smoothDistanceSublevel_subset_cthickening hS hne w σ hσ⟩
  · rw [edge]
    exact smoothDistance_level_reach hS hne (a/4096) reach hw hwR σ hσ hσw
  · intro x hx
    exact (hreg x ((congrArg (fun A : Set (Ambient d) => x∈A) edge).mp hx)).1
  · intro D image
    apply D.isTameBoundary_of_boundary_eq_level (contDiff_smoothDistance _ σ hσ)
      (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hreg x hx).1)
      (D.boundaryMap_range_eq_frontier.trans (by rw [image]; exact edge)) (by positivity)
    · intro x hx v
      have bound := (fderiv ℝ (SmoothLevel.normal (smoothDistance (readoutBody F i h m) σ hσ)) x).le_opNorm v
      have scaled := mul_le_mul_of_nonneg_right (hreg x hx).2.2 (norm_nonneg v)
      calc
        _ ≤ w/128*((32/w)*‖v‖) := mul_le_mul_of_nonneg_left (bound.trans scaled) (by positivity)
        _ = (1/4)*‖v‖ := by field_simp; ring
        _ ≤ ‖v‖ := by linarith [norm_nonneg v]
    · exact smoothDistanceLevel_normalMap_injOn hS (a/4096) reach hw hwR σ hσ hσw
  · intro hah
    have inner : (configuration F i a).B ∪ (configuration F i a).C ⊆ readoutBody F i h m :=
      (output_subset_readoutBody F i (by linarith : m ≤ a)).trans
        (fun x hx => ⟨hx.1.imp id (fun mem => cthickening_mono hah _ mem),hx.2⟩)
    exact inner.trans ((self_subset_cthickening _).trans
      (cthickening_subset_smoothDistanceSublevel hS w σ hσ (by linarith)))

/-- **Inputs of the selected-sheet theorem.** Any smooth disk whose image is
the smoothed asymmetric region with `a ≤ h` is tame at every radius
`R ≤ w/128`, contains B and C, and its open `2r`-neighborhood lies in the
host `Y` outside the open `a/2`-neighborhood of the band, provided
`a/2+2r+w+σ ≤ m` and `Y` contains the open neighborhood of the filled
sphere of radius `2r+w+σ+h`. -/
theorem smoothed_readout_disk (hd : 2 ≤ d) (ht : F.IsTameBoundary s)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s)
    (hsep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s ≤ dist p q) (ha : 0 < a)
    (has : a ≤ s/4) (low : h/2+a/16 ≤ m) (gap : m+a/4 ≤ h) (top : h ≤ 5*a/4) (hah : a ≤ h)
    {w σ R r ρY : ℝ} (hσ : 0 < σ) (hσw : σ ≤ w/64) (hw : 0 < w) (hwa : w ≤ a/32768)
    (hR : 0 < R) (hRw : R ≤ w/128) {Y : Set (Ambient d)} (hY : thickening ρY F.image ⊆ Y)
    (fit : 2*r+(w+σ)+h ≤ ρY) (margin : a/2+2*r+(w+σ) ≤ m) (D : SmoothDiskEmbedding d)
    (image : D.image=smoothDistanceSublevel (readoutBody F i h m) w σ hσ) :
    D.IsTameBoundary R ∧ (configuration F i a).B ∪ (configuration F i a).C ⊆ D.image ∧
      D.image ⊆ cthickening (w+σ) (readoutBody F i h m) ∧
      thickening (2*r) D.image ⊆ Y \ thickening (a/2) Γ := by
  obtain ⟨-,-,-,-,tame,inner,outer⟩ := smoothed_readout_regular F i hd ht hΓ hsep ha has low gap
    top hσ hσw hw hwa
  have sub : D.image ⊆ cthickening (w+σ) (readoutBody F i h m) := image ▸ outer
  exact ⟨(tame D image).mono hR hRw,image ▸ inner hah,sub,
    readout_room F i (by linarith) (by linarith) sub hY fit margin⟩

end ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.smoothed_readout_disk
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.readoutBody_hasReach
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.smoothed_readout_regular
