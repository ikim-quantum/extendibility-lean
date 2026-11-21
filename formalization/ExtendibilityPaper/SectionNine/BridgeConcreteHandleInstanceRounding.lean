import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationGlue
import ExtendibilityPaper.SectionNine.BridgeCapRoundedDiskRecognition
import ExtendibilityPaper.SectionNine.MergingSmoothMin

/-! Rim roundings which keep the round caps.

The model rounding of `StandardAttachment.rounded_disk` interpolates the
squared radius between the analytically continued cap and wall profiles.
Just beyond a cap center its radius can be smaller than that of the cap, so
it need not contain the round caps and gives no full cap sheets.

Here a rounding is given by a squared radius in the two rim bands which is
the wall profile below the bands and the cap profile beyond them. Such a
body has a smooth positive radial profile in the bands and is the image of
the unit ball under an ambient diffeomorphism. Two profiles are used.

The additive profile is the regularized maximum of the two continued
profiles. It is at least both, so the body contains the whole
cap-and-handle union: material is only added.

The groove profile is the cap profile from each cap center outward and
lies between the cap and the wall profiles before it. The body contains
both round caps and lies in the cap-and-handle union: material is only
removed, and only from the handle. The free boundary leaves each cap
sphere tangentially, so the remaining tube piece has a cusp along the rim
while the body is smooth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.StandardMerging
variable {m : ℕ}

/-- The squared radius of the handle wall, continued to all heights. -/
def wallSq (t : ℝ) : ℝ := (2-(t/3)^2)^2

/-- The squared radius of the cap, continued to all heights. -/
def capSq (t : ℝ) : ℝ := 1-(|t|-3)^2

private theorem wall_expand (a : ℝ) :
    (2-((3+a)/3)^2)^2=1-4/3*a+2/9*a^2+4/27*a^3+a^4/81 := by ring

private theorem wallSq_shift (t : ℝ) : wallSq t=(2-((3+(|t|-3))/3)^2)^2 := by
  rw [wallSq,show 3+(|t|-3)=|t| by ring,div_pow,div_pow,sq_abs]

/-- Below the cap center the wall exceeds the cap by half the depth. -/
private theorem wall_above {a : ℝ} (lo : -1/2 ≤ a) (hi : a ≤ 0) :
    1-a^2+(-a)/2 ≤ (2-((3+a)/3)^2)^2 := by
  rw [wall_expand]
  have h : 0 ≤ a^2*(11/9+4/27*a) := mul_nonneg (sq_nonneg a) (by linarith)
  nlinarith [sq_nonneg (a^2)]

/-- Beyond the cap center the cap exceeds the wall by half the height. -/
private theorem cap_above {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) :
    (2-((3+a)/3)^2)^2+a/2 ≤ 1-a^2 := by
  rw [wall_expand]
  have h2 : a^2 ≤ 1/4 := by nlinarith
  have h3 : a^3 ≤ 1/8 := by nlinarith [mul_nonneg lo (sq_nonneg a)]
  have bracket : 0 ≤ 5/6-11/9*a-4/27*a^2-a^3/81 := by nlinarith
  nlinarith [mul_nonneg lo bracket]

theorem capSq_add_le_wallSq {t : ℝ} (lo : -1/2 ≤ |t|-3) (hi : |t|-3 ≤ 0) :
    capSq t+(-(|t|-3))/2 ≤ wallSq t := by
  have h := wall_above lo hi
  rw [wallSq_shift,capSq]
  linarith

theorem wallSq_add_le_capSq {t : ℝ} (lo : 0 ≤ |t|-3) (hi : |t|-3 ≤ 1/2) :
    wallSq t+(|t|-3)/2 ≤ capSq t := by
  have h := cap_above lo hi
  rw [wallSq_shift,capSq]
  linarith

/-- In the band of half-width `δ` the cap and wall radii are within the
window of half-width `2 δ` about one. -/
theorem band_handle_bounds {δ t : ℝ} (hδ : 0<δ) (small : δ≤1/8) (band : abs (|t|-3)≤δ) :
    (1-2*δ)^2≤capSq t ∧ capSq t≤1 ∧ wallSq t≤(1+2*δ)^2 := by
  have b := abs_le.mp band
  set a := |t|-3 with ha
  refine ⟨?_,?_,?_⟩
  · rw [capSq]
    nlinarith [sq_nonneg (a+δ),sq_nonneg (a-δ)]
  · rw [capSq]
    nlinarith [sq_nonneg a]
  · rw [wallSq_shift,←ha]
    have inner : 2-((3+a)/3)^2=1-2/3*a-a^2/9 := by ring
    rw [inner]
    have up : 1-2/3*a-a^2/9≤1+2*δ := by nlinarith [sq_nonneg a]
    have low : 0≤1-2/3*a-a^2/9 := by nlinarith [sq_nonneg (a+δ),sq_nonneg (a-δ)]
    exact pow_le_pow_left₀ low up 2

theorem contDiffAt_wallSq (t : ℝ) : ContDiffAt ℝ ∞ wallSq t := by
  unfold wallSq
  exact ((contDiffAt_const.sub ((contDiffAt_id.div_const 3).pow 2)).pow 2)

theorem contDiffAt_capSq {t : ℝ} (ht : t≠0) : ContDiffAt ℝ ∞ capSq t := by
  unfold capSq
  exact contDiffAt_const.sub (((contDiffAt_abs (n:=(⊤:ℕ∞)) ht).sub contDiffAt_const).pow 2)

/-- A squared radius for a rounding at band width `δ`. It is the wall
profile below the band, the cap profile beyond it, stays in the window of
half-width `2 δ` about one inside the band, and is smooth off the center
height zero. -/
structure SeamProfile (δ : ℝ) (ρ : ℝ → ℝ) : Prop where
  below : ∀ t, -1/2 ≤ |t|-3 → |t|-3 ≤ -δ → ρ t=wallSq t
  beyond : ∀ t, δ ≤ |t|-3 → |t|-3 ≤ 1/2 → ρ t=capSq t
  low : ∀ t, abs (|t|-3)≤δ → (1-2*δ)^2≤ρ t
  high : ∀ t, abs (|t|-3)≤δ → ρ t≤(1+2*δ)^2
  smooth : ∀ t, t≠0 → ContDiffAt ℝ ∞ ρ t

/-- The rounding of the cap-and-handle union with squared radius `ρ` in
the two bands of half-width `2 δ`. -/
def profileBody (m : ℕ) (δ : ℝ) (ρ : ℝ → ℝ) : Set (ℝ × Ambient m) :=
  {p | abs (|p.1|-3)<2*δ ∧ ‖p.2‖^2≤ρ p.1} ∪ {p | 2*δ≤abs (|p.1|-3) ∧ p∈handleBody m}

namespace SeamProfile
variable {δ : ℝ} {ρ : ℝ → ℝ}

theorem pos (P : SeamProfile δ ρ) (hδ : 0<δ) (small : δ≤1/8) {t : ℝ} (band : abs (|t|-3)<2*δ) :
    0<ρ t := by
  have b := abs_lt.mp band
  by_cases near : abs (|t|-3)≤δ
  · exact lt_of_lt_of_le (by nlinarith) (P.low t near)
  · rcases le_abs.mp (not_le.mp near).le with up|down
    · rw [P.beyond t up (by linarith),capSq]
      nlinarith
    · rw [P.below t (by linarith) (by linarith)]
      have h := capSq_add_le_wallSq (t:=t) (by linarith) (by linarith)
      have c : 0<capSq t := by rw [capSq]; nlinarith
      linarith

/-- Outside the band of half-width `δ` the rounding is the cap-and-handle
union. -/
theorem outside (P : SeamProfile δ ρ) (hδ : 0<δ) (small : δ≤1/8) (t : ℝ) (x : Ambient m)
    (far : δ≤abs (|t|-3)) : (t,x)∈profileBody m δ ρ ↔ (t,x)∈handleBody m := by
  by_cases band : abs (|t|-3)<2*δ
  · have b := abs_lt.mp band
    have mem : (t,x)∈profileBody m δ ρ ↔ ‖x‖^2≤ρ t :=
      ⟨fun h => h.elim (fun a => a.2) (fun a => absurd band (not_lt.mpr a.1)),
        fun h => Or.inl ⟨band,h⟩⟩
    rw [mem,handleBody_slice]
    rcases le_abs.mp far with up|down
    · rw [P.beyond t up (by linarith),if_neg (by linarith : ¬ |t|≤3),capSq]
      constructor <;> intro h <;> linarith
    · have ht : |t|≤3 := by linarith
      rw [P.below t (by linarith) (by linarith),if_pos ht]
      have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤3)).mpr ht
      rw [sq_abs] at sq
      have base : (0:ℝ)≤2-(t/3)^2 := by nlinarith
      exact sq_le_sq₀ (norm_nonneg x) base
  · exact ⟨fun h => h.elim (fun a => absurd a.1 band) (fun a => a.2),
      fun h => Or.inr ⟨not_lt.mp band,h⟩⟩

/-- The rounding is the image of the unit ball under an ambient
diffeomorphism. -/
theorem disk [NeZero m] (P : SeamProfile δ ρ) (hδ : 0<δ) (small : δ≤1/8) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=profileBody m δ ρ := by
  obtain ⟨D,H,eq,_⟩ := disk_of_local_seam_profiles (profileBody m δ ρ) hδ (by linarith)
    (P.outside hδ small) (fun p => Real.sqrt (ρ p.1))
    (fun t v band _ => by
      have b := abs_lt.mp band
      have tne : t≠0 := by
        rintro rfl
        rw [abs_zero] at b
        linarith
      have inner : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient m => ρ p.1) (t,v) :=
        (P.smooth t tne).comp (t,v) contDiffAt_fst
      exact inner.sqrt (P.pos hδ small band).ne')
    (fun t v band _ => Real.sqrt_pos.mpr (P.pos hδ small band))
    (fun t v r band unit hr => by
      have nr : ‖r • v‖=r := by rw [norm_smul,Real.norm_of_nonneg hr,unit,mul_one]
      constructor
      · rintro (⟨_,le⟩|⟨far,_⟩)
        · change ‖r • v‖^2≤ρ t at le
          rw [nr] at le
          exact Real.le_sqrt_of_sq_le le
        · exact absurd band (not_lt.mpr far)
      · intro le
        refine Or.inl ⟨band,?_⟩
        change ‖r • v‖^2≤ρ t
        rw [nr]
        have sq := pow_le_pow_left₀ hr le 2
        rwa [Real.sq_sqrt (P.pos hδ small band).le] at sq)
  exact ⟨D.trans H,eq⟩

/-- Off the closed rim zone the rounding is the cap-and-handle union. -/
theorem agree (P : SeamProfile δ ρ) (hδ : 0<δ) (small : δ≤1/8) {t : ℝ} {x : Ambient m}
    (out : ¬ (abs (|t|-3)≤δ ∧ |‖x‖-1|≤2*δ)) :
    (t,x)∈profileBody m δ ρ ↔ (t,x)∈handleBody m := by
  by_cases far : δ≤abs (|t|-3)
  · exact P.outside hδ small t x far
  · have band : abs (|t|-3)≤δ := (not_le.mp far).le
    have b := abs_le.mp band
    have wide : ¬ |‖x‖-1|≤2*δ := fun h => out ⟨band,h⟩
    obtain ⟨capLow,capHigh,wallHigh⟩ := band_handle_bounds hδ small band
    have strict : 2*δ < |‖x‖-1| := not_le.mp wide
    rcases lt_abs.mp strict with big|tiny
    · have sqBig : (1+2*δ)^2<‖x‖^2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      apply iff_of_false
      · rintro (⟨_,le⟩|⟨far2,_⟩)
        · have le' : ‖x‖^2≤ρ t := le
          linarith [P.high t band]
        · linarith
      · intro h
        rw [handleBody_slice] at h
        split_ifs at h with ht
        · have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤3)).mpr ht
          rw [sq_abs] at sq
          have le := pow_le_pow_left₀ (norm_nonneg x) h 2
          change ‖x‖^2≤wallSq t at le
          linarith
        · nlinarith [sq_nonneg (|t|-3)]
    · have sqTiny : ‖x‖^2<(1-2*δ)^2 :=
        pow_lt_pow_left₀ (by linarith) (norm_nonneg x) (by norm_num)
      apply iff_of_true
      · exact Or.inl ⟨by change abs (|t|-3)<2*δ; linarith,by
          change ‖x‖^2≤ρ t
          linarith [P.low t band]⟩
      · rw [handleBody_slice]
        split_ifs with ht
        · have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤3)).mpr ht
          rw [sq_abs] at sq
          nlinarith [norm_nonneg x]
        · rw [capSq] at capLow
          linarith

end SeamProfile

variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}

/-- In any prescribed open neighborhood of the two rims, every
sufficiently small positive width realizes the chosen profile on the
given attachment. The whole zone of the rounding lies in that neighborhood. -/
theorem profile_rounding_at_small_widths [NeZero m] (round : S.Round) (ρ : ℝ → ℝ → ℝ)
    (P : ∀ δ : ℝ, 0<δ → δ≤1/8 → SeamProfile δ (ρ δ))
    {U : Set (ℝ × Ambient m)} (openU : IsOpen U) (contains : attachingRims m ⊆ U) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ, 0 < δ → δ ≤ b → ∃ R : RimRounding S,
      R.capped = profileBody m δ (ρ δ) ∧ R.zone ⊆ U := by
  have compact : IsCompact (attachingRims m) :=
    (Set.toFinite ({-3,3}:Set ℝ)).isCompact.prod (isCompact_sphere _ _)
  have openO : IsOpen (S.capPiece false ∪ S.capPiece true) :=
    (S.isOpen_capPiece false).union (S.isOpen_capPiece true)
  obtain ⟨δ₀,pos₀,sub⟩ := compact.exists_cthickening_subset_open (openO.inter openU)
    (subset_inter round.rims_capPiece contains)
  refine ⟨min (δ₀/2) (1/8),lt_min (by linarith) (by norm_num),?_⟩
  intro δ hδ hbound
  have small : δ≤1/8 := hbound.trans (min_le_right _ _)
  have fit : 2*δ≤δ₀ := by linarith [hbound.trans (min_le_left _ _)]
  let zone := {p : ℝ × Ambient m | abs (|p.1|-3)≤δ ∧ |‖p.2‖-1|≤2*δ}
  have zoneFit : zone ⊆ cthickening δ₀ (attachingRims m) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have ht' : abs (|t|-3)≤δ := ht
    have hx' : |‖x‖-1|≤2*δ := hx
    have xb := abs_le.mp hx'
    have npos : 0<‖x‖ := by linarith
    have radial : dist x (‖x‖⁻¹ • x)=|‖x‖-1| := by
      have split : x-‖x‖⁻¹ • x=(1-‖x‖⁻¹) • x := by rw [sub_smul,one_smul]
      rw [dist_eq_norm,split,norm_smul,Real.norm_eq_abs]
      calc |1-‖x‖⁻¹| * ‖x‖=|1-‖x‖⁻¹| * |‖x‖| := by rw [abs_of_pos npos]
        _=|(1-‖x‖⁻¹)*‖x‖| := (abs_mul _ _).symm
        _=|‖x‖-1| := by rw [sub_mul,one_mul,inv_mul_cancel₀ npos.ne']
    have unit : ‖x‖⁻¹ • x∈sphere (0:Ambient m) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ npos.ne']
    by_cases sign : 0≤t
    · apply mem_cthickening_of_dist_le (t,x) (3,‖x‖⁻¹ • x) δ₀ (attachingRims m)
        ⟨Or.inr rfl,unit⟩
      rw [Prod.dist_eq]
      apply max_le
      · change dist t 3≤δ₀
        rw [Real.dist_eq]
        rw [abs_of_nonneg sign] at ht'
        linarith
      · change dist x (‖x‖⁻¹ • x)≤δ₀
        rw [radial]
        linarith
    · apply mem_cthickening_of_dist_le (t,x) (-3,‖x‖⁻¹ • x) δ₀ (attachingRims m)
        ⟨Or.inl rfl,unit⟩
      rw [Prod.dist_eq]
      apply max_le
      · change dist t (-3)≤δ₀
        rw [Real.dist_eq]
        rw [abs_of_neg (lt_of_not_ge sign)] at ht'
        have same : |t-(-3)|=|(-t)-3| := by rw [show t-(-3)=-((-t)-3) by ring,abs_neg]
        rw [same]
        linarith
      · change dist x (‖x‖⁻¹ • x)≤δ₀
        rw [radial]
        linarith
  have Q := P δ hδ small
  obtain ⟨Z,eq⟩ := Q.disk (m:=m) hδ small
  refine ⟨{ disk := Z
            zone := zone
            closed_zone := (isClosed_le ((continuous_fst.abs.sub continuous_const).abs)
              continuous_const).inter (isClosed_le
                ((continuous_snd.norm.sub continuous_const).abs) continuous_const)
            zone_caps := fun _ hx => (sub (zoneFit hx)).1
            agree := ?_
            inside := ?_ },eq,fun _ hx => (sub (zoneFit hx)).2⟩
  · rintro ⟨t,x⟩ out
    rw [eq]
    exact Q.agree hδ small out
  · intro i
    rw [eq]
    exact (S.holes_away i).trans (distalCapPatch_inside _
      (fun t x h => Q.outside hδ small t x (by linarith)) i)

/-- A family of seam profiles at all small band widths gives a rim
rounding of every standard attachment in round normal form, with capped
body the rounding at one of these widths. -/
theorem exists_profile_rounding [NeZero m] (round : S.Round) (ρ : ℝ → ℝ → ℝ)
    (P : ∀ δ : ℝ, 0<δ → δ≤1/8 → SeamProfile δ (ρ δ)) :
    ∃ (δ : ℝ) (R : RimRounding S), 0<δ ∧ δ≤1/8 ∧ R.capped=profileBody m δ (ρ δ) := by
  obtain ⟨b,hb,small⟩ := profile_rounding_at_small_widths round ρ P isOpen_univ (subset_univ _)
  let δ := min b (1/8)
  have pos : 0 < δ := lt_min hb (by norm_num)
  obtain ⟨R,eq,_⟩ := small δ pos (min_le_left _ _)
  exact ⟨δ,R,pos,min_le_right _ _,eq⟩

/-! The additive profile. -/

/-- The squared radius of the additive rounding. -/
def filletSq (δ t : ℝ) : ℝ := smoothMax (δ/2) (wallSq t) (capSq t)

theorem wallSq_le_filletSq {δ : ℝ} (hδ : 0<δ) (t : ℝ) : wallSq t≤filletSq δ t :=
  le_smoothMax_left (by linarith) _ _

theorem capSq_le_filletSq {δ : ℝ} (hδ : 0<δ) (t : ℝ) : capSq t≤filletSq δ t :=
  le_smoothMax_right (by linarith) _ _

theorem filletSq_profile {δ : ℝ} (hδ : 0<δ) (small : δ≤1/8) : SeamProfile δ (filletSq δ) where
  below := fun t lo hi => by
    apply smoothMax_of_le (by linarith)
    have h := capSq_add_le_wallSq (t:=t) lo (by linarith)
    linarith
  beyond := fun t lo hi => by
    apply smoothMax_of_ge (by linarith)
    have h := wallSq_add_le_capSq (t:=t) (by linarith) hi
    linarith
  low := fun t band =>
    (band_handle_bounds hδ small band).1.trans (capSq_le_filletSq hδ t)
  high := fun t band => by
    obtain ⟨_,capHigh,wallHigh⟩ := band_handle_bounds hδ small band
    by_cases h : capSq t+δ/2≤wallSq t
    · rw [filletSq,smoothMax_of_le (by linarith) h]
      exact wallHigh
    · have le := smoothMax_le_add (ε:=δ/2) (by linarith) (le_of_lt (not_le.mp h))
      rw [filletSq]
      nlinarith
  smooth := fun t ht =>
    (contDiff_smoothMax (δ/2)).contDiffAt.comp t ((contDiffAt_wallSq t).prodMk (contDiffAt_capSq ht))

/-- The additive rounding contains the cap-and-handle union. -/
theorem handleBody_subset_fillet {δ : ℝ} (hδ : 0<δ) :
    handleBody m ⊆ profileBody m δ (filletSq δ) := by
  rintro ⟨t,x⟩ hp
  by_cases band : abs (|t|-3)<2*δ
  · refine Or.inl ⟨band,?_⟩
    rw [handleBody_slice] at hp
    split_ifs at hp with ht
    · exact (pow_le_pow_left₀ (norm_nonneg x) hp 2).trans (wallSq_le_filletSq hδ t)
    · have : ‖x‖^2≤capSq t := by rw [capSq]; linarith
      exact this.trans (capSq_le_filletSq hδ t)
  · exact Or.inr ⟨not_lt.mp band,hp⟩

/-- Every standard attachment in round normal form has a rim rounding
whose capped body contains the whole cap-and-handle union. In particular
it contains both filled caps at every rim point. -/
theorem exists_additive_rounding [NeZero m] (round : S.Round) :
    ∃ R : RimRounding S, handleBody m ⊆ R.capped := by
  obtain ⟨δ,R,hδ,_,eq⟩ := exists_profile_rounding round filletSq
    (fun δ hδ small => filletSq_profile hδ small)
  exact ⟨R,eq ▸ handleBody_subset_fillet hδ⟩

/-! The groove profile. -/

/-- The squared radius of the groove rounding: the cap profile wherever
the wall does not exceed it, and the wall profile once the wall exceeds
the cap by the margin `δ/2`. -/
def grooveSq (δ t : ℝ) : ℝ :=
  capSq t+(wallSq t-capSq t)*softStep ((wallSq t-capSq t)/(δ/4)-1)

theorem capSq_le_grooveSq {δ : ℝ} (hδ : 0<δ) (t : ℝ) : capSq t≤grooveSq δ t := by
  rw [grooveSq]
  by_cases h : capSq t≤wallSq t
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (softStep_nonneg ((wallSq t-capSq t)/(δ/4)-1))]
  · have neg : (wallSq t-capSq t)/(δ/4)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [softStep_of_le (by linarith)]
    linarith

theorem grooveSq_of_wall_le {δ t : ℝ} (hδ : 0<δ) (h : wallSq t≤capSq t) :
    grooveSq δ t=capSq t := by
  have neg : (wallSq t-capSq t)/(δ/4)≤0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [grooveSq,softStep_of_le (by linarith)]
  ring

theorem grooveSq_le_wallSq {δ t : ℝ} (h : capSq t≤wallSq t) : grooveSq δ t≤wallSq t := by
  rw [grooveSq]
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (softStep_le_one ((wallSq t-capSq t)/(δ/4)-1)))]

theorem grooveSq_profile {δ : ℝ} (hδ : 0<δ) (small : δ≤1/8) : SeamProfile δ (grooveSq δ) where
  below := fun t lo hi => by
    have h := capSq_add_le_wallSq (t:=t) lo (by linarith)
    have big : 2≤(wallSq t-capSq t)/(δ/4) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [grooveSq,softStep_of_ge (by linarith)]
    ring
  beyond := fun t lo hi => by
    have h := wallSq_add_le_capSq (t:=t) (by linarith) hi
    exact grooveSq_of_wall_le hδ (by linarith)
  low := fun t band =>
    (band_handle_bounds hδ small band).1.trans (capSq_le_grooveSq hδ t)
  high := fun t band => by
    obtain ⟨_,capHigh,wallHigh⟩ := band_handle_bounds hδ small band
    by_cases h : capSq t≤wallSq t
    · exact (grooveSq_le_wallSq h).trans wallHigh
    · rw [grooveSq_of_wall_le hδ (le_of_lt (not_le.mp h))]
      nlinarith
  smooth := fun t ht => by
    have w := contDiffAt_wallSq t
    have c := contDiffAt_capSq ht
    have step : ContDiffAt ℝ ∞ (fun t => softStep ((wallSq t-capSq t)/(δ/4)-1)) t :=
      contDiff_softStep.contDiffAt.comp t (((w.sub c).div_const (δ/4)).sub contDiffAt_const)
    exact c.add ((w.sub c).mul step)

/-- The groove rounding contains the points of both round caps. -/
theorem caps_subset_groove {δ : ℝ} (hδ : 0<δ) {p : ℝ × Ambient m}
    (hp : (|p.1|-3)^2+‖p.2‖^2≤1) : p∈profileBody m δ (grooveSq δ) := by
  by_cases band : abs (|p.1|-3)<2*δ
  · refine Or.inl ⟨band,?_⟩
    have : ‖p.2‖^2≤capSq p.1 := by rw [capSq]; linarith
    exact this.trans (capSq_le_grooveSq hδ p.1)
  · exact Or.inr ⟨not_lt.mp band,Or.inr hp⟩

/-- The groove rounding lies in the cap-and-handle union. -/
theorem groove_subset_handleBody {δ : ℝ} (hδ : 0<δ) (small : δ≤1/8) :
    profileBody m δ (grooveSq δ) ⊆ handleBody m := by
  rintro ⟨t,x⟩ (⟨band,le⟩|⟨_,h⟩)
  · have b := abs_lt.mp band
    have le' : ‖x‖^2≤grooveSq δ t := le
    rw [handleBody_slice]
    split_ifs with ht
    · have cw := capSq_add_le_wallSq (t:=t) (by linarith) (by linarith)
      have upper := grooveSq_le_wallSq (δ:=δ) (t:=t) (by linarith)
      have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤3)).mpr ht
      rw [sq_abs] at sq
      have base : (0:ℝ)≤2-(t/3)^2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg x) base).mp (le'.trans upper)
    · have wc := wallSq_add_le_capSq (t:=t) (by linarith) (by linarith)
      rw [grooveSq_of_wall_le hδ (by linarith),capSq] at le'
      linarith
  · exact h

/-- Every standard attachment in round normal form has a rim rounding
whose capped body contains both round caps and lies in the cap-and-handle
union. Material is removed from the handle only. -/
theorem exists_groove_rounding [NeZero m] (round : S.Round) :
    ∃ R : RimRounding S, {p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2≤1} ⊆ R.capped ∧
      R.capped ⊆ handleBody m := by
  obtain ⟨δ,R,hδ,small,eq⟩ := exists_profile_rounding round grooveSq
    (fun δ hδ small => grooveSq_profile hδ small)
  exact ⟨R,fun p hp => eq ▸ caps_subset_groove hδ hp,eq ▸ groove_subset_handleBody hδ small⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.SeamProfile.disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.profile_rounding_at_small_widths,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_profile_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_additive_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_groove_rounding] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_groove_rounding
