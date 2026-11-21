import ExtendibilityPaper.SectionNine.MergingAsymmetricReadoutCorner

/-! Projection onto the asymmetric readout region of Theorem 9.16. A point
that violates the cap constraint by `δ₁` and the band constraint by `δ₂`
lies within `14δ₁+15δ₂` of the region. Over the caps the correction is
vertical or radial from the rim, below the band it is vertical, and at the
lip edge it uses the transverse corner. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal)
local notation "nt" => WorkingCollar.normalTube F.toImmersedRegion ν
local notation "Γ" => F.boundaryMap '' band i

/-- The standing data: a unit normal with injective tube of radius `s` whose
nonpositive side is the filled sphere, rims of reach `s`, thickness scale
`a ≤ s/4`, cap height `h` and band clearance `m` with
`h/2+a/16 ≤ m`, `m+a/4 ≤ h` and `h ≤ 5a/4`. -/
structure ReadoutData (s a h m : ℝ) : Prop where
  dim : 2 ≤ d
  hs : 0 < s
  tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s)
  out : ∀ (p : Boundary d) (t : ℝ), |t| < s → (nt (p,t)∈F.image ↔ t ≤ 0)
  reach : ∀ j, HasReach (F.boundaryMap '' rim i j) s
  ha : 0 < a
  has : a ≤ s/4
  low : h/2+a/16 ≤ m
  gap : m+a/4 ≤ h
  top : h ≤ 5*a/4

theorem band_nonempty (hd : 2 ≤ d) : (Γ).Nonempty := by
  obtain ⟨_,n,hn,-⟩ := physical_rim_nonempty F i hd true
  exact (closure_nonempty_iff.mp ⟨n,rim_subset_closure_band i true hn⟩).image _

theorem capPair_subset_range : capPair F i ⊆ range F.boundaryMap := by
  rintro x (⟨n,-,rfl⟩|⟨n,-,rfl⟩) <;> exact ⟨n,rfl⟩

/-- Membership in the region through the two distance constraints. -/
theorem mem_readoutBody_iff (hd : 2 ≤ d) {h m : ℝ} (hh : 0 ≤ h) {x : Ambient d} :
    x∈readoutBody F i h m ↔
      (x∈F.image ∨ infDist x (capPair F i) ≤ h) ∧ m ≤ infDist x Γ := by
  have cap : x∈cthickening h (capPair F i) ↔ infDist x (capPair F i) ≤ h := by
    rw [(isCompact_capPair F i).cthickening_eq_biUnion_closedBall hh]
    constructor
    · intro hx
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
      exact (infDist_le_dist_of_mem hy).trans (mem_closedBall.mp hxy)
    · intro hx
      obtain ⟨y,hy,e⟩ := (isCompact_capPair F i).exists_infDist_eq_dist (capPair_nonempty F i) x
      exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (e ▸ hx)⟩
  change (x∈F.image ∨ x∈cthickening h (capPair F i)) ∧ x∉thickening m Γ ↔ _
  rw [cap,mem_thickening_iff_infDist_lt (band_nonempty F i hd),not_lt]

theorem dist_nt (p : Boundary d) (t t' : ℝ) : dist (nt (p,t)) (nt (p,t'))=|t-t'| := by
  change dist (F.boundaryMap p+t • ν.map p) (F.boundaryMap p+t' • ν.map p)=_
  rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,ν.norm_one p,mul_one,Real.norm_eq_abs]

variable {s a h m : ℝ} (H : ReadoutData F i ν s a h m)
include H

theorem exists_coords {z : Ambient d} (hz : z∈thickening s (range F.boundaryMap)) :
    ∃ (p : Boundary d) (t : ℝ), |t| < s ∧ nt (p,t)=z :=
  ⟨(F.toImmersedRegion.normalTubeCoordinates ν H.tube ⟨z,hz⟩).val.1,
    (F.toImmersedRegion.normalTubeCoordinates ν H.tube ⟨z,hz⟩).val.2,
    abs_lt.mpr (F.toImmersedRegion.normalTubeCoordinates ν H.tube ⟨z,hz⟩).property.2,
    F.toImmersedRegion.normalTubeCoordinates_right ν H.tube ⟨z,hz⟩⟩

theorem ReadoutData.m_ge : 3*a/8 ≤ m := by linarith [H.low,H.gap]

theorem infDist_range_nt (p : Boundary d) {t : ℝ} (ht : |t| < s) :
    infDist (nt (p,t)) (range F.boundaryMap)=|t| :=
  F.toImmersedRegion.normalTube_infDist ν H.tube p t ht

/-- Below the band the correction is vertical. -/
theorem correct_band_low {p : Boundary d} (hp : ∀ j, lat i j p ≤ 1/2) {t δ₂ : ℝ} (ht : |t| < s)
    (ht0 : t ≤ 0) (hδ : 0 ≤ δ₂) (G : m-δ₂ ≤ infDist (nt (p,t)) Γ) :
    ∃ y'∈readoutBody F i h m, dist (nt (p,t)) y' ≤ δ₂ := by
  have hm := H.m_ge
  have ha := H.ha
  have hh0 : 0 ≤ h := by linarith [H.gap]
  rw [infDist_band_of_foot F i ν H.tube H.dim hp ht,abs_of_nonpos ht0] at G
  rcases le_total t (-m) with deep|shallow
  · refine ⟨nt (p,t),(mem_readoutBody_iff F i H.dim hh0).mpr ⟨Or.inl ((H.out p t ht).mpr ht0),?_⟩,
      by rw [dist_self]; exact hδ⟩
    rw [infDist_band_of_foot F i ν H.tube H.dim hp ht,abs_of_nonpos ht0]
    linarith
  · have hms : |(-m)| < s := by rw [abs_neg,abs_of_nonneg (by linarith)]; linarith [H.has,H.gap,H.top]
    refine ⟨nt (p,-m),(mem_readoutBody_iff F i H.dim hh0).mpr
      ⟨Or.inl ((H.out p (-m) hms).mpr (by linarith)),?_⟩,?_⟩
    · rw [infDist_band_of_foot F i ν H.tube H.dim hp hms,abs_neg,abs_of_nonneg (by linarith)]
    · rw [dist_nt,abs_of_nonneg (by linarith)]
      linarith

/-- Above the cap face the correction is vertical. -/
theorem correct_cap_high {p : Boundary d} {j : Bool} (hp : 1/2 ≤ lat i j p) {t δ₁ : ℝ}
    (ht : |t| < s) (hth : h < t)
    (P : nt (p,t)∈F.image ∨ infDist (nt (p,t)) (capPair F i) ≤ h+δ₁) :
    ∃ y'∈readoutBody F i h m, dist (nt (p,t)) y' ≤ δ₁ := by
  have hm := H.m_ge
  have ha := H.ha
  have hh0 : 0 < h := by linarith [H.gap]
  have hhs : |h| < s := by rw [abs_of_pos hh0]; linarith [H.has,H.top]
  have notIn : nt (p,t)∉F.image := fun hin => by
    have := (H.out p t ht).mp hin
    linarith
  have tle : t ≤ h+δ₁ := by
    have := P.resolve_left notIn
    rwa [infDist_capPair_of_foot F i ν H.tube hp ht,abs_of_pos (by linarith)] at this
  refine ⟨nt (p,h),(mem_readoutBody_iff F i H.dim hh0.le).mpr ⟨Or.inr ?_,?_⟩,?_⟩
  · rw [infDist_capPair_of_foot F i ν H.tube hp hhs,abs_of_pos hh0]
  · calc m ≤ h := by linarith [H.gap]
      _ = infDist (nt (p,h)) (range F.boundaryMap) := by
        rw [infDist_range_nt F i ν H p hhs,abs_of_pos hh0]
      _ ≤ infDist (nt (p,h)) Γ :=
        infDist_le_infDist_of_subset (image_subset_range _ _) (band_nonempty F i H.dim)
  · rw [dist_nt,abs_of_pos (by linarith)]
    linarith

/-- Near the rim on the cap side the correction is radial from the rim. -/
theorem correct_cap_radial {p : Boundary d} {j : Bool} (hp : 1/2 ≤ lat i j p) {t δ₂ : ℝ}
    (ht : |t| < s) (hδs : δ₂ ≤ a/8) (G : m-δ₂ ≤ infDist (nt (p,t)) Γ)
    (bad : infDist (nt (p,t)) Γ < m) : ∃ y'∈readoutBody F i h m, dist (nt (p,t)) y' ≤ δ₂ := by
  have hm := H.m_ge
  have ha := H.ha
  have hs := H.hs
  have mpos : 0 < m := by linarith
  have hms : m < s := by linarith [H.has,H.gap,H.top]
  have hh0 : 0 ≤ h := by linarith [H.gap]
  have ne := band_nonempty F i H.dim
  have rimK := isCompact_rimImage F i j
  have rimNe := physical_rim_nonempty F i H.dim j
  have rimSub : F.boundaryMap '' rim i j ⊆ range F.boundaryMap := image_subset_range _ _
  have sideAll (z : Ambient d) {p₁ : Boundary d} {t₁ : ℝ} (ht₁ : |t₁| < s) (hz : nt (p₁,t₁)=z)
      (hp₁ : 1/2 ≤ lat i j p₁) :
      ∀ g∈Γ, min (infDist z (F.boundaryMap '' rim i j)) s ≤ dist z g := by
    rintro _ ⟨q,hq,rfl⟩
    by_cases close : dist z (F.boundaryMap q) < s
    · subst hz
      obtain ⟨p',hp',le⟩ := exists_rim_point_le F i ν H.tube hs ht₁ close j
        (Or.inr ⟨((mem_band_iff i q).mp hq j).le,hp₁⟩)
      exact (min_le_left _ _).trans
        ((infDist_le_dist_of_mem (mem_image_of_mem F.boundaryMap hp')).trans le)
    · exact (min_le_right _ _).trans (not_lt.mp close)
  set y := nt (p,t) with hy
  have lower : min (infDist y (F.boundaryMap '' rim i j)) s ≤ infDist y Γ :=
    (le_infDist ne).mpr (sideAll y ht rfl hp)
  have ρle : infDist y (F.boundaryMap '' rim i j) ≤ infDist y Γ := by
    rcases le_total (infDist y (F.boundaryMap '' rim i j)) s with h1|h1
    · rwa [min_eq_left h1] at lower
    · rw [min_eq_right h1] at lower
      linarith
  have ρge : infDist y Γ ≤ infDist y (F.boundaryMap '' rim i j) := by
    rw [←infDist_closure (s:=Γ)]
    apply infDist_le_infDist_of_subset _ rimNe
    rintro _ ⟨n,hn,rfl⟩
    exact image_closure_subset_closure_image F.boundaryMap.contMDiff.continuous
      ⟨n,rim_subset_closure_band i j hn,rfl⟩
  obtain ⟨w,hw,hwd⟩ := rimK.exists_infDist_eq_dist rimNe y
  set ρ := infDist y (F.boundaryMap '' rim i j) with hρ
  have ρpos : 0 < ρ := by linarith
  have ρlt : ρ < m := by linarith
  let u : Ambient d := (1/ρ) • (y-w)
  have unitU : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr ρpos.le)]
    rw [←dist_eq_norm,←hwd]
    exact one_div_mul_cancel ρpos.ne'
  have back : w+ρ • u=y := by
    simp only [u]
    rw [smul_smul,mul_one_div_cancel ρpos.ne',one_smul]
    abel
  have start : infDist (w+ρ • u) (F.boundaryMap '' rim i j)=ρ := by rw [back]
  have ray := NearestPoint.infDist_unit_ray rimK s (H.reach j) hw unitU ρpos (ρlt.trans hms) start
  have y'R : infDist (w+m • u) (F.boundaryMap '' rim i j)=m := ray m ⟨mpos,hms⟩
  have y'w : dist (w+m • u) w=m := by
    rw [dist_comm,dist_self_add_right,norm_smul,unitU,mul_one,Real.norm_of_nonneg mpos.le]
  have inTube : w+m • u∈thickening s (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨w,rimSub hw,y'w.trans_lt hms⟩
  obtain ⟨p',t',ht',e'⟩ := exists_coords F i ν H inTube
  have side' : 1/2 ≤ lat i j p' := foot_stays F i ν H.tube hs j (H.reach j) hw unitU ρpos ρlt.le
    hms start ht back.symm hp ht' e'
  refine ⟨w+m • u,(mem_readoutBody_iff F i H.dim hh0).mpr ⟨?_,?_⟩,?_⟩
  · rcases le_or_gt t' 0 with h0|h0
    · left
      rw [←e']
      exact (H.out p' t' ht').mpr h0
    · right
      have bound : |t'| ≤ m := by
        rw [←infDist_range_nt F i ν H p' ht',e']
        exact (infDist_le_dist_of_mem (rimSub hw)).trans y'w.le
      rw [←e',infDist_capPair_of_foot F i ν H.tube side' ht']
      linarith [H.gap]
  · rw [le_infDist ne]
    intro g hg
    have := sideAll (w+m • u) ht' e' side' g hg
    rwa [y'R,min_eq_left hms.le] at this
  · have : dist y (w+m • u)=m-ρ := by
      rw [←back,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,unitU,mul_one,Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    rw [this]
    linarith

/-- Above the band the correction is vertical, then toward the nearest cap
point or along the corner direction. -/
theorem correct_band_high {p : Boundary d} (hp : ∀ j, lat i j p ≤ 1/2) {t δ₁ δ₂ : ℝ}
    (ht : |t| < s) (ht0 : 0 < t) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (small : δ₁+δ₂ ≤ a/1048576)
    (P : infDist (nt (p,t)) (capPair F i) ≤ h+δ₁) (G : m-δ₂ ≤ infDist (nt (p,t)) Γ) :
    ∃ y'∈readoutBody F i h m, dist (nt (p,t)) y' ≤ 14*δ₁+15*δ₂ := by
  have hm := H.m_ge
  have ha := H.ha
  have mpos : 0 < m := by linarith
  have hms : m < s := by linarith [H.has,H.gap,H.top]
  have hh0 : 0 < h := by linarith [H.gap]
  have ne := band_nonempty F i H.dim
  rw [infDist_band_of_foot F i ν H.tube H.dim hp ht,abs_of_pos ht0] at G
  have t2pos : 0 < max t m := lt_max_of_lt_left ht0
  have ht₂ : |max t m| < s := by
    rw [abs_of_pos t2pos]
    exact max_lt (by rwa [abs_of_pos ht0] at ht) hms
  have step1 : dist (nt (p,t)) (nt (p,max t m)) ≤ δ₂ := by
    rw [dist_nt,abs_of_nonpos (by linarith [le_max_left t m])]
    rcases le_total t m with h1|h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1]; linarith
  have bandOK : m ≤ infDist (nt (p,max t m)) Γ := by
    rw [infDist_band_of_foot F i ν H.tube H.dim hp ht₂,abs_of_pos t2pos]
    exact le_max_right _ _
  have dle : infDist (nt (p,max t m)) (capPair F i) ≤ h+δ₁+δ₂ := by
    have := infDist_le_infDist_add_dist (s:=capPair F i) (x:=nt (p,max t m)) (y:=nt (p,t))
    rw [dist_comm] at this
    linarith
  by_cases ok : infDist (nt (p,max t m)) (capPair F i) ≤ h
  · exact ⟨_,(mem_readoutBody_iff F i H.dim hh0.le).mpr ⟨Or.inr ok,bandOK⟩,by linarith⟩
  rw [not_le] at ok
  obtain ⟨c,hc,hcd⟩ := (isCompact_capPair F i).exists_infDist_eq_dist (capPair_nonempty F i)
    (nt (p,max t m))
  have cRange := capPair_subset_range F i hc
  have d0pos : 0 < dist (nt (p,max t m)) c := by linarith
  by_cases high : (m+h)/2 ≤ max t m
  · let y' : Ambient d := c+(h/dist (nt (p,max t m)) c) • (nt (p,max t m)-c)
    have dc : dist y' c=h := by
      simp only [y']
      rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg (by positivity),
        ←dist_eq_norm,div_mul_cancel₀ _ d0pos.ne']
    have mv : dist (nt (p,max t m)) y'=dist (nt (p,max t m)) c-h := by
      have eq : nt (p,max t m)-y'=(1-h/dist (nt (p,max t m)) c) • (nt (p,max t m)-c) := by
        simp only [y']
        module
      rw [dist_eq_norm (nt (p,max t m)) y',eq,norm_smul,Real.norm_of_nonneg
        (sub_nonneg.mpr ((div_le_one d0pos).mpr (by linarith))),←dist_eq_norm,sub_mul,one_mul,
        div_mul_cancel₀ _ d0pos.ne']
    refine ⟨y',(mem_readoutBody_iff F i H.dim hh0.le).mpr
      ⟨Or.inr ((infDist_le_dist_of_mem hc).trans dc.le),?_⟩,?_⟩
    · have sphere := infDist_le_infDist_add_dist (s:=range F.boundaryMap) (x:=nt (p,max t m)) (y:=y')
      rw [infDist_range_nt F i ν H p ht₂,abs_of_pos t2pos,mv] at sphere
      have up := infDist_le_infDist_of_subset (x:=y') (image_subset_range F.boundaryMap (band i)) ne
      linarith [H.gap]
    · have tri := dist_triangle (nt (p,t)) (nt (p,max t m)) y'
      linarith
  · rw [not_le] at high
    obtain ⟨y',hmv,hcap,hsphere⟩ := corner_correction F ν H.tube H.ha H.has hm H.gap H.top p
      (le_max_right t m) high.le cRange rfl (by linarith) (by linarith)
    refine ⟨y',(mem_readoutBody_iff F i H.dim hh0.le).mpr
      ⟨Or.inr ((infDist_le_dist_of_mem hc).trans hcap),?_⟩,?_⟩
    · rw [le_infDist ne]
      rintro _ ⟨q,-,rfl⟩
      exact hsphere q
    · have tri := dist_triangle (nt (p,t)) (nt (p,max t m)) y'
      linarith

/-- **Projection onto the region.** -/
theorem exists_near_point {y : Ambient d} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (small : δ₁+δ₂ ≤ a/1048576) (P : y∈F.image ∨ infDist y (capPair F i) ≤ h+δ₁)
    (G : m-δ₂ ≤ infDist y Γ) : ∃ y'∈readoutBody F i h m, dist y y' ≤ 14*δ₁+15*δ₂ := by
  have hm := H.m_ge
  have ha := H.ha
  have hh0 : 0 < h := by linarith [H.gap]
  have ne := band_nonempty F i H.dim
  by_cases hy : y∈thickening s (range F.boundaryMap)
  · obtain ⟨p,t,ht,rfl⟩ := exists_coords F i ν H hy
    by_cases inBand : ∀ j, lat i j p ≤ 1/2
    · rcases le_or_gt t 0 with h0|h0
      · obtain ⟨y',hy',close⟩ := correct_band_low F i ν H inBand ht h0 hδ₂ G
        exact ⟨y',hy',by linarith⟩
      · have notIn : nt (p,t)∉F.image := fun hin => absurd ((H.out p t ht).mp hin) (not_le.mpr h0)
        exact correct_band_high F i ν H inBand ht h0 hδ₁ hδ₂ small (P.resolve_left notIn) G
    · push Not at inBand
      obtain ⟨j,hj⟩ := inBand
      rcases le_or_gt t h with hth|hth
      · by_cases good : m ≤ infDist (nt (p,t)) Γ
        · refine ⟨nt (p,t),(mem_readoutBody_iff F i H.dim hh0.le).mpr ⟨?_,good⟩,
            by rw [dist_self]; positivity⟩
          rcases le_or_gt t 0 with h0|h0
          · exact Or.inl ((H.out p t ht).mpr h0)
          · right
            rwa [infDist_capPair_of_foot F i ν H.tube hj.le ht,abs_of_pos h0]
        · obtain ⟨y',hy',close⟩ := correct_cap_radial F i ν H hj.le ht (by linarith) G
            (not_le.mp good)
          exact ⟨y',hy',by linarith⟩
      · obtain ⟨y',hy',close⟩ := correct_cap_high F i ν H hj.le ht hth P
        exact ⟨y',hy',by linarith⟩
  · have rangeNe : (range F.boundaryMap).Nonempty :=
      (capPair_nonempty F i).mono (capPair_subset_range F i)
    have far : s ≤ infDist y (range F.boundaryMap) :=
      not_lt.mp fun lt => hy ((mem_thickening_iff_infDist_lt rangeNe).mpr lt)
    rcases P with hin|hcap
    · refine ⟨y,(mem_readoutBody_iff F i H.dim hh0.le).mpr ⟨Or.inl hin,?_⟩,
        by rw [dist_self]; positivity⟩
      have up := infDist_le_infDist_of_subset (x:=y) (image_subset_range F.boundaryMap (band i)) ne
      linarith [H.has,H.gap,H.top]
    · have down := infDist_le_infDist_of_subset (x:=y) (capPair_subset_range F i)
        (capPair_nonempty F i)
      linarith [H.has,H.top]

end ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.exists_near_point
