import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskLip
import ExtendibilityPaper.SectionNine.MergingAsymmetricReadoutMidpoint

/-! The two sides of a rim in the normal tube of the tame sphere. A segment
in the tube from a point over a cap to a point of the band meets a normal
line over the rim, so the rim is at most as far as the band. Along a ray
leaving a nearest rim point the foot stays on its side of the rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The latitude measured toward the pole of the chosen cap. -/
def lat (j : Bool) (n : Boundary d) : ℝ := if j then n.val i else -(n.val i)

omit [NeZero d] in
theorem continuous_lat (j : Bool) : Continuous (lat i j) := by
  cases j
  · exact (show Continuous (fun n : Boundary d => -(n.val i)) from
      (continuous_boundary_coordinate i).neg)
  · exact continuous_boundary_coordinate i

omit [NeZero d] in
theorem mem_cap_iff (j : Bool) (n : Boundary d) : n∈cap i j ↔ 1/2 ≤ lat i j n := by
  cases j
  · change n.val i ≤ -(1:ℝ)/2 ↔ (1:ℝ)/2 ≤ -(n.val i)
    constructor <;> intro h <;> linarith
  · exact Iff.rfl

omit [NeZero d] in
theorem mem_rim_iff (j : Bool) (n : Boundary d) : n∈rim i j ↔ lat i j n=1/2 := by
  cases j
  · change n.val i=-1/2 ↔ -(n.val i)=(1:ℝ)/2
    constructor <;> intro h <;> linarith
  · exact Iff.rfl

omit [NeZero d] in
theorem mem_band_iff (n : Boundary d) : n∈band i ↔ ∀ j, lat i j n < 1/2 := by
  simp only [band,mem_compl_iff,mem_union,not_or,mem_cap_iff,not_le,Bool.forall_bool]

theorem isCompact_rimImage (j : Bool) : IsCompact (F.boundaryMap '' rim i j) := by
  apply IsCompact.image _ F.boundaryMap.contMDiff.continuous
  have closed : IsClosed {n : Boundary d | lat i j n=1/2} :=
    isClosed_eq (continuous_lat i j) continuous_const
  have eq : rim i j={n : Boundary d | lat i j n=1/2} := Set.ext fun n => mem_rim_iff i j n
  exact (eq ▸ closed).isCompact

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "nt" => WorkingCollar.normalTube F.toImmersedRegion ν
local notation "Γ" => F.boundaryMap '' band i

theorem nt_mem_tube (p : Boundary d) {t : ℝ} (ht : |t| < s) :
    nt (p,t)∈thickening s (range F.boundaryMap) :=
  mem_thickening_iff.mpr ⟨F.boundaryMap p,⟨p,rfl⟩,
    (F.toImmersedRegion.normalTube_dist ν p t).trans_lt ht⟩

include tube in
/-- Along a path in the tube, the latitude of the foot takes every value
between its values at the two ends. -/
theorem exists_level_on_path (hs : 0 < s) (γ : unitInterval → Ambient d) (hγ : Continuous γ)
    (inTube : ∀ l, γ l∈thickening s (range F.boundaryMap)) {p₀ p₁ : Boundary d} {t₀ t₁ : ℝ}
    (h0 : |t₀| < s) (h1 : |t₁| < s) (e0 : nt (p₀,t₀)=γ 0) (e1 : nt (p₁,t₁)=γ 1) (j : Bool)
    {c₀ : ℝ} (side : (lat i j p₀ ≤ c₀ ∧ c₀ ≤ lat i j p₁) ∨ (lat i j p₁ ≤ c₀ ∧ c₀ ≤ lat i j p₀)) :
    ∃ (l : unitInterval) (p' : Boundary d) (t' : ℝ), |t'| < s ∧ nt (p',t')=γ l ∧ lat i j p'=c₀ := by
  let coord (l : unitInterval) := F.toImmersedRegion.normalTubeCoordinates ν tube ⟨γ l,inTube l⟩
  have cont : Continuous (fun l => lat i j (coord l).val.1) :=
    (continuous_lat i j).comp (continuous_fst.comp (continuous_subtype_val.comp
      ((F.toImmersedRegion.continuous_normalTubeCoordinates ν tube hs).comp
        (hγ.subtype_mk inTube))))
  have v0 : (coord 0).val=(p₀,t₀) :=
    tube (coord 0).property ⟨mem_univ _,abs_lt.mp h0⟩
      ((F.toImmersedRegion.normalTubeCoordinates_right ν tube ⟨γ 0,inTube 0⟩).trans e0.symm)
  have v1 : (coord 1).val=(p₁,t₁) :=
    tube (coord 1).property ⟨mem_univ _,abs_lt.mp h1⟩
      ((F.toImmersedRegion.normalTubeCoordinates_right ν tube ⟨γ 1,inTube 1⟩).trans e1.symm)
  have hit : c₀∈range (fun l => lat i j (coord l).val.1) := by
    rcases side with h|h
    · apply intermediate_value_univ 0 1 cont
      change c₀∈Icc (lat i j (coord 0).val.1) (lat i j (coord 1).val.1)
      rw [v0,v1]
      exact h
    · apply intermediate_value_univ 1 0 cont
      change c₀∈Icc (lat i j (coord 1).val.1) (lat i j (coord 0).val.1)
      rw [v0,v1]
      exact h
  obtain ⟨l,hl⟩ := hit
  exact ⟨l,(coord l).val.1,(coord l).val.2,abs_lt.mpr (coord l).property.2,
    F.toImmersedRegion.normalTubeCoordinates_right ν tube ⟨γ l,inTube l⟩,hl⟩

include tube in
/-- **Side lemma.** A boundary point on the other side of the rim is at
least as far from a tube point as some point of the rim. -/
theorem exists_rim_point_le (hs : 0 < s) {p q : Boundary d} {t : ℝ} (ht : |t| < s)
    (close : dist (nt (p,t)) (F.boundaryMap q) < s) (j : Bool)
    (side : (lat i j p ≤ 1/2 ∧ 1/2 ≤ lat i j q) ∨ (lat i j q ≤ 1/2 ∧ 1/2 ≤ lat i j p)) :
    ∃ p'∈rim i j, dist (nt (p,t)) (F.boundaryMap p') ≤ dist (nt (p,t)) (F.boundaryMap q) := by
  set z := nt (p,t) with hz
  set g := F.boundaryMap q with hg
  let γ (l : unitInterval) : Ambient d := z+(l:ℝ) • (g-z)
  have hγ : Continuous γ := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have toG (l : unitInterval) : dist (γ l) g=(1-(l:ℝ))*dist z g := by
    rw [dist_eq_norm,dist_eq_norm,show γ l-g=(1-(l:ℝ)) • (z-g) by simp only [γ]; module,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr l.property.2)]
  have fromZ (l : unitInterval) : dist z (γ l)=(l:ℝ)*dist z g := by
    rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg l.property.1,dist_eq_norm,norm_sub_rev]
  have inTube (l : unitInterval) : γ l∈thickening s (range F.boundaryMap) := by
    refine mem_thickening_iff.mpr ⟨g,⟨q,rfl⟩,?_⟩
    rw [toG]
    nlinarith [l.property.1,l.property.2,dist_nonneg (x:=z) (y:=g)]
  have e0 : nt (p,t)=γ 0 := by
    change z=z+((0:unitInterval):ℝ) • (g-z)
    rw [show ((0:unitInterval):ℝ)=0 from rfl,zero_smul,add_zero]
  have e1 : nt (q,(0:ℝ))=γ 1 := by
    change F.boundaryMap q+(0:ℝ) • ν.map q=z+((1:unitInterval):ℝ) • (g-z)
    rw [show ((1:unitInterval):ℝ)=1 from rfl,zero_smul,add_zero,one_smul,add_sub_cancel]
  obtain ⟨l,p',t',ht',eq,level⟩ := exists_level_on_path F i ν tube hs γ hγ inTube ht
    (by rwa [abs_zero]) e0 e1 j (c₀:=1/2) side
  refine ⟨p',(mem_rim_iff i j p').mpr level,?_⟩
  have near := F.toImmersedRegion.normalTube_isNearest ν tube p' t' ht' q
  change dist (nt (p',t')) (F.boundaryMap p') ≤ dist (nt (p',t')) (F.boundaryMap q) at near
  rw [eq] at near
  calc dist z (F.boundaryMap p') ≤ dist z (γ l)+dist (γ l) (F.boundaryMap p') := dist_triangle _ _ _
    _ ≤ dist z (γ l)+dist (γ l) g := by linarith
    _ = dist z g := by rw [fromZ,toG]; ring

include tube in
/-- Over a foot in the closed band the distance to the band is the height. -/
theorem infDist_band_of_foot (hd : 2 ≤ d) {p : Boundary d} (hp : ∀ j, lat i j p ≤ 1/2) {t : ℝ}
    (ht : |t| < s) : infDist (nt (p,t)) Γ=|t| := by
  have closureBand : p∈closure (band i) := by
    by_cases strict : ∀ j, lat i j p < 1/2
    · exact subset_closure ((mem_band_iff i p).mpr strict)
    · push Not at strict
      obtain ⟨j,hj⟩ := strict
      exact rim_subset_closure_band i j ((mem_rim_iff i j p).mpr (le_antisymm (hp j) hj))
  have ne : (Γ).Nonempty := by
    obtain ⟨_,n,hn,-⟩ := physical_rim_nonempty F i hd true
    exact (closure_nonempty_iff.mp ⟨n,rim_subset_closure_band i true hn⟩).image _
  apply le_antisymm
  · rw [←infDist_closure]
    exact (infDist_le_dist_of_mem (image_closure_subset_closure_image
      F.boundaryMap.contMDiff.continuous ⟨p,closureBand,rfl⟩)).trans_eq
        (F.toImmersedRegion.normalTube_dist ν p t)
  · rw [←F.toImmersedRegion.normalTube_infDist ν tube p t ht]
    exact infDist_le_infDist_of_subset (image_subset_range _ _) ne

include tube in
/-- Over a foot in a cap the distance to the two caps is the height. -/
theorem infDist_capPair_of_foot {p : Boundary d} {j : Bool} (hp : 1/2 ≤ lat i j p) {t : ℝ}
    (ht : |t| < s) : infDist (nt (p,t)) (capPair F i)=|t| := by
  have mem : F.boundaryMap p∈capPair F i := by
    have := (mem_cap_iff i j p).mpr hp
    cases j
    · exact Or.inl ⟨p,this,rfl⟩
    · exact Or.inr ⟨p,this,rfl⟩
  apply le_antisymm
  · exact (infDist_le_dist_of_mem mem).trans_eq (F.toImmersedRegion.normalTube_dist ν p t)
  · rw [←F.toImmersedRegion.normalTube_infDist ν tube p t ht]
    apply infDist_le_infDist_of_subset _ ⟨_,mem⟩
    rintro x (⟨n,-,rfl⟩|⟨n,-,rfl⟩) <;> exact ⟨n,rfl⟩

include tube in
/-- **The foot stays on the cap side.** On the ray leaving a nearest rim
point through a point whose foot lies in the cap, every later point below
the tube radius has its foot in the cap. -/
theorem foot_stays (hs : 0 < s) (j : Bool) (reach : HasReach (F.boundaryMap '' rim i j) s)
    {w u : Ambient d} (hw : w∈F.boundaryMap '' rim i j) (hu : ‖u‖=1) {ρ₀ τ : ℝ} (hρ0 : 0 < ρ₀)
    (hρτ : ρ₀ ≤ τ) (hτs : τ < s) (start : infDist (w+ρ₀ • u) (F.boundaryMap '' rim i j)=ρ₀)
    {p₀ p : Boundary d} {t₀ t : ℝ} (ht₀ : |t₀| < s) (h₀ : nt (p₀,t₀)=w+ρ₀ • u)
    (side₀ : 1/2 ≤ lat i j p₀) (ht : |t| < s) (hτ : nt (p,t)=w+τ • u) : 1/2 ≤ lat i j p := by
  by_contra below
  rw [not_le] at below
  have ray := NearestPoint.infDist_unit_ray (isCompact_rimImage F i j) s reach hw hu hρ0
    (hρτ.trans_lt hτs) start
  let r (l : unitInterval) : ℝ := ρ₀+(l:ℝ)*(τ-ρ₀)
  have rpos (l : unitInterval) : 0 < r l := by
    have := mul_nonneg l.property.1 (sub_nonneg.mpr hρτ)
    simp only [r]; linarith
  have rlt (l : unitInterval) : r l < s := by
    have := mul_le_mul_of_nonneg_right l.property.2 (sub_nonneg.mpr hρτ)
    simp only [r]; linarith
  let γ (l : unitInterval) : Ambient d := w+r l • u
  have hγ : Continuous γ := continuous_const.add
    ((continuous_const.add (continuous_subtype_val.mul continuous_const)).smul continuous_const)
  have rimSub : F.boundaryMap '' rim i j ⊆ range F.boundaryMap := image_subset_range _ _
  have inTube (l : unitInterval) : γ l∈thickening s (range F.boundaryMap) := by
    refine mem_thickening_iff.mpr ⟨w,rimSub hw,?_⟩
    rw [dist_comm,dist_self_add_right,norm_smul,hu,mul_one,Real.norm_of_nonneg (rpos l).le]
    exact rlt l
  have e0 : nt (p₀,t₀)=γ 0 := by
    rw [h₀]
    change w+ρ₀ • u=w+(ρ₀+((0:unitInterval):ℝ)*(τ-ρ₀)) • u
    rw [show ((0:unitInterval):ℝ)=0 from rfl,zero_mul,add_zero]
  have e1 : nt (p,t)=γ 1 := by
    rw [hτ]
    change w+τ • u=w+(ρ₀+((1:unitInterval):ℝ)*(τ-ρ₀)) • u
    rw [show ((1:unitInterval):ℝ)=1 from rfl,one_mul,add_sub_cancel]
  obtain ⟨l,p',t',ht',eq,level⟩ := exists_level_on_path F i ν tube hs γ hγ inTube ht₀ ht e0 e1 j
    (c₀:=1/2) (Or.inr ⟨below.le,side₀⟩)
  have onRim : F.boundaryMap p'∈F.boundaryMap '' rim i j := ⟨p',(mem_rim_iff i j p').mpr level,rfl⟩
  have rayDist : infDist (γ l) (F.boundaryMap '' rim i j)=r l := ray (r l) ⟨rpos l,rlt l⟩
  have footDist : dist (γ l) (F.boundaryMap p')=|t'| := by
    rw [←eq]
    exact F.toImmersedRegion.normalTube_dist ν p' t'
  have sphere : |t'| ≤ infDist (γ l) (F.boundaryMap '' rim i j) := by
    rw [←eq,←F.toImmersedRegion.normalTube_infDist ν tube p' t' ht']
    exact infDist_le_infDist_of_subset rimSub ⟨_,hw⟩
  have nearestFoot : dist (γ l) (F.boundaryMap p')=infDist (γ l) (F.boundaryMap '' rim i j) :=
    le_antisymm (footDist.trans_le sphere) (infDist_le_dist_of_mem onRim)
  have nearestW : dist (γ l) w=infDist (γ l) (F.boundaryMap '' rim i j) := by
    rw [rayDist,dist_comm,dist_self_add_right,norm_smul,hu,mul_one,
      Real.norm_of_nonneg (rpos l).le]
  have inRimTube : γ l∈thickening s (F.boundaryMap '' rim i j) :=
    mem_thickening_iff.mpr ⟨w,hw,by rw [nearestW,rayDist]; exact rlt l⟩
  have same : F.boundaryMap p'=w :=
    (reach (γ l) inRimTube).unique ⟨onRim,nearestFoot⟩ ⟨hw,nearestW⟩
  have height : |t'|=r l := by rw [←footDist,nearestFoot,rayDist]
  have direction : r l • u=t' • ν.map p' := by
    have : F.boundaryMap p'+t' • ν.map p'=w+r l • u := eq
    rw [same] at this
    exact (add_left_cancel this).symm
  have target : nt (p',τ*t'/r l)=nt (p,t) := by
    rw [hτ]
    change F.boundaryMap p'+(τ*t'/r l) • ν.map p'=w+τ • u
    rw [same,show τ*t'/r l=(τ/r l)*t' by ring,←smul_smul,←direction,smul_smul,
      div_mul_cancel₀ _ (rpos l).ne']
  have bound : |τ*t'/r l| < s := by
    rw [abs_div,abs_mul,height,abs_of_pos (rpos l),abs_of_pos (hρ0.trans_le hρτ),
      mul_div_assoc,div_self (rpos l).ne',mul_one]
    exact hτs
  have coords := tube ⟨mem_univ _,abs_lt.mp bound⟩ ⟨mem_univ _,abs_lt.mp ht⟩ target
  have : p'=p := congrArg Prod.fst coords
  rw [←this,level] at below
  exact lt_irrefl _ below

end ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.exists_rim_point_le
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.foot_stays
