import ExtendibilityPaper.SectionNine.BridgeHandleFilletRecognition
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognitionRim
import ExtendibilityPaper.SectionNine.BridgeCapBoundaryLocalRounding
import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationGlue

/-! Disk recognition for the capped body of a fillet attachment.

The capped body may differ from the cap-and-handle union on both sides:
added material in the fillet images and absent material where the tube
does not fill its cylinder. The recognition therefore uses the actual
frontier. A frontier point near which the body is the unrounded union lies
on a cap beyond its center height or on the wall of the handle, and both
are outward transverse. Every other frontier point of the two rim bands
is tested, either by a positive radial derivative or by a monotone profile
in the two corner coordinates of the extended handle chart.

For the second test the body is given near the point as the nonpositive
set of one function of the corner coordinates `(‖x‖ - 1, 1 - |u|)` with
nonnegative partial derivatives of positive sum. This is the form of a
smooth minimum of the two coordinates. Whether it adds or removes
material is not assumed, since the description is an equivalence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}

/-- A compact body which contains the two open round caps, agrees with the
cap-and-handle union away from the rim heights, and whose rounded frontier
points in the rim bands pass the transversal or the monotone test, is a
disk. Frontier points near which the body is the unrounded union, at
heights other than the cap centers, need no test. -/
theorem exists_rounded_frontier_window [NeZero m] {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (Ω : Set (ℝ × Ambient m)), IsCompact Ω → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ (t : ℝ) (x : Ambient m), δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) →
      ({p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2<1} ⊆ Ω) →
      (∀ (t : ℝ) (x : Ambient m), abs (|t|-3)<2*δ → (t,x)∈frontier Ω →
        (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ q∈handleBody m)) →
        ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧
          (0<fderiv ℝ (fun y => φ (t,y)) x x ∨
            (abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ ∧ MonotoneMaterialProfile ε φ t x))) →
      ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=Ω := by
  obtain ⟨σ,pos,le,main⟩ := disk_of_boundary_local_material_rounding (m:=m) hε
  refine ⟨σ,pos,le,?_⟩
  intro Ω compact δ hδ small outside caps rounded
  have openCaps : IsOpen {p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2<1} :=
    isOpen_lt (((continuous_fst.abs.sub continuous_const).pow 2).add
      (continuous_snd.norm.pow 2)) continuous_const
  have center : ∀ t : ℝ, abs (|t|-3)<2*δ → (t,(0:Ambient m))∈interior Ω := by
    intro t band
    apply interior_maximal caps openCaps
    change (|t|-3)^2+‖(0:Ambient m)‖^2<1
    rw [norm_zero]
    have := abs_lt.mp band
    nlinarith
  have boundary : ∀ (t : ℝ) (x : Ambient m), abs (|t|-3)<2*δ → (t,x)∈frontier Ω →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧
        (0<fderiv ℝ (fun y => φ (t,y)) x x ∨
          (abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ ∧ MonotoneMaterialProfile ε φ t x)) := by
    intro t x band front
    have hx : x≠0 := by
      rintro rfl
      exact front.2 (center t band)
    have posX : 0<‖x‖^2 := by
      have := norm_pos_iff.mpr hx
      positivity
    have sq : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => ‖q.2‖^2) (t,x) :=
      (contDiff_norm_sq ℝ).contDiffAt.comp (t,x) contDiffAt_snd
    by_cases plain : |t|≠3 ∧ ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ q∈handleBody m)
    · obtain ⟨ne,loc⟩ := plain
      rcases lt_or_gt_of_ne ne with lt|gt
      · refine ⟨fun q => ‖q.2‖^2-(2-(q.1/3)^2)^2,?_,?_,Or.inl ?_⟩
        · have a : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => q.1) (t,x) := contDiffAt_fst
          exact sq.sub ((contDiffAt_const.sub ((a.div_const 3).pow 2)).pow 2)
        · have near : ∀ᶠ q : ℝ × Ambient m in 𝓝 (t,x), |q.1| < 3 :=
            (continuous_fst.abs.continuousAt (x:=(t,x))).eventually (gt_mem_nhds lt)
          filter_upwards [near,loc] with q hq same
          rw [same,show q=(q.1,q.2) from rfl,handleBody_slice,if_pos hq.le]
          have s := (sq_le_sq₀ (abs_nonneg q.1) (by norm_num : (0:ℝ)≤3)).mpr hq.le
          rw [sq_abs] at s
          have base : (0:ℝ)≤2-(q.1/3)^2 := by nlinarith
          rw [sub_nonpos]
          exact (sq_le_sq₀ (norm_nonneg q.2) base).symm
        · change 0 < (fderiv ℝ (fun y : Ambient m => ‖y‖^2-(2-(t/3)^2)^2) x) x
          rw [fderiv_sub_const (f:=fun y : Ambient m => ‖y‖^2) ((2-(t/3)^2)^2),
            fderiv_norm_sq_apply]
          simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)
      · have tne : t≠0 := by
          rintro rfl
          rw [abs_zero] at gt
          linarith
        refine ⟨fun q => ‖q.2‖^2-(1-(|q.1|-3)^2),?_,?_,Or.inl ?_⟩
        · have a : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => |q.1|) (t,x) :=
            (contDiffAt_abs (n:=(⊤:ℕ∞)) tne).comp (t,x) contDiffAt_fst
          exact sq.sub (contDiffAt_const.sub ((a.sub contDiffAt_const).pow 2))
        · have near : ∀ᶠ q : ℝ × Ambient m in 𝓝 (t,x), 3 < |q.1| :=
            (continuous_fst.abs.continuousAt (x:=(t,x))).eventually (lt_mem_nhds gt)
          filter_upwards [near,loc] with q hq same
          rw [same,show q=(q.1,q.2) from rfl,handleBody_slice,if_neg (not_le.mpr hq)]
          constructor <;> intro h <;> linarith
        · change 0 < (fderiv ℝ (fun y : Ambient m => ‖y‖^2-(1-(|t|-3)^2)) x) x
          rw [fderiv_sub_const (f:=fun y : Ambient m => ‖y‖^2) (1-(|t|-3)^2),fderiv_norm_sq_apply]
          simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)
    · exact rounded t x band front (fun ne loc => plain ⟨ne,loc⟩)
  obtain ⟨⟨D,H,eq,_⟩,_⟩ := main Ω compact hδ small outside center boundary
  exact ⟨D.trans H,eq⟩

/-- The two corner coordinates of an extended cylinder point. The handle
wall has first coordinate zero and the port has second coordinate zero. -/
def cornerCoordinates (q : ℝ × Ambient m) : ℝ × ℝ := (‖q.2‖-1,1-|q.1|)

private theorem length_formula (z : ℝ) : lengthAt z=4-2/(1+z^2) := rfl

private theorem rimRadius_formula' (a z : ℝ) :
    rimRadius a z=(2/(1+z^2)+(1-(a/(4-2/(1+z^2)))^2))*z := rfl

private theorem length_near {z e : ℝ} (hz : 0<z) (he : |z-1|≤e) : |lengthAt z-3|≤2*e := by
  rw [length_formula]
  have den : (0:ℝ)<1+z^2 := by positivity
  set d : ℝ := 2/(1+z^2) with hd
  have prod : d*(1+z^2)=2 := by rw [hd]; field_simp
  have e0 : 0≤e := (abs_nonneg _).trans he
  have b := abs_le.mp he
  have wide : z+1≤2*(1+z^2) := by nlinarith [sq_nonneg (z-1/4)]
  have up : (1-d)*(1+z^2)≤2*e*(1+z^2) := by nlinarith
  have down : (d-1)*(1+z^2)≤2*e*(1+z^2) := by nlinarith
  have u := le_of_mul_le_mul_right up den
  have l := le_of_mul_le_mul_right down den
  rw [abs_le]
  constructor <;> linarith

section Corner
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}

/-- The extended handle chart contains a product neighborhood of the two
rims in the corner coordinates. -/
theorem StandardAttachment.Round.exists_corner_box (round : S.Round) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ε₀≤1/2 ∧ ∀ q : ℝ × Ambient m, |‖q.2‖-1|<ε₀ → abs (|q.1|-1)<ε₀ →
      q∈S.tubeChart.source := by
  let K : Set (ℝ × Ambient m) := ({-1,1} : Set ℝ) ×ˢ sphere (0:Ambient m) 1
  have compact : IsCompact K := (Set.toFinite ({-1,1} : Set ℝ)).isCompact.prod (isCompact_sphere _ _)
  have sub : K ⊆ S.tubeChart.source := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    apply round.cylinder_source
    refine ⟨?_,sphere_subset_closedBall hx⟩
    rcases hu with h|h
    · change u= -1 at h
      rw [h]; exact ⟨le_rfl,by norm_num⟩
    · change u=1 at h
      rw [h]; exact ⟨by norm_num,le_rfl⟩
  obtain ⟨δ,pos,thick⟩ := compact.exists_thickening_subset_open S.tubeChart.open_source sub
  refine ⟨min δ (1/2),lt_min pos (by norm_num),min_le_right _ _,?_⟩
  intro q h2 h1
  apply thick
  rw [mem_thickening_iff]
  have b2 := abs_lt.mp (h2.trans_le (min_le_right _ _))
  have b1 := abs_lt.mp (h1.trans_le (min_le_right _ _))
  have npos : 0<‖q.2‖ := by linarith
  have radial : dist q.2 (‖q.2‖⁻¹ • q.2)=|‖q.2‖-1| := by
    have split : q.2-‖q.2‖⁻¹ • q.2=(1-‖q.2‖⁻¹) • q.2 := by rw [sub_smul,one_smul]
    rw [dist_eq_norm,split,norm_smul,Real.norm_eq_abs]
    calc |1-‖q.2‖⁻¹| * ‖q.2‖=|1-‖q.2‖⁻¹| * |‖q.2‖| := by rw [abs_of_pos npos]
      _=|(1-‖q.2‖⁻¹)*‖q.2‖| := (abs_mul _ _).symm
      _=|‖q.2‖-1| := by rw [sub_mul,one_mul,inv_mul_cancel₀ npos.ne']
  have unit : ‖q.2‖⁻¹ • q.2∈sphere (0:Ambient m) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ npos.ne']
  by_cases sign : 0≤q.1
  · refine ⟨(1,‖q.2‖⁻¹ • q.2),⟨Or.inr rfl,unit⟩,?_⟩
    rw [Prod.dist_eq]
    apply max_lt
    · change dist q.1 1<δ
      rw [Real.dist_eq]
      rw [abs_of_nonneg sign] at h1
      exact h1.trans_le (min_le_left _ _)
    · change dist q.2 (‖q.2‖⁻¹ • q.2)<δ
      rw [radial]
      exact h2.trans_le (min_le_left _ _)
  · refine ⟨(-1,‖q.2‖⁻¹ • q.2),⟨Or.inl rfl,unit⟩,?_⟩
    rw [Prod.dist_eq]
    apply max_lt
    · change dist q.1 (-1)<δ
      rw [Real.dist_eq]
      rw [abs_of_neg (lt_of_not_ge sign)] at h1
      have same : |q.1-(-1)|=|(-q.1)-1| := by
        rw [show q.1-(-1)=-((-q.1)-1) by ring,abs_neg]
      rw [same]
      exact h1.trans_le (min_le_left _ _)
    · change dist q.2 (‖q.2‖⁻¹ • q.2)<δ
      rw [radial]
      exact h2.trans_le (min_le_left _ _)

/-- A function which near a point is one differentiable monotone function
of the corner coordinates of the extended handle chart has a monotone
material profile there. The point lies near a rim height and off the axis,
and the corner box of the stated size lies in the chart. -/
theorem monotoneMaterialProfile_of_corner {ε₀ : ℝ} (hε₀ : ε₀≤1/2)
    (box : ∀ q : ℝ × Ambient m, |‖q.2‖-1|<ε₀ → abs (|q.1|-1)<ε₀ → q∈S.tubeChart.source)
    {ψ : ℝ × ℝ → ℝ} (dψ : Differentiable ℝ ψ)
    (mono : ∀ w, 0≤fderiv ℝ ψ w (1,0) ∧ 0≤fderiv ℝ ψ w (0,1) ∧
      0<fderiv ℝ ψ w (1,0)+fderiv ℝ ψ w (0,1))
    {φ : ℝ × Ambient m → ℝ} {t : ℝ} {x : Ambient m} (ht : abs (|t|-3)<ε₀) (hx : x≠0)
    (rep : ∀ᶠ q in 𝓝 (t,x), φ q=ψ (cornerCoordinates (S.tubeChart.symm q))) :
    MonotoneMaterialProfile (ε₀/4) φ t x := by
  intro r hr near eq
  refine ⟨ψ,dψ _,?_,(mono _).1,(mono _).2.1,(mono _).2.2⟩
  have e0 : 0<ε₀ := by linarith [abs_nonneg (r-1)]
  have npos : 0<‖x‖ := norm_pos_iff.mpr hx
  set v : Ambient m := ‖x‖⁻¹ • x with hv
  have unit : ‖v‖=1 := by
    rw [hv,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ npos.ne']
  have tb := abs_lt.mp ht
  -- The sign of the height.
  obtain ⟨s,hs,st⟩ : ∃ s : ℝ, |s|=1 ∧ s*|t|=t := by
    by_cases sign : 0≤t
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg sign]⟩
    · exact ⟨-1,by rw [abs_neg,abs_one],by rw [abs_of_neg (lt_of_not_ge sign)]; ring⟩
  -- Continuity of the fixed-height ray.
  have d1 : Continuous fun z : ℝ => 2/(1+z^2) :=
    continuous_const.div (by fun_prop) (fun z => by positivity)
  have Lc : Continuous fun z : ℝ => 4-2/(1+z^2) := continuous_const.sub d1
  have Lne : ∀ z : ℝ, 4-2/(1+z^2)≠0 := by
    intro z
    have : 2/(1+z^2)≤2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg z])
    linarith
  have rr : Continuous fun z : ℝ => rimRadius |t| z := by
    have base : Continuous fun z : ℝ => (2/(1+z^2)+(1-(|t|/(4-2/(1+z^2)))^2))*z :=
      (d1.add (continuous_const.sub ((continuous_const.div Lc Lne).pow 2))).mul continuous_id
    exact base
  have sv : Continuous fun a : ℝ => a • v :=
    (contDiff_id.smul contDiff_const : ContDiff ℝ 0 (fun a : ℝ => a • v)).continuous
  have cont : ContinuousAt (fun z : ℝ => ((t,rimRadius |t| z • v) : ℝ × Ambient m)) r :=
    (continuous_const.prodMk (sv.comp rr)).continuousAt
  have base : ((t,rimRadius |t| r • v) : ℝ × Ambient m)=(t,x) := by
    rw [←eq,hv,smul_smul,mul_inv_cancel₀ npos.ne',one_smul]
  have ev1 : ∀ᶠ z in 𝓝 r, φ (t,rimRadius |t| z • v)=
      ψ (cornerCoordinates (S.tubeChart.symm (t,rimRadius |t| z • v))) :=
    cont.eventually (by
      change ∀ᶠ q in 𝓝 ((t,rimRadius |t| r • v) : ℝ × Ambient m), _
      rw [base]
      exact rep)
  have ev2 : ∀ᶠ z in 𝓝 r, |z-1|<ε₀/4 :=
    (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds near
  have ev3 : ∀ᶠ z in 𝓝 r, 0<z := lt_mem_nhds hr
  filter_upwards [ev1,ev2,ev3] with z h1 h2 h3
  change φ (t,rimRadius |t| z • v)=ψ (rimCoordinates |t| z)
  rw [h1]
  have ray := physical_rim_ray s |t| z hs h3.le v unit
  rw [st] at ray
  have Lnear := abs_le.mp (length_near h3 h2.le)
  have Lpos : 0<lengthAt z := by linarith
  have nz : ‖z • v‖=z := by rw [norm_smul,Real.norm_of_nonneg h3.le,unit,mul_one]
  have src : ((t/lengthAt z,z • v) : ℝ × Ambient m)∈S.tubeChart.source := by
    apply box
    · change |‖z • v‖-1|<ε₀
      rw [nz]
      linarith
    · change abs (|t/lengthAt z|-1)<ε₀
      rw [abs_div,abs_of_pos Lpos,abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt,lt_div_iff₀ Lpos]
        nlinarith
      · rw [sub_lt_iff_lt_add,div_lt_iff₀ Lpos]
        nlinarith
  have inv : S.tubeChart.symm (t,rimRadius |t| z • v)=(t/lengthAt z,z • v) := by
    rw [←ray,←S.handle_map src]
    exact S.tubeChart.left_inv src
  rw [inv]
  change ψ (‖z • v‖-1,1-|t/lengthAt z|)=ψ (z-1,1-|t|/lengthAt z)
  rw [nz,abs_div,abs_of_pos Lpos]

end Corner

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

namespace FilletAttachment

/-- The two open round caps lie in the capped body. -/
theorem open_caps_subset (B : FilletAttachment S f) :
    {p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2<1} ⊆ B.cappedBody := by
  intro p hp
  refine Or.inl (Or.inl ?_)
  rw [roundCaps_eq]
  exact le_of_lt (show (|p.1|-3)^2+‖p.2‖^2<1 from hp)

/-- Agreement with the cap-and-handle union away from the rim heights. It
holds when both fillet images lie within the band of half-width `δ` of
the rim heights and the tube fills its cylinder outside the two corner
neighborhoods of size `ε`, with `4 ε ≤ δ`. The first condition bounds the
added material and the second the absent material. -/
theorem outside_of_window (B : FilletAttachment S f) {ε δ : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (wide : 4*ε≤δ)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈B.coord '' B.tube)
    (low : ∀ i, ∀ y∈B.filletImage i, abs (|y.1|-3)<δ) :
    ∀ (t : ℝ) (x : Ambient m), δ≤abs (|t|-3) → ((t,x)∈B.cappedBody ↔ (t,x)∈handleBody m) := by
  intro t x far
  apply B.cappedBody_agree
  · rintro (h|h)
    · exact (not_lt.mpr far) (low false _ h)
    · exact (not_lt.mpr far) (low true _ h)
  · rintro ⟨q,⟨inner,missing⟩,eq⟩
    have near : ¬ (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) := fun h => missing (tubeFull q inner h)
    rw [not_or,not_le,not_le] at near
    have au : |q.1|≤1 := abs_le.mpr ⟨inner.1.1.le,inner.1.2.le⟩
    have ax : ‖q.2‖≤1 := mem_closedBall_zero_iff.mp inner.2
    have gt := physicalHandle_height_gt hε small near.1 near.2
    have le := physicalHandle_height_le au ax
    have ht : (physicalHandle q).1=t := congrArg Prod.fst eq
    rw [ht] at gt le
    rw [abs_of_nonpos (by linarith : |t|-3≤0)] at far
    linarith

/-- Disk recognition for the capped body of a full fillet attachment from
the tests on its rounded frontier in the two rim bands. -/
theorem exists_rounding_window [NeZero m] [T2Space M] [CompactSpace M] {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (B : FilletAttachment S f), S.Round →
      (∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i) → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ (t : ℝ) (x : Ambient m), δ≤abs (|t|-3) → ((t,x)∈B.cappedBody ↔ (t,x)∈handleBody m)) →
      (∀ (t : ℝ) (x : Ambient m), abs (|t|-3)<2*δ → (t,x)∈frontier B.cappedBody →
        (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ q∈handleBody m)) →
        ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
          (∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ φ q≤0)) ∧
          (0<fderiv ℝ (fun y => φ (t,y)) x x ∨
            (abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ ∧ MonotoneMaterialProfile ε φ t x))) →
      ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=B.cappedBody := by
  obtain ⟨σ,pos,le,main⟩ := exists_rounded_frontier_window (m:=m) hε
  refine ⟨σ,pos,le,?_⟩
  intro B round full δ hδ small outside rounded
  exact main B.cappedBody (B.compact_cappedBody round full) hδ small outside B.open_caps_subset
    rounded

/-- Disk recognition when the rounded frontier is given by one monotone
function of the corner coordinates of the extended handle chart. The
window `η` depends on the standard attachment only. At a rounded frontier
point of a rim band the point lies in the window and in the handle chart,
and near it the capped body is the nonpositive set of `ψ` in the corner
coordinates. The partial derivatives of `ψ` are nonnegative with positive
sum, as for a smooth minimum of the two coordinates. -/
theorem exists_corner_rounding_window [NeZero m] [T2Space M] [CompactSpace M] (round : S.Round) :
    ∃ η : ℝ, 0<η ∧ η≤1/2 ∧ ∀ (B : FilletAttachment S f),
      (∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i) → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ (t : ℝ) (x : Ambient m), δ≤abs (|t|-3) → ((t,x)∈B.cappedBody ↔ (t,x)∈handleBody m)) →
      ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∀ w, 0≤fderiv ℝ ψ w (1,0) ∧ 0≤fderiv ℝ ψ w (0,1) ∧
        0<fderiv ℝ ψ w (1,0)+fderiv ℝ ψ w (0,1)) →
      (∀ (t : ℝ) (x : Ambient m), abs (|t|-3)<2*δ → (t,x)∈frontier B.cappedBody →
        (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ q∈handleBody m)) →
        abs (|t|-3)<η ∧ abs (‖x‖-1)<η ∧ (t,x)∈S.tubeOpen ∧
          ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ ψ (cornerCoordinates (S.tubeChart.symm q))≤0)) →
      ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=B.cappedBody := by
  obtain ⟨ε₀,e0,ehalf,box⟩ := round.exists_corner_box
  obtain ⟨σ,spos,sle,main⟩ := exists_rounding_window (S:=S) (f:=f) (ε:=ε₀/4) (by linarith)
  refine ⟨min σ ε₀,lt_min spos e0,(min_le_left _ _).trans sle,?_⟩
  intro B full δ hδ small outside ψ sψ mono corner
  apply main B round full hδ small outside
  intro t x band front rounded
  obtain ⟨nt,nx,inTube,loc⟩ := corner t x band front rounded
  have tb := abs_lt.mp (nt.trans_le ((min_le_right _ _).trans ehalf))
  have xb := abs_lt.mp (nx.trans_le ((min_le_right _ _).trans ehalf))
  have hx : x≠0 := by
    rintro rfl
    rw [norm_zero] at xb
    linarith
  have tne : t≠0 := by
    rintro rfl
    rw [abs_zero] at tb
    linarith
  have tgt : (t,x)∈S.tubeChart.target := S.tube_target inTube
  have src := S.tubeChart.map_target tgt
  have eq : physicalHandle (S.tubeChart.symm (t,x))=(t,x) := by
    rw [←S.handle_map src]
    exact S.tubeChart.right_inv tgt
  have first : (S.tubeChart.symm (t,x)).1*lengthAt ‖(S.tubeChart.symm (t,x)).2‖=t :=
    congrArg Prod.fst eq
  have second : (2/(1+‖(S.tubeChart.symm (t,x)).2‖^2)+(1-(S.tubeChart.symm (t,x)).1^2)) •
      (S.tubeChart.symm (t,x)).2=x := congrArg Prod.snd eq
  have h1 : (S.tubeChart.symm (t,x)).1≠0 := by
    intro zero
    rw [zero,zero_mul] at first
    exact tne first.symm
  have h2 : (S.tubeChart.symm (t,x)).2≠0 := by
    intro zero
    rw [zero,smul_zero] at second
    exact hx second.symm
  have sτ : ContDiffAt ℝ ∞ S.tubeChart.symm (t,x) :=
    S.smooth_tube_inverse.contDiffAt (S.tubeChart.open_target.mem_nhds tgt)
  have c1 : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => ‖q.2‖) (S.tubeChart.symm (t,x)) :=
    (contDiffAt_norm ℝ h2).comp (S.tubeChart.symm (t,x)) contDiffAt_snd
  have c2 : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => |q.1|) (S.tubeChart.symm (t,x)) :=
    (contDiffAt_abs (n:=(⊤:ℕ∞)) h1).comp (S.tubeChart.symm (t,x)) contDiffAt_fst
  have cc : ContDiffAt ℝ ∞ (cornerCoordinates (m:=m)) (S.tubeChart.symm (t,x)) :=
    (c1.sub contDiffAt_const).prodMk (contDiffAt_const.sub c2)
  refine ⟨fun q => ψ (cornerCoordinates (S.tubeChart.symm q)),?_,loc,Or.inr ⟨?_,?_,?_⟩⟩
  · exact sψ.contDiffAt.comp (t,x) (cc.comp (t,x) sτ)
  · exact nt.trans_le (min_le_left _ _)
  · exact nx.trans_le (min_le_left _ _)
  · exact monotoneMaterialProfile_of_corner ehalf box (sψ.differentiable (by simp)) mono
      (nt.trans_le (min_le_right _ _)) hx (Eventually.of_forall fun _ => rfl)

end FilletAttachment
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_rounded_frontier_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.Round.exists_corner_box,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.monotoneMaterialProfile_of_corner,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.outside_of_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_rounding_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_corner_rounding_window] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_corner_rounding_window
