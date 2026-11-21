import ExtendibilityPaper.SectionNine.BridgeCapRoundedMaterialSource
import ExtendibilityPaper.SectionNine.BridgeCapRimIsotopyRounding

/-! A rim rounding which folds over the fixed transverse rays.

The reference rounding is carried by a diffeomorphism supported in a small
ball around one of its boundary points in a seam band. Near that point the
diffeomorphism is the half turn of the plane spanned by the axial direction
and the transverse ray through the point, so the image body lies on the far
side of its boundary along that ray.

The image is a disk, agrees with the capped handle off the band, contains
the axis in its interior and passes the derivative test in the corrected
coordinates. It fails the radial derivative test of
`disk_of_boundary_local_rounding` at the chosen boundary point. The radial
test is therefore not invariant under changes of coordinates supported in
the seam bands, and is not a consequence of being a smooth rounding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

namespace RimIsotopy

/-- The rotation of the plane spanned by the axial direction and the unit
transverse vector `v`, with cosine `c` and sine `s`. It is the identity on
the transverse directions orthogonal to `v`. -/
def turn (v : E) (c s : ℝ) (w : P) : P :=
  (w.1*c-(inner ℝ (v) (w.2))*s,w.2+(w.1*s+(inner ℝ (v) (w.2))*(c-1)) • v)

/-- The squared Euclidean length on the product. -/
def size (w : P) : ℝ := w.1^2+‖w.2‖^2

private theorem inner_shift {v : E} (hv : ‖v‖=1) (x : E) (μ : ℝ) :
    (inner ℝ (v) (x+μ • v))=(inner ℝ (v) (x))+μ := by
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  ring

theorem size_turn {v : E} (hv : ‖v‖=1) {c s : ℝ} (h : c^2+s^2=1) (w : P) :
    size (turn v c s w)=size w := by
  rcases w with ⟨a,x⟩
  have expand : ‖x+(a*s+(inner ℝ (v) (x))*(c-1)) • v‖^2=
      ‖x‖^2+2*(a*s+(inner ℝ (v) (x))*(c-1))*(inner ℝ (v) (x))+(a*s+(inner ℝ (v) (x))*(c-1))^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm v x,norm_smul,hv,mul_one,
      Real.norm_eq_abs,sq_abs]
    ring
  change (a*c-(inner ℝ (v) (x))*s)^2+‖x+(a*s+(inner ℝ (v) (x))*(c-1)) • v‖^2=a^2+‖x‖^2
  rw [expand]
  linear_combination (a^2+(inner ℝ (v) (x))^2)*h

theorem turn_turn {v : E} (hv : ‖v‖=1) {c s : ℝ} (h : c^2+s^2=1) (w : P) :
    turn v c (-s) (turn v c s w)=w := by
  rcases w with ⟨a,x⟩
  have sh := inner_shift hv x (a*s+(inner ℝ (v) (x))*(c-1))
  apply Prod.ext
  · change (a*c-(inner ℝ (v) (x))*s)*c-(inner ℝ (v) (x+(a*s+(inner ℝ (v) (x))*(c-1)) • v))*(-s)=a
    rw [sh]
    linear_combination a*h
  · change x+(a*s+(inner ℝ (v) (x))*(c-1)) • v+((a*c-(inner ℝ (v) (x))*s)*(-s)+
      (inner ℝ (v) (x+(a*s+(inner ℝ (v) (x))*(c-1)) • v))*(c-1)) • v=x
    rw [sh,add_assoc,←add_smul]
    have zero : a*s+(inner ℝ (v) (x))*(c-1)+((a*c-(inner ℝ (v) (x))*s)*(-s)+
        ((inner ℝ (v) (x))+(a*s+(inner ℝ (v) (x))*(c-1)))*(c-1))=0 := by
      linear_combination (inner ℝ (v) (x))*h
    rw [zero,zero_smul,add_zero]

/-- Rotation about `q` in the plane of the axis and `v`, by an angle which
is the function `g` of the squared distance from `q`. -/
def twist (v : E) (q : P) (g : ℝ → ℝ) (p : P) : P :=
  q+turn v (Real.cos (g (size (p-q)))) (Real.sin (g (size (p-q)))) (p-q)

theorem twist_twist {v : E} (hv : ‖v‖=1) (q : P) (g : ℝ → ℝ) (p : P) :
    twist v q (fun s => -g s) (twist v q g p)=p := by
  have h : Real.cos (g (size (p-q)))^2+Real.sin (g (size (p-q)))^2=1 :=
    Real.cos_sq_add_sin_sq _
  unfold twist
  rw [add_sub_cancel_left,size_turn hv h,Real.cos_neg,Real.sin_neg,turn_turn hv h,add_sub_cancel]

theorem smooth_twist (v : E) (q : P) {g : ℝ → ℝ} (sg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (twist v q g) := by
  have w : ContDiff ℝ ∞ (fun p : P => p-q) := contDiff_id.sub contDiff_const
  have a : ContDiff ℝ ∞ (fun p : P => (p-q).1) := contDiff_fst.comp w
  have x : ContDiff ℝ ∞ (fun p : P => (p-q).2) := contDiff_snd.comp w
  have n : ContDiff ℝ ∞ (fun p : P => size (p-q)) :=
    (a.pow 2).add ((contDiff_norm_sq ℝ).comp x)
  have c : ContDiff ℝ ∞ (fun p : P => Real.cos (g (size (p-q)))) :=
    Real.contDiff_cos.comp (sg.comp n)
  have s : ContDiff ℝ ∞ (fun p : P => Real.sin (g (size (p-q)))) :=
    Real.contDiff_sin.comp (sg.comp n)
  have l : ContDiff ℝ ∞ (fun p : P => (inner ℝ (v) ((p-q).2))) := contDiff_const.inner ℝ x
  exact contDiff_const.add (((a.mul c).sub (l.mul s)).prodMk
    (x.add (((a.mul s).add (l.mul (c.sub contDiff_const))).smul contDiff_const)))

/-- The twist is a diffeomorphism, with inverse the twist by the opposite
angle. -/
def twistDiffeomorph {v : E} (hv : ‖v‖=1) (q : P) {g : ℝ → ℝ} (sg : ContDiff ℝ ∞ g) :
    P ≃ₘ[ℝ] P where
  toFun := twist v q g
  invFun := twist v q (fun s => -g s)
  left_inv := twist_twist hv q g
  right_inv := fun p => by
    have h := twist_twist hv q (fun s => -g s) p
    simpa only [neg_neg] using h
  contMDiff_toFun := (smooth_twist v q sg).contMDiff
  contMDiff_invFun := (smooth_twist v q sg.neg).contMDiff

/-- Where the angle vanishes the twist is the identity. -/
theorem twist_far (v : E) (q : P) {g : ℝ → ℝ} {p : P} (zero : g (size (p-q))=0) :
    twist v q g p=p := by
  unfold twist
  rw [zero,Real.cos_zero,Real.sin_zero]
  have one : turn v 1 0 (p-q)=p-q := by
    apply Prod.ext
    · change (p-q).1*1-(inner ℝ (v) ((p-q).2))*0=(p-q).1
      ring
    · change (p-q).2+((p-q).1*0+(inner ℝ (v) ((p-q).2))*(1-1)) • v=(p-q).2
      rw [sub_self,mul_zero,mul_zero,add_zero,zero_smul,add_zero]
  rw [one,add_sub_cancel]

/-- Where the angle is a half turn the twist reverses the transverse ray
through its center. -/
theorem twist_flip {v : E} (hv : ‖v‖=1) (r l : ℝ) {g : ℝ → ℝ} (half : g (l^2)=Real.pi) :
    twist v ((3:ℝ),r • v) g ((3:ℝ),(r+l) • v)=((3:ℝ),(r-l) • v) := by
  have diff : (((3:ℝ),(r+l) • v) : P)-((3:ℝ),r • v)=((0:ℝ),l • v) := by
    apply Prod.ext
    · exact sub_self (3:ℝ)
    · change (r+l) • v-r • v=l • v
      rw [add_smul,add_sub_cancel_left]
  have length : size (((0:ℝ),l • v) : P)=l^2 := by
    change (0:ℝ)^2+‖l • v‖^2=l^2
    rw [norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have along : (inner ℝ (v) (l • v))=l := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    ring
  unfold twist
  rw [diff,length,half,Real.cos_pi,Real.sin_pi]
  apply Prod.ext
  · change (3:ℝ)+((0:ℝ)*(-1)-(inner ℝ (v) (l • v))*0)=3
    ring
  · change r • v+(l • v+((0:ℝ)*0+(inner ℝ (v) (l • v))*(-1-1)) • v)=(r-l) • v
    rw [along,←add_smul,←add_smul]
    congr 1
    ring

end RimIsotopy

open RimIsotopy
variable [NeZero m]

/-- A legitimate rounding which fails the radial test. For every band width
there are a body `Ω`, a reference chart `D`, a correction `Θ` supported in
the bands and off the axis, and a point `q` such that: `Ω` is the image of
the closed unit ball under `D` followed by `Θ`; it is compact, agrees with
the capped handle off the bands and has the axis in its interior; it passes
the derivative test in the coordinates corrected by `Θ` at every frontier
point of the bands; and `q` is a frontier point of a band at which no local
defining function of `Ω` has positive transverse radial derivative. -/
theorem exists_folded_rounding {δ : ℝ} (hd : 0<δ) (small : δ≤1/4) :
    ∃ (Ω : Set P) (D : V ≃ₘ[ℝ] P) (Θ : P ≃ₘ[ℝ] P) (q : P),
      (D.trans Θ) '' closedBall 0 1=Ω ∧ IsCompact Ω ∧
      (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) ∧
      (∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω) ∧
      (∀ z : P, abs (|z.1|-3)<2*δ → z∈frontier Ω → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ z ∧ (∀ᶠ y in 𝓝 z, (y∈Ω ↔ φ y≤0)) ∧
        0<fderiv ℝ φ z (fderiv ℝ Θ (Θ.symm z) (0,(Θ.symm z).2))) ∧
      abs (|q.1|-3)<2*δ ∧ q∈frontier Ω ∧
      ¬ ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ y in 𝓝 q, (y∈Ω ↔ φ y≤0)) ∧
        0<fderiv ℝ (fun y => φ (q.1,y)) q.2 q.2 := by
  obtain ⟨D,S,width⟩ := reference_transverse_rounding (m:=m) hd small
  let Ω₀ : Set P := D '' closedBall (0:V) 1
  have compact₀ : IsCompact Ω₀ := S.compact
  obtain ⟨center₀,boundary₀⟩ := boundary_local_of_transverse_seam_rounding Ω₀ S.compact S.defining
    S.smooth S.section_mem S.center S.outward
  rw [width] at center₀ boundary₀
  have outside₀ : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₀ ↔ (t,x)∈handleBody m) :=
    fun t x h => S.outside t x (width.le.trans h)
  let v : E := (RoundBall.boundaryBasepoint m).val
  have hv : ‖v‖=1 := mem_sphere_zero_iff_norm.mp (RoundBall.boundaryBasepoint m).property
  let ray (s : ℝ) : P := ((3:ℝ),s • v)
  have rayC : Continuous ray := continuous_const.prodMk (continuous_id.smul continuous_const)
  let T : Set ℝ := {s | 0 ≤ s ∧ ray s∈Ω₀}
  have closedT : IsClosed T := isClosed_Ici.inter (compact₀.isClosed.preimage rayC)
  have three : abs (|(3:ℝ)|-3)<2*δ := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<3),sub_self,abs_zero]
    linarith
  have zeroIn : ray 0∈interior Ω₀ := by
    change ((3:ℝ),(0:ℝ) • v)∈interior Ω₀
    rw [zero_smul]
    exact center₀ 3 three
  have bdd : BddAbove T := by
    obtain ⟨B,-,hB⟩ := compact₀.isBounded.exists_pos_norm_le
    refine ⟨B,?_⟩
    rintro s ⟨hs,mem⟩
    have h := (norm_snd_le (ray s)).trans (hB _ mem)
    change ‖s • v‖≤B at h
    rwa [norm_smul,Real.norm_of_nonneg hs,hv,mul_one] at h
  let r := sSup T
  have top : r∈T := closedT.csSup_mem ⟨0,le_rfl,interior_subset zeroIn⟩ bdd
  have rpos : 0<r := by
    have near : ∀ᶠ s in 𝓝 (0:ℝ), ray s∈Ω₀ :=
      (rayC.continuousAt.eventually_mem (isOpen_interior.mem_nhds zeroIn)).mono
        fun _ h => interior_subset h
    obtain ⟨s,mem,pos⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)).exists
    exact lt_of_lt_of_le pos (le_csSup bdd ⟨le_of_lt pos,mem⟩)
  have beyond : ∀ s, r<s → ray s∉Ω₀ := fun s hs mem =>
    (not_le.mpr hs) (le_csSup bdd ⟨rpos.le.trans hs.le,mem⟩)
  let ε := min δ r/2
  have hε : 0<ε := half_pos (lt_min hd rpos)
  have εδ : ε≤δ := (half_le_self (lt_min hd rpos).le).trans (min_le_left _ _)
  have εr : ε≤r/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let χ : ContDiffBump (0:ℝ) := ⟨ε^2/2,ε^2,by positivity,by nlinarith [sq_pos_of_pos hε]⟩
  let g (s : ℝ) := Real.pi*χ s
  have sg : ContDiff ℝ ∞ g := contDiff_const.mul χ.contDiff
  let q : P := ray r
  let Θ : P ≃ₘ[ℝ] P := twistDiffeomorph hv q sg
  have far (p : P) (h : ε^2≤ size (p-q)) : Θ p=p := by
    apply twist_far
    have zero : χ (size (p-q))=0 := χ.zero_of_le_dist (by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact h.trans (le_abs_self _))
    change Real.pi*χ (size (p-q))=0
    rw [zero,mul_zero]
  have band (t : ℝ) (x : E) (h : δ≤abs (|t|-3)) : Θ (t,x)=(t,x) := by
    apply far
    have tri : abs (|t|-3)≤|t-3| := by
      have := abs_abs_sub_abs_le_abs_sub t 3
      rwa [abs_of_pos (by norm_num : (0:ℝ)<3)] at this
    have sq : ε^2≤(t-3)^2 := by
      rw [←sq_abs (t-3)]
      exact pow_le_pow_left₀ hε.le (εδ.trans (h.trans tri)) 2
    change ε^2≤(t-3)^2+‖x-r • v‖^2
    linarith [sq_nonneg ‖x-r • v‖]
  have axis : ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x) := by
    refine ⟨r/2,half_pos rpos,fun t x h => far _ ?_⟩
    have rv : ‖r • v‖=r := by rw [norm_smul,Real.norm_of_nonneg rpos.le,hv,mul_one]
    have lower : ε≤‖x-r • v‖ := by
      have tri := norm_sub_norm_le (r • v) x
      rw [rv,norm_sub_rev] at tri
      linarith
    have sq : ε^2≤‖x-r • v‖^2 := pow_le_pow_left₀ hε.le lower 2
    change ε^2≤(t-3)^2+‖x-r • v‖^2
    linarith [sq_nonneg (t-3)]
  have flip (s : ℝ) (h : (s-r)^2≤ε^2/2) : Θ (ray s)=ray (2*r-s) := by
    have one : χ ((s-r)^2)=1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact h)
    have key := twist_flip hv r (s-r) (g:=g) (by
      change Real.pi*χ ((s-r)^2)=Real.pi
      rw [one,mul_one])
    rw [show r+(s-r)=s by ring,show r-(s-r)=2*r-s by ring] at key
    exact key
  have below (s : ℝ) (lo : r-ε/2<s) (hi : s<r) : ray s∉Θ '' Ω₀ := by
    rintro ⟨y,hy,eq⟩
    have h1 : 0<r-s := sub_pos.mpr hi
    have h2 : r-s<ε/2 := by linarith
    have sm : ((2*r-s)-r)^2≤ε^2/2 := by
      nlinarith [mul_self_lt_mul_self h1.le h2,sq_nonneg ε]
    have im := flip (2*r-s) sm
    rw [show 2*r-(2*r-s)=s by ring] at im
    have same : y=ray (2*r-s) := Θ.injective (eq.trans im.symm)
    exact beyond (2*r-s) (by linarith) (same ▸ hy)
  have qIn : q∈Θ '' Ω₀ := by
    have h := flip r (by rw [sub_self,zero_pow (by norm_num : 2≠0)]; positivity)
    rw [show 2*r-r=r by ring] at h
    exact ⟨q,top.2,h⟩
  have leftOut : ∀ᶠ s in 𝓝[<] r, ray s∉Θ '' Ω₀ := by
    filter_upwards [Ioo_mem_nhdsLT (show r-ε/2<r by linarith)] with s hs
    exact below s hs.1 hs.2
  have fr : q∈frontier (Θ '' Ω₀) := by
    refine ⟨subset_closure qIn,fun inside => ?_⟩
    have near : ∀ᶠ s in 𝓝 r, ray s∈Θ '' Ω₀ :=
      ((rayC.continuousAt (x:=r)).eventually_mem (isOpen_interior.mem_nhds inside)).mono
        fun _ h => interior_subset h
    obtain ⟨s,out,mem⟩ := (leftOut.and (near.filter_mono nhdsWithin_le_nhds)).exists
    exact out mem
  have fails : ¬ ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ y in 𝓝 q, (y∈Θ '' Ω₀ ↔ φ y≤0)) ∧
      0<fderiv ℝ (fun y => φ (q.1,y)) q.2 q.2 := by
    rintro ⟨φ,sφ,loc,outward⟩
    change 0<fderiv ℝ (fun y => φ ((3:ℝ),y)) (r • v) (r • v) at outward
    have dφ : DifferentiableAt ℝ φ ((3:ℝ),r • v) := sφ.differentiableAt (by simp)
    have ds : DifferentiableAt ℝ (fun y => φ ((3:ℝ),y)) (r • v) :=
      dφ.comp (r • v) ((differentiableAt_const (3:ℝ)).prodMk differentiableAt_id)
    let a := fderiv ℝ (fun y => φ ((3:ℝ),y)) (r • v) v
    have ha : 0<a := by
      have h := outward
      rw [map_smul,smul_eq_mul] at h
      exact (mul_pos_iff_of_pos_left rpos).mp h
    have dg : HasDerivAt (fun s : ℝ => φ (ray s)) a r := by
      simpa only [Function.comp_def,id_eq,one_smul] using
        (ds.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const v))
    have mem : ∀ᶠ s in 𝓝 r, (ray s∈Θ '' Ω₀ ↔ φ (ray s)≤0) :=
      (rayC.continuousAt (x:=r)).eventually loc
    have base : φ (ray r)≤0 := loc.self_of_nhds.mp qIn
    obtain ⟨left,-⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp dg
    have bad : ∀ᶠ s in 𝓝[<] r, False := by
      filter_upwards [left.eventually (Ioi_mem_nhds ha),mem.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin,leftOut] with s slope iff lt out
      rw [slope_def_field] at slope
      apply out
      rw [iff]
      rcases div_pos_iff.mp slope with h|h
      · exact absurd h.2 (not_lt.mpr (sub_nonpos.mpr (le_of_lt lt)))
      · linarith [h.1]
    obtain ⟨_,h⟩ := bad.exists
    exact h
  have center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior (Θ '' Ω₀) := by
    intro t near
    obtain ⟨η,hη,core⟩ := axis
    have eq : interior (Θ '' Ω₀)=Θ '' interior Ω₀ := (Θ.toHomeomorph.image_interior Ω₀).symm
    rw [eq]
    exact ⟨(t,0),center₀ t near,core t 0 (by rw [norm_zero]; exact hη.le)⟩
  have outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Θ '' Ω₀ ↔ (t,x)∈handleBody m) := by
    intro t x away
    rw [←outside₀ t x away]
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y=(t,x) := Θ.injective (eq.trans (band t x away).symm)
      exact same ▸ hy
    · intro h
      exact ⟨(t,x),h,band t x away⟩
  exact ⟨Θ '' Ω₀,D,Θ,q,image_comp (⇑Θ) (⇑D) (closedBall 0 1),compact₀.image Θ.continuous,band,
    axis,outside,center,corrected_boundary_of_image Θ hd band boundary₀,three,fr,fails⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
