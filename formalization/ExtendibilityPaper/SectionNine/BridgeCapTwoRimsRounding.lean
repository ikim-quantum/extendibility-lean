import ExtendibilityPaper.SectionNine.BridgeCapTwoRimsReference

/-! Rounding the capped handle at both rims from its boundary traces.

A body is described only near the two rims. Off a compact subset of the
two rim windows it is the raw capped handle. In every transverse half-plane
and in the window of each rim, the frontier of its slice lies on a regular
embedded arc which continues the raw boundary: the wall of the handle on
one side and the cap sphere on the other. The arc is the final arc of a
smooth isotopy of such arcs whose initial arc has increasing axial
coordinate. When the arc itself has increasing axial coordinate the
isotopy is constant and nothing has to be supplied.

From these traces the body is the image of the closed unit ball under a
diffeomorphism of the ambient spaces. The reference is the explicit disk
of `rounded_handle_disk`. At each rim its arc is joined to the initial arc
by the straight segment, both having increasing axial coordinate, and then
the given isotopy is followed. The two rims are treated at once: in every
half-plane the two reference arcs together form a graph over the axis, so
their union encloses nothing, and no body with one rim rounded and the
other not is needed. No disk, ambient map or intermediate body is assumed
for the given body. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)
local notation "T" => Ambient m × ℝ × ℝ

namespace TwoRims
open RimArc

/-- The boundary trace of a body at one rim. In every transverse half-plane
`path (τ,θ,·)` is a regular embedded arc on `[-2,2]` which is the raw
boundary of the capped handle for `1 < |s| ≤ 2` and stays in the window of
the rim for `|s| ≤ 1`. The initial arc has increasing axial coordinate.
The final arc carries the frontier of the slice of the body in the window
and lies in the slice. -/
structure RimProfile (Ω : Set (ℝ × Ambient m)) (w : ℝ) (i : Bool) where
  path : ℝ × Ambient m × ℝ → ℝ × ℝ
  smooth : ContDiff ℝ ∞ path
  embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : Ambient m, ‖θ‖=1 →
    InjOn (fun s => path (τ,θ,s)) (Icc (-2) 2)
  regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : Ambient m, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2,
    velocity path (τ,θ,s)≠0
  collar : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : Ambient m, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, 1 < |s| →
    path (τ,θ,s)=rawArc w i s
  window : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : Ambient m, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1, path (τ,θ,s)∈box w i
  graph : ∀ θ : Ambient m, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, 0<(velocity path (0,θ,s)).1
  covers : ∀ θ : Ambient m, ‖θ‖=1 → ∀ q∈box w i, q∈frontier (slice Ω θ) →
    ∃ s∈Icc (-2:ℝ) 2, path (1,θ,s)=q
  inside : ∀ θ : Ambient m, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, path (1,θ,s)∈slice Ω θ

/-- The boundary traces of a body at the two rims, and the raw capped
handle off a compact subset of the two windows. -/
structure TwoRimRounding (Ω : Set (ℝ × Ambient m)) (w : ℝ) where
  profile : ∀ i, RimProfile Ω w i
  core : Set (Ambient m × ℝ × ℝ)
  compact : IsCompact core
  inWindow : core⊆window w false ∪ window w true
  raw : ∀ θ : Ambient m, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉core →
    ((q.1,q.2 • θ)∈Ω ↔ (q.1,q.2 • θ)∈handleBody m)

theorem velocity_const {β : E × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ β) (τ : ℝ) (θ : E) (s : ℝ) :
    velocity (fun q : ℝ × E × ℝ => β q.2) (τ,θ,s)=fderiv ℝ β (θ,s) (0,1) := by
  have inner : HasDerivAt (fun r : ℝ => ((θ,r) : E × ℝ)) (0,1) s :=
    (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
  have d := (smooth.differentiable (by simp) (θ,s)).hasFDerivAt.comp_hasDerivAt s inner
  exact (hasDerivAt_arc (smooth.comp contDiff_snd) τ θ s).unique d

/-- The boundary trace at a rim given by a single arc family with
increasing axial coordinate. No isotopy is supplied. -/
def RimProfile.ofGraph {Ω : Set P} {w : ℝ} {i : Bool} (β : E × ℝ → ℝ × ℝ)
    (smooth : ContDiff ℝ ∞ β)
    (graph : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, 0<(fderiv ℝ β (θ,s) (0,1)).1)
    (collar : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, 1 < |s| → β (θ,s)=rawArc w i s)
    (window : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1, β (θ,s)∈box w i)
    (covers : ∀ θ : E, ‖θ‖=1 → ∀ q∈box w i, q∈frontier (slice Ω θ) →
      ∃ s∈Icc (-2:ℝ) 2, β (θ,s)=q)
    (inside : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, β (θ,s)∈slice Ω θ) : RimProfile Ω w i where
  path := fun q => β q.2
  smooth := smooth.comp contDiff_snd
  embedded := by
    intro τ _ θ hθ
    have inner (s : ℝ) : HasDerivAt (fun r : ℝ => ((θ,r) : E × ℝ)) (0,1) s :=
      (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
    have d (s : ℝ) : HasDerivAt (fun r : ℝ => (β (θ,r)).1) (fderiv ℝ β (θ,s) (0,1)).1 s := by
      have base : HasDerivAt (fun r : ℝ => β (θ,r)) (fderiv ℝ β (θ,s) (0,1)) s :=
        (smooth.differentiable (by simp) (θ,s)).hasFDerivAt.comp_hasDerivAt s (inner s)
      have first := (hasFDerivAt_fst (𝕜:=ℝ) (p:=β (θ,s))).comp_hasDerivAt s base
      exact first
    have mono : StrictMonoOn (fun r : ℝ => (β (θ,r)).1) (Icc (-2) 2) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact (continuous_fst.comp (smooth.continuous.comp
          (continuous_const.prodMk continuous_id))).continuousOn
      · intro s hs
        rw [(d s).deriv]
        exact graph θ hθ s (interior_subset hs)
    intro s hs s' hs' eq
    exact mono.injOn hs hs' (congrArg Prod.fst eq)
  regular := by
    intro τ _ θ hθ s hs zero
    have pos := graph θ hθ s hs
    rw [←velocity_const smooth τ θ s,zero] at pos
    exact lt_irrefl (0:ℝ) pos
  collar := fun _ _ θ hθ s hs far => collar θ hθ s hs far
  window := fun _ _ θ hθ s hs => window θ hθ s hs
  graph := by
    intro θ hθ s hs
    rw [velocity_const smooth 0 θ s]
    exact graph θ hθ s hs
  covers := covers
  inside := inside

/-- The final arc of a boundary trace stays over the axial interval of its
rim. -/
theorem RimProfile.axial_range {Ω : Set P} {w : ℝ} (hw : 0<w) {i : Bool} (R : RimProfile Ω w i)
    {θ : E} (hθ : ‖θ‖=1) {s : ℝ} (hs : s∈Icc (-2:ℝ) 2) :
    (R.path (1,θ,s)).1∈Icc (3*rimSign i-2*w) (3*rimSign i+2*w) := by
  have oneIn : (1:ℝ)∈Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  by_cases mid : |s|≤1
  · obtain ⟨⟨l,u⟩,-⟩ := R.window 1 oneIn θ hθ s (abs_le.mp mid)
    exact ⟨l.le,u.le⟩
  · rw [R.collar 1 oneIn θ hθ s hs (not_le.mp mid)]
    change 3*rimSign i+w*s∈Icc (3*rimSign i-2*w) (3*rimSign i+2*w)
    exact ⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩

/-- A point over the axial interval of one rim is not in the window of the
other. -/
theorem not_window_other {w : ℝ} (small : w≤1/8) {i : Bool} {a : ℝ}
    (ha : a∈Icc (3*rimSign i-2*w) (3*rimSign i+2*w)) (θ : E) (ρ : ℝ) :
    ((θ,a,ρ) : T)∉window w (!i) := by
  rintro ⟨⟨l,u⟩,-⟩
  obtain ⟨la,ua⟩ := ha
  have l' : 3*rimSign (!i)-2*w<a := l
  have u' : a<3*rimSign (!i)+2*w := u
  cases i
  · rw [rimSign_false] at la ua
    rw [Bool.not_false,rimSign_true] at l' u'
    linarith
  · rw [rimSign_true] at la ua
    rw [Bool.not_true,rimSign_false] at l' u'
    linarith

variable [NeZero m]

/-- The carrier at one rim. A plane-preserving diffeomorphism supported in
a compact subset of the window of the rim carries the arc of the reference
body to the final arc of the boundary trace, in every transverse
half-plane. -/
theorem rim_carrier {w : ℝ} (hw : 0<w) (small : w≤1/8) (A : Reference m w) {Ω : Set P}
    {i : Bool} (R : RimProfile Ω w i) :
    ∃ (D : T ≃ₘ[ℝ] T) (K : Set T), IsCompact K ∧ K⊆window w i ∧ (∀ x, x∉K → D x=x) ∧
      (∀ x, (D x).1=x.1) ∧
      ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-2:ℝ) 2, D (θ,refArc A.g w i (θ,s))=(θ,R.path (1,θ,s)) := by
  have unit {θ : E} (hθ : θ∈sphere (0:E) 1) : ‖θ‖=1 := mem_sphere_zero_iff_norm.mp hθ
  have two : (1:ℝ)≤2 := by norm_num
  have zeroIn : (0:ℝ)∈Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hθ₀ : ‖(EuclideanSpace.single (0 : Fin m) (1:ℝ) : E)‖=1 := by simp
  let ζ : E × ℝ → ℝ × ℝ := fun y => R.path (0,y)
  have sζ : ContDiff ℝ ∞ ζ := R.smooth.comp (contDiff_const.prodMk contDiff_id)
  have dζ (θ : E) (s : ℝ) : fderiv ℝ ζ (θ,s) (0,1)=velocity R.path (0,θ,s) := by
    have h := (R.smooth.differentiable (by simp) (0,θ,s)).hasFDerivAt.comp ((θ,s) : E × ℝ)
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) ((θ,s) : E × ℝ))
    have eq : fderiv ℝ ζ (θ,s)=
        (fderiv ℝ R.path (0,θ,s)).comp (ContinuousLinearMap.inr ℝ ℝ (E × ℝ)) := h.fderiv
    rw [eq]
    rfl
  obtain ⟨D₁,K₁,c₁,s₁,o₁,f₁,carry₁⟩ := arc_extension_of_common_direction
    (A.smooth_refArc hw small i) sζ (isCompact_sphere (0:E) 1) two
    (fun θ hθ => ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,fun s hs => ⟨by
      change 0<(fderiv ℝ (refArc A.g w i) (θ,s) (0,1)).1
      rw [A.refArc_speed hw small i θ hs]
      exact hw,by
      change 0<(fderiv ℝ ζ (θ,s) (0,1)).1
      rw [dζ]
      exact R.graph θ (unit hθ) s hs⟩⟩)
    (fun θ hθ s hs far => (A.refArc_collar hw small hθ₀ i θ hs far.le).trans
      (R.collar 0 zeroIn θ (unit hθ) s hs far).symm)
    (isOpen_window w i)
    (fun τ hτ θ hθ s hs => (convex_box w i) (A.refArc_box hw small i θ hs)
      (R.window 0 zeroIn θ (unit hθ) s hs) (sub_nonneg.mpr hτ.2) hτ.1 (by ring))
  obtain ⟨D₂,K₂,c₂,s₂,o₂,f₂,carry₂⟩ := arc_isotopy_extension R.smooth
    (isCompact_sphere (0:E) 1) two (fun τ hτ θ hθ => R.embedded τ hτ θ (unit hθ))
    (fun τ hτ θ hθ => R.regular τ hτ θ (unit hθ))
    (fun τ hτ θ hθ s hs far => (R.collar τ hτ θ (unit hθ) s hs far).trans
      (R.collar 0 zeroIn θ (unit hθ) s hs far).symm)
    (isOpen_window w i) (fun τ hτ θ hθ s hs => R.window τ hτ θ (unit hθ) s hs)
  refine ⟨D₁.trans D₂,K₁ ∪ K₂,c₁.union c₂,union_subset s₁ s₂,fun x hx => ?_,fun x => ?_,
    fun θ hθ s hs => ?_⟩
  · change D₂ (D₁ x)=x
    rw [o₁ x fun h => hx (Or.inl h),o₂ x fun h => hx (Or.inr h)]
  · change (D₂ (D₁ x)).1=x.1
    rw [f₂,f₁]
  · have hC : θ∈sphere (0:E) 1 := mem_sphere_zero_iff_norm.mpr hθ
    change D₂ (D₁ (θ,refArc A.g w i (θ,s)))=_
    rw [carry₁ θ hC s hs]
    exact carry₂ θ hC s hs

/-- A body with boundary traces at the two rims is the capped handle away
from the rims. -/
theorem TwoRimRounding.outside {w : ℝ} (small : w≤1/8) {Ω : Set P} (R : TwoRimRounding Ω w)
    (t : ℝ) (x : E) (far : 2*w≤abs (|t|-3)) : ((t,x)∈Ω ↔ (t,x)∈handleBody m) := by
  have away (θ : E) (ρ : ℝ) : ((θ,t,ρ) : T)∉R.core := by
    intro mem
    rcases R.inWindow mem with h|h
    · exact (not_lt.mpr far) (window_band small false h)
    · exact (not_lt.mpr far) (window_band small true h)
  by_cases zero : x=0
  · subst zero
    have hθ₀ : ‖(EuclideanSpace.single (0 : Fin m) (1:ℝ) : E)‖=1 := by simp
    have h := R.raw _ hθ₀ (t,0) le_rfl (away _ 0)
    rwa [zero_smul] at h
  · have h := R.raw (dir x) (norm_dir zero) (t,‖x‖) (norm_nonneg x) (away _ _)
    rwa [norm_smul_dir] at h

/-- Disk recognition from the boundary traces at the two rims. The body is
the image of the closed unit ball under the reference chart of
`rounded_handle_disk` followed by a diffeomorphism which is the identity
away from the two rim heights and near the axis. -/
theorem two_rim_disk {w : ℝ} (hw : 0<w) (small : w≤1/8) {Ω : Set P} (R : TwoRimRounding Ω w) :
    ∃ (D : V ≃ₘ[ℝ] P) (Θ : P ≃ₘ[ℝ] P), (D.trans Θ) '' closedBall 0 1=Ω ∧
      (∀ (t : ℝ) (y : E), (|t|≤3-w ∨ 3+w≤|t|) →
        ((t,y)∈D '' closedBall 0 1 ↔ (t,y)∈handleBody m)) ∧
      (∀ (t : ℝ) (x : E), 2*w≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      ∃ η : ℝ, 0<η ∧ ∀ (t : ℝ) (x : E), ‖x‖≤η → Θ (t,x)=(t,x) := by
  obtain ⟨D,A,body⟩ := exists_reference (m:=m) hw small
  obtain ⟨Df,Kf,cf,sf,of,ff,carryf⟩ := rim_carrier hw small A (R.profile false)
  obtain ⟨Dt,Kt,ct,st,ot,ft,carryt⟩ := rim_carrier hw small A (R.profile true)
  have nontrivial : Nontrivial E := by
    refine ⟨⟨EuclideanSpace.single (0 : Fin m) (1:ℝ),0,fun h => ?_⟩⟩
    have norm := congrArg (fun v : E => ‖v‖) h
    simp at norm
  have positive : ∀ q∈window (m:=m) w false ∪ window w true, 0<q.2.2 := by
    rintro q (⟨-,⟨l,-⟩⟩|⟨-,⟨l,-⟩⟩)
    · have l' : (1/4:ℝ)<q.2.2 := l
      linarith
    · have l' : (1/4:ℝ)<q.2.2 := l
      linarith
  have carry (θ : E) (hθ : ‖θ‖=1) :
      (fun q : ℝ × ℝ => ((Df.trans Dt) (θ,q)).2) ''
        ((fun s => refArc A.g w false (θ,s)) '' Icc (-2:ℝ) 2 ∪
          (fun s => refArc A.g w true (θ,s)) '' Icc (-2:ℝ) 2)=
      (fun s => (R.profile false).path (1,θ,s)) '' Icc (-2:ℝ) 2 ∪
        (fun s => (R.profile true).path (1,θ,s)) '' Icc (-2:ℝ) 2 := by
    have low (s : ℝ) (hs : s∈Icc (-2:ℝ) 2) :
        ((Df.trans Dt) (θ,refArc A.g w false (θ,s))).2=(R.profile false).path (1,θ,s) := by
      change (Dt (Df (θ,refArc A.g w false (θ,s)))).2=_
      rw [carryf θ hθ s hs,ot _ fun h => not_window_other small
        ((R.profile false).axial_range hw hθ hs) θ _ (st h)]
    have high (s : ℝ) (hs : s∈Icc (-2:ℝ) 2) :
        ((Df.trans Dt) (θ,refArc A.g w true (θ,s))).2=(R.profile true).path (1,θ,s) := by
      have range : (refArc A.g w true (θ,s)).1∈Icc (3*rimSign true-2*w) (3*rimSign true+2*w) := by
        change axial w true s∈Icc (3*rimSign true-2*w) (3*rimSign true+2*w)
        rw [axial_eq w true (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩ : |s|≤5/2)]
        exact ⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩
      change (Dt (Df (θ,refArc A.g w true (θ,s)))).2=_
      rw [of _ fun h => not_window_other small range θ _ (sf h),carryt θ hθ s hs]
    apply Subset.antisymm
    · rintro _ ⟨_,(⟨s,hs,rfl⟩|⟨s,hs,rfl⟩),rfl⟩
      · exact Or.inl ⟨s,hs,(low s hs).symm⟩
      · exact Or.inr ⟨s,hs,(high s hs).symm⟩
    · rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
      · exact ⟨_,Or.inl ⟨s,hs,rfl⟩,low s hs⟩
      · exact ⟨_,Or.inr ⟨s,hs,rfl⟩,high s hs⟩
  obtain ⟨Θ,image,axis,fixed⟩ := rounding_correction_of_carrier (Df.trans Dt)
    (K:=Kf ∪ Kt) (N:=window w false ∪ window w true)
    (F:=R.core ∪ (core₀ w false ∪ core₀ w true)) (Ω₀:=A.body) (Ω₁:=Ω) (cf.union ct)
    (union_subset (sf.trans subset_union_left) (st.trans subset_union_right))
    (fun x hx => by
      change Dt (Df x)=x
      rw [of x fun h => hx (Or.inl h),ot x fun h => hx (Or.inr h)])
    (fun x => by
      change (Dt (Df x)).1=x.1
      rw [ft,ff])
    positive (R.compact.union ((isCompact_core₀ w false).union (isCompact_core₀ w true)))
    (union_subset R.inWindow (union_subset ((core₀_subset hw false).trans subset_union_left)
      ((core₀_subset hw true).trans subset_union_right)))
    (fun θ hθ q hq out => (R.raw θ hθ q hq fun h => out (Or.inl h)).trans
      (A.body_raw hw small hθ q hq fun i hi => out (Or.inr (by
        cases i
        · exact Or.inl hi
        · exact Or.inr hi))).symm)
    carry
    (fun θ hθ q hq fr => by
      rcases hq with h|h
      · obtain ⟨s,hs,eq⟩ := A.coverage hw hθ false h fr
        exact Or.inl ⟨s,hs,eq⟩
      · obtain ⟨s,hs,eq⟩ := A.coverage hw hθ true h fr
        exact Or.inr ⟨s,hs,eq⟩)
    (fun θ hθ q hq fr => by
      rcases hq with h|h
      · obtain ⟨s,hs,eq⟩ := (R.profile false).covers θ hθ q h fr
        exact Or.inl ⟨s,hs,eq⟩
      · obtain ⟨s,hs,eq⟩ := (R.profile true).covers θ hθ q h fr
        exact Or.inr ⟨s,hs,eq⟩)
    (fun θ hθ => by
      rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
      · exact A.refArc_mem hw small hθ false s
      · exact A.refArc_mem hw small hθ true s)
    (fun θ hθ => by
      rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
      · exact (R.profile false).inside θ hθ s hs
      · exact (R.profile true).inside θ hθ s hs)
    (fun θ hθ q hq => by
      apply escape_of_injOn_fst _ q hq
      have form : ∀ p∈(fun s => refArc A.g w false (θ,s)) '' Icc (-2:ℝ) 2 ∪
          (fun s => refArc A.g w true (θ,s)) '' Icc (-2:ℝ) 2,
          p.2=Real.sqrt (refSq A.g p.1) := by
        rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩) <;> rfl
      intro p hp p' hp' eq
      have first : p.1=p'.1 := eq
      exact Prod.ext first (by rw [form p hp,form p' hp',first]))
  obtain ⟨η,hη,core⟩ := axis
  refine ⟨D,Θ,?_,fun t y h => by rw [body]; exact A.raw t y h,fun t x far => ?_,η,hη,core⟩
  · have step : (D.trans Θ) '' closedBall 0 1=Θ '' (D '' closedBall 0 1) :=
      image_comp (⇑Θ) (⇑D) (closedBall 0 1)
    rw [step,body,image]
  · by_cases zero : x=0
    · subst zero
      exact core t 0 (by rw [norm_zero]; exact hη.le)
    · refine fixed t x zero fun mem => ?_
      rcases mem with h|h
      · exact (not_lt.mpr far) (window_band small false (sf h))
      · exact (not_lt.mpr far) (window_band small true (st h))

end TwoRims
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
