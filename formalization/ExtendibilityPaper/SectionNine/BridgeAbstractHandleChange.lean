import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognitionRim

/-! Contact of a regular body with a regular piece, and the rim test on the
free boundary of the tube alone.

A body which is regular at a boundary point and contains a piece whose
inward directions at that point form an open half space has the same
tangent hyperplane there, with the same outward side. Hence the rest of the
body meets no ray through the point which is transverse to that hyperplane:
it has a cusp. In particular it contains no open cone of directions, so the
closure of the complement of a regular annular piece in a regular source is
not a cornered product near the attaching rim, and a tube given as a
cornered product cannot replace it there.

For a standard handle presentation the pieces are the two round caps. At
every frontier point of the capped body on a cap sphere the radial
derivative of any regular local defining function is therefore positive.
The rim test of `disk_of_rim_transversal` is needed only at frontier points
off the caps, which lie on the free boundary of the tube. At contact points
a local defining function with nonzero derivative suffices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry

section Tangency
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A ray leaving a zero of a local defining function in a direction of
positive derivative leaves the body. -/
theorem ray_leaves_body {Ω : Set X} {p w : X} {φ : X → ℝ} {L : X →L[ℝ] ℝ}
    (dφ : HasFDerivAt φ L p) (zero : φ p=0) (loc : ∀ᶠ q in 𝓝 p, (q∈Ω ↔ φ q≤0)) (pos : 0<L w) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), p+τ • w∉Ω := by
  have line : HasDerivAt (fun τ : ℝ => p+τ • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p
  have base : p+(0:ℝ) • w=p := by rw [zero_smul,add_zero]
  have dφ' : HasFDerivAt φ L (p+(0:ℝ) • w) := by rw [base]; exact dφ
  have dg : HasDerivAt (fun τ : ℝ => φ (p+τ • w)) (L w) 0 := dφ'.comp_hasDerivAt (0:ℝ) line
  have slopePos : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0<slope (fun τ : ℝ => φ (p+τ • w)) 0 τ :=
    ((hasDerivAt_iff_tendsto_slope.mp dg).eventually (lt_mem_nhds pos)).filter_mono
      (nhdsWithin_mono _ (fun τ (hτ : 0<τ) => hτ.ne'))
  have cont : Tendsto (fun τ : ℝ => p+τ • w) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have h := line.continuousAt.tendsto
    rw [base] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [slopePos,self_mem_nhdsWithin,cont.eventually loc] with τ hs hτ hloc
  have τpos : (0:ℝ)<τ := hτ
  rw [slope_def_field,sub_zero,base,zero] at hs
  have gain : 0<φ (p+τ • w)-0 := (div_pos_iff_of_pos_right τpos).mp hs
  intro mem
  have := hloc.mp mem
  linarith

/-- Tangency at a contact point. The body is the nonpositive set of `φ`
near the zero `p`, the derivative `L` of `φ` at `p` is nonzero, and every
direction on the negative side of the functional `B` enters the body. Then
`L` is a positive multiple of `B`. The conclusion is stated on a direction
on the positive side of `B`. -/
theorem outward_of_tangent_subbody {Ω : Set X} {p : X} {φ : X → ℝ} {L B : X →L[ℝ] ℝ}
    (dφ : HasFDerivAt φ L p) (zero : φ p=0) (loc : ∀ᶠ q in 𝓝 p, (q∈Ω ↔ φ q≤0))
    (inward : ∀ w, B w<0 → ∃ᶠ τ in 𝓝[>] (0:ℝ), p+τ • w∈Ω) (regular : L≠0)
    {v : X} (hv : 0<B v) : 0<L v := by
  have nonpos : ∀ w, B w<0 → L w≤0 := by
    intro w hw
    by_contra h
    exact inward w hw (ray_leaves_body dφ zero loc (not_le.mp h))
  have Lv : 0≤L v := by
    have h := nonpos (-v) (by rw [map_neg]; linarith)
    rw [map_neg] at h
    linarith
  have kerLe : ∀ z, B z=0 → L z≤0 := by
    intro z hz
    by_contra h
    have zpos : 0<L z := not_le.mp h
    by_cases c0 : L v=0
    · have h1 := nonpos (z-v) (by rw [map_sub,hz]; linarith)
      rw [map_sub,c0] at h1
      linarith
    · have cpos : 0<L v := lt_of_le_of_ne Lv (Ne.symm c0)
      have τpos : 0<L z/(2*L v) := by positivity
      have h1 := nonpos (z-(L z/(2*L v)) • v) (by
        rw [map_sub,map_smul,hz,smul_eq_mul]
        have := mul_pos τpos hv
        linarith)
      rw [map_sub,map_smul,smul_eq_mul] at h1
      have half : L z/(2*L v)*L v=L z/2 := by field_simp
      linarith
  have ker : ∀ z, B z=0 → L z=0 := by
    intro z hz
    apply le_antisymm (kerLe z hz)
    have h := kerLe (-z) (by rw [map_neg,hz,neg_zero])
    rw [map_neg] at h
    linarith
  have factor : ∀ w, L w=(B w/B v)*L v := by
    intro w
    have h := ker (w-(B w/B v) • v) (by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv.ne',sub_self])
    rw [map_sub,map_smul,smul_eq_mul] at h
    linarith
  rcases Lv.lt_or_eq with h|h
  · exact h
  · exfalso
    apply regular
    ext w
    rw [factor w,←h,mul_zero]
    rfl

/-- The cusp. Under the hypotheses of `outward_of_tangent_subbody`, with a
piece `C` of the body which every direction on the negative side of `B`
enters, the rest of the body meets no ray from `p` which is transverse to
the kernel of `B`. -/
theorem cusp_of_tangent_subbody {Ω C : Set X} {p : X} {φ : X → ℝ} {L B : X →L[ℝ] ℝ}
    (dφ : HasFDerivAt φ L p) (zero : φ p=0) (loc : ∀ᶠ q in 𝓝 p, (q∈Ω ↔ φ q≤0)) (sub : C⊆Ω)
    (inward : ∀ w, B w<0 → ∀ᶠ τ in 𝓝[>] (0:ℝ), p+τ • w∈C) (regular : L≠0)
    {w : X} (hw : B w≠0) : ∀ᶠ τ in 𝓝[>] (0:ℝ), p+τ • w∉Ω \ C := by
  rcases lt_or_gt_of_ne hw with neg|pos
  · filter_upwards [inward w neg] with τ mem out
    exact out.2 mem
  · have out := outward_of_tangent_subbody dφ zero loc
      (fun u hu => ((inward u hu).mono fun τ mem => sub mem).frequently) regular pos
    filter_upwards [ray_leaves_body dφ zero loc out] with τ leave mem
    exact leave mem.1

/-- The rest of the body contains no open cone of directions at a contact
point: every nonempty open set of directions contains one whose ray leaves
it at once. A cornered product has an open cone of inward directions at
each of its corner points, so the rest of the body is not one near `p`. -/
theorem exists_leaving_direction {Ω C : Set X} {p : X} {φ : X → ℝ} {L B : X →L[ℝ] ℝ}
    (dφ : HasFDerivAt φ L p) (zero : φ p=0) (loc : ∀ᶠ q in 𝓝 p, (q∈Ω ↔ φ q≤0)) (sub : C⊆Ω)
    (inward : ∀ w, B w<0 → ∀ᶠ τ in 𝓝[>] (0:ℝ), p+τ • w∈C) (regular : L≠0) (hB : B≠0)
    {U : Set X} (openU : IsOpen U) (ne : U.Nonempty) :
    ∃ w∈U, ∀ᶠ τ in 𝓝[>] (0:ℝ), p+τ • w∉Ω \ C := by
  obtain ⟨w₀,hw₀⟩ := ne
  obtain ⟨v,hv⟩ : ∃ v, B v≠0 := by
    by_contra none
    exact hB (ContinuousLinearMap.ext fun x => by
      rw [not_not.mp (not_exists.mp none x)]; rfl)
  by_cases h0 : B w₀=0
  · have cont : Tendsto (fun δ : ℝ => w₀+δ • v) (𝓝[>] (0:ℝ)) (𝓝 w₀) := by
      have h : Tendsto (fun δ : ℝ => w₀+δ • v) (𝓝 (0:ℝ)) (𝓝 (w₀+(0:ℝ) • v)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul,add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ,mem,pos⟩ := ((cont.eventually (openU.mem_nhds hw₀)).and self_mem_nhdsWithin).exists
    have δpos : (0:ℝ)<δ := pos
    refine ⟨w₀+δ • v,mem,cusp_of_tangent_subbody dφ zero loc sub inward regular ?_⟩
    rw [map_add,map_smul,h0,zero_add,smul_eq_mul]
    exact mul_ne_zero δpos.ne' hv
  · exact ⟨w₀,hw₀,cusp_of_tangent_subbody dφ zero loc sub inward regular h0⟩

end Tangency

variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

/-- The conormal of the round cap with axial center `3 s` at `(t,x)`. -/
def capConormal (s t : ℝ) (x : E) : P →L[ℝ] ℝ :=
  (t-3*s) • ContinuousLinearMap.fst ℝ ℝ E+(innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem capConormal_apply (s t : ℝ) (x : E) (w : P) :
    capConormal s t x w=(t-3*s)*w.1+inner ℝ x w.2 := by
  simp [capConormal]

/-- Every direction on the negative side of the conormal at a point of a
cap sphere enters the round cap. -/
theorem cap_inward {s t : ℝ} {x : E} (sph : (t-3*s)^2+‖x‖^2=1) (w : P)
    (hw : capConormal s t x w<0) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ((((t,x) : P)+τ • w).1-3*s)^2+‖(((t,x) : P)+τ • w).2‖^2≤1 := by
  rw [capConormal_apply] at hw
  have scale : (0:ℝ) < -(2*((t-3*s)*w.1+inner ℝ x w.2))/(w.1^2+‖w.2‖^2+1) :=
    div_pos (by linarith) (by positivity)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds scale)] with τ hτ lt
  have τpos : (0:ℝ)<τ := hτ
  have bound : τ*(w.1^2+‖w.2‖^2+1)< -(2*((t-3*s)*w.1+inner ℝ x w.2)) :=
    (lt_div_iff₀ (by positivity)).mp lt
  have prod := mul_lt_mul_of_pos_left bound τpos
  have norm : ‖x+τ • w.2‖^2=‖x‖^2+2*τ*inner ℝ x w.2+τ^2*‖w.2‖^2 := by
    rw [norm_add_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  change (t+τ*w.1-3*s)^2+‖x+τ • w.2‖^2≤1
  rw [norm]
  nlinarith [sq_nonneg τ]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

namespace StandardHandlePresentation

/-- At a zero of a regular local defining function of the capped body on a
cap sphere and off the axis, the radial derivative is positive. Only the
containment of the two round caps in the capped body is used. -/
theorem cap_contact_outward (A : StandardHandlePresentation f) {t : ℝ} {x : E} (ht : t≠0)
    (sph : (|t|-3)^2+‖x‖^2=1) (hx : x≠0) {φ : P → ℝ} (dφ : DifferentiableAt ℝ φ (t,x))
    (zero : φ (t,x)=0) (loc : ∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0))
    (regular : fderiv ℝ φ (t,x)≠0) : 0<fderiv ℝ (fun y => φ (t,y)) x x := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, (t-3*portSign i)^2=(|t|-3)^2 := by
    rcases lt_or_gt_of_ne ht with neg|pos
    · exact ⟨false,by rw [abs_of_neg neg]; norm_num [portSign]; ring⟩
    · exact ⟨true,by rw [abs_of_pos pos]; norm_num [portSign]⟩
  have sph' : (t-3*portSign i)^2+‖x‖^2=1 := by rw [hi]; exact sph
  have inward : ∀ w : P, capConormal (portSign i) t x w<0 →
      ∃ᶠ τ in 𝓝[>] (0:ℝ), ((t,x) : P)+τ • w∈A.cappedBody := fun w hw =>
    ((cap_inward sph' w hw).mono fun τ mem => Or.inl ⟨i,mem⟩).frequently
  have hv : 0<capConormal (portSign i) t x ((0,x) : P) := by
    rw [capConormal_apply]
    simp only [mul_zero,zero_add,real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr hx
    positivity
  have full := outward_of_tangent_subbody dφ.hasFDerivAt zero loc inward regular hv
  have chain := (dφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
  change 0<fderiv ℝ (φ ∘ fun y => (t,y)) x x
  rw [chain]
  exact full

/-- Disk recognition with the rim test on the free boundary of the tube
alone. At frontier points of the capped body on a cap sphere a local
defining function with nonzero derivative is required and its radial
derivative is derived. The outward radial test is required only at frontier
points off the caps. -/
theorem disk_of_free_rim_transversal [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (regular : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      (|t|-3)^2+‖x‖^2=1 → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ fderiv ℝ φ (t,x)≠0)
    (transverse : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      1<(|t|-3)^2+‖x‖^2 → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody := by
  apply A.disk_of_rim_transversal hε small tubeFull
  intro t x lo hi fr
  rcases lt_trichotomy ((|t|-3)^2+‖x‖^2) 1 with inside|sph|out
  · exact (fr.2 (A.open_caps_subset inside)).elim
  · obtain ⟨φ,smooth,loc,nonzero⟩ := regular t x lo hi fr sph
    have closed : IsClosed A.cappedBody := A.compact_cappedBody.isClosed
    have zero : φ (t,x)=0 := by
      apply le_antisymm (loc.self_of_nhds.mp (closed.frontier_subset fr))
      by_contra neg
      have near : ∀ᶠ q in 𝓝 ((t,x) : P), q∈A.cappedBody := by
        filter_upwards [smooth.continuousAt.eventually (Iio_mem_nhds (not_le.mp neg)),loc]
          with q lt mem
        exact mem.mpr (le_of_lt lt)
      exact fr.2 (mem_interior_iff_mem_nhds.mpr near)
    have ht : t≠0 := by
      intro h
      rw [h,abs_zero] at lo
      linarith
    have hx : x≠0 := by
      intro h
      rw [h,norm_zero] at sph
      nlinarith
    exact ⟨φ,smooth,loc,A.cap_contact_outward ht sph hx (smooth.differentiableAt (by simp)) zero
      loc nonzero⟩
  · exact transverse t x lo hi fr out

/-- The unmarked two-holed disk presentation from the rim test on the free
boundary of the tube alone. -/
theorem puncturedPresentation_of_free_rim_transversal [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (regular : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      (|t|-3)^2+‖x‖^2=1 → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ fderiv ℝ φ (t,x)≠0)
    (transverse : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      1<(|t|-3)^2+‖x‖^2 → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (A.disk_of_free_rim_transversal hε small tubeFull regular transverse)

end StandardHandlePresentation
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.outward_of_tangent_subbody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.cusp_of_tangent_subbody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_leaving_direction,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.cap_contact_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.disk_of_free_rim_transversal,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_free_rim_transversal] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_free_rim_transversal
