import ExtendibilityPaper.SectionNine.BridgeCapMonotoneMaterialRounding

/-! Disk recognition from the actual boundary in local charts.

The body is compact, agrees with the capped handle away from the two seam
bands, and contains the axis in its interior at every band height. At each
point of its actual frontier in an open seam band it is, as a germ, the
nonpositive set of a smooth function whose physical transverse radial
derivative at that point is positive. No function on a whole band, no
radial graph, and no uniqueness of crossings is supplied.

Each fixed-height ray then leaves the body exactly once. The radius is the
supremum of the ray parameters in the body. A gap below the supremum would
end at a frontier point entered from outside, which the local sign rules
out, and the same sign makes the frontier point on a ray unique. The local
implicit function at the frontier point stays on the frontier, so it is the
radius, which is therefore smooth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- The fixed-height derivative is the full derivative on the transverse
factor. -/
private theorem section_fderiv {φ : P → ℝ} {t : ℝ} {x : E}
    (dφ : DifferentiableAt ℝ φ (t,x)) (w : E) :
    fderiv ℝ (fun y => φ (t,y)) x w=fderiv ℝ φ (t,x) (0,w) := by
  have h := (dφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
  change fderiv ℝ (φ ∘ fun y => (t,y)) x w=_
  rw [h]
  rfl

/-- Fixed-height rays are continuous. -/
private theorem ray_continuous (t : ℝ) (v : E) : Continuous (fun s : ℝ => ((t,s • v) : P)) :=
  continuous_const.prodMk
    (contDiff_id.smul contDiff_const : ContDiff ℝ 0 (fun s : ℝ => s • v)).continuous

/-- A local defining function vanishes at a frontier point. -/
private theorem defining_zero {Ω : Set P} {p : P} {φ : P → ℝ} (closed : IsClosed Ω)
    (hp : p∈frontier Ω) (cont : ContinuousAt φ p) (loc : ∀ᶠ q in 𝓝 p, (q∈Ω ↔ φ q≤0)) :
    φ p=0 := by
  apply le_antisymm (loc.self_of_nhds.mp (closed.frontier_subset hp))
  by_contra neg
  have inside : ∀ᶠ q in 𝓝 p, q∈Ω := by
    filter_upwards [cont.eventually (Iio_mem_nhds (not_le.mp neg)),loc] with q lt mem
    exact mem.mpr (le_of_lt lt)
  exact hp.2 (mem_interior_iff_mem_nhds.mpr inside)

/-- At a zero with positive radial derivative the fixed-height ray passes
from the body to its complement. -/
private theorem ray_crossing {Ω : Set P} {φ : P → ℝ} {t : ℝ} {v : E} {r : ℝ} (hr : 0<r)
    (dφ : DifferentiableAt ℝ φ (t,r • v)) (zero : φ (t,r • v)=0)
    (loc : ∀ᶠ q in 𝓝 (t,r • v), (q∈Ω ↔ φ q≤0))
    (outward : 0<fderiv ℝ (fun y => φ (t,y)) (r • v) (r • v)) :
    (∀ᶠ s in 𝓝[<] r, (t,s • v)∈Ω) ∧ ∀ᶠ s in 𝓝[>] r, (t,s • v)∉Ω := by
  let g (s : ℝ) := φ (t,s • v)
  let a := fderiv ℝ (fun y => φ (t,y)) (r • v) v
  have ha : 0<a := by
    have h := outward
    rw [map_smul,smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left hr).mp h
  have ds : DifferentiableAt ℝ (fun y => φ (t,y)) (r • v) :=
    dφ.comp (r • v) ((differentiableAt_const t).prodMk differentiableAt_id)
  have dg : HasDerivAt g a r := by
    simpa only [Function.comp_def,id_eq,one_smul] using
      (ds.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const v))
  have ray : ContinuousAt (fun s : ℝ => ((t,s • v) : P)) r :=
    (ray_continuous t v).continuousAt
  have mem : ∀ᶠ s in 𝓝 r, ((t,s • v)∈Ω ↔ g s≤0) := ray.eventually loc
  have gr : g r=0 := zero
  obtain ⟨left,right⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp dg
  constructor
  · filter_upwards [left.eventually (Ioi_mem_nhds ha),mem.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s slope iff lt
    rw [slope_def_field,gr,sub_zero] at slope
    rw [iff]
    rcases div_pos_iff.mp slope with h|h
    · exact absurd h.2 (not_lt.mpr (sub_nonpos.mpr (le_of_lt lt)))
    · exact h.1.le
  · filter_upwards [right.eventually (Ioi_mem_nhds ha),mem.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s slope iff lt
    rw [slope_def_field,gr,sub_zero] at slope
    rw [iff]
    exact not_le.mpr ((div_pos_iff_of_pos_right (sub_pos.mpr lt)).mp slope)

/-- The radial profile of a compact body over an open set of heights. The
axis is interior, and at each frontier point the body has a local defining
function with positive radial derivative there. Every fixed-height ray then
meets the body in an initial segment whose length is positive and smooth. -/
private theorem boundary_radius (Ω : Set P) (compact : IsCompact Ω) {I : Set ℝ}
    (openI : IsOpen I) (center : ∀ t∈I, (t,(0:E))∈interior Ω)
    (boundary : ∀ t x, t∈I → (t,x)∈frontier Ω → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
      (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∃ G : P → ℝ, (∀ p : P, p.1∈I → p.2≠0 → ContDiffAt ℝ ∞ G p) ∧
      (∀ p : P, p.1∈I → p.2≠0 → 0<G p) ∧
      ∀ (p : P) (r : ℝ), p.1∈I → p.2≠0 → 0≤r → ((p.1,r • p.2)∈Ω ↔ r≤G p) := by
  classical
  have closed : IsClosed Ω := compact.isClosed
  let S (p : P) : Set ℝ := {r | 0≤r ∧ (p.1,r • p.2)∈Ω}
  let G (p : P) := sSup (S p)
  have ray (p : P) : Continuous (fun s : ℝ => ((p.1,s • p.2) : P)) := ray_continuous p.1 p.2
  have closedS (p : P) : IsClosed (S p) :=
    (isClosed_Ici (a:=(0:ℝ))).inter (closed.preimage (ray p))
  have bdd {p : P} (v : p.2≠0) : BddAbove (S p) := by
    obtain ⟨B,-,hB⟩ := compact.isBounded.exists_pos_norm_le
    refine ⟨B/‖p.2‖,?_⟩
    rintro r ⟨hr,mem⟩
    have h := (norm_snd_le ((p.1,r • p.2) : P)).trans (hB _ mem)
    rw [norm_smul,Real.norm_of_nonneg hr] at h
    exact (le_div_iff₀ (norm_pos_iff.mpr v)).mpr h
  have zeroS {p : P} (hp : p.1∈I) : (0:ℝ)∈S p :=
    ⟨le_rfl,by rw [zero_smul]; exact interior_subset (center _ hp)⟩
  have top {p : P} (hp : p.1∈I) (v : p.2≠0) : G p∈S p :=
    (closedS p).csSup_mem ⟨0,zeroS hp⟩ (bdd v)
  have positive {p : P} (hp : p.1∈I) (v : p.2≠0) : 0<G p := by
    have near : ∀ᶠ s in 𝓝 (0:ℝ), (p.1,s • p.2)∈Ω := by
      have at0 : ContinuousAt (fun s : ℝ => ((p.1,s • p.2) : P)) 0 := (ray p).continuousAt
      have inside : interior Ω∈𝓝 ((p.1,(0:ℝ) • p.2) : P) := by
        rw [zero_smul]; exact isOpen_interior.mem_nhds (center _ hp)
      exact (at0.eventually_mem inside).mono (fun _ h => interior_subset h)
    obtain ⟨s,mem,pos⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)).exists
    exact lt_of_lt_of_le pos (le_csSup (bdd v) ⟨le_of_lt pos,mem⟩)
  have front {p : P} {r : ℝ} (mem : (p.1,r • p.2)∈Ω)
      (out : ∃ᶠ s in 𝓝 r, (p.1,s • p.2)∉Ω) : (p.1,r • p.2)∈frontier Ω := by
    refine ⟨subset_closure mem,fun inside => out ?_⟩
    exact ((ray p).continuousAt.eventually_mem (isOpen_interior.mem_nhds inside)).mono
      (fun _ h => not_not.mpr (interior_subset h))
  have cross {p : P} (hp : p.1∈I) {r : ℝ} (hr : 0<r) (fr : (p.1,r • p.2)∈frontier Ω) :
      (∀ᶠ s in 𝓝[<] r, (p.1,s • p.2)∈Ω) ∧ ∀ᶠ s in 𝓝[>] r, (p.1,s • p.2)∉Ω := by
    obtain ⟨φ,smooth,loc,outward⟩ := boundary _ _ hp fr
    exact ray_crossing hr (smooth.differentiableAt (by simp))
      (defining_zero closed fr smooth.continuousAt loc) loc outward
  have below {p : P} (hp : p.1∈I) (v : p.2≠0) {r : ℝ} (hr : 0≤r) (le : r≤G p) : r∈S p := by
    by_contra out
    let T := S p ∩ Ici r
    have closedT : IsClosed T := (closedS p).inter isClosed_Ici
    have bddT : BddBelow T := ⟨r,fun s hs => hs.2⟩
    have memT : sInf T∈T := closedT.csInf_mem ⟨G p,top hp v,le⟩ bddT
    have lt : r<sInf T := lt_of_le_of_ne memT.2 (fun eq => out (by rw [eq]; exact memT.1))
    have gap : ∀ s∈Ioo r (sInf T), (p.1,s • p.2)∉Ω := fun s hs mem =>
      (not_le.mpr hs.2) (csInf_le bddT ⟨⟨hr.trans hs.1.le,mem⟩,hs.1.le⟩)
    have fr : (p.1,sInf T • p.2)∈frontier Ω := front memT.1.2
      (((eventually_of_mem (Ioo_mem_nhdsLT lt) gap).frequently).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s,inside,hs⟩ := ((cross hp (hr.trans_lt lt) fr).1.and (Ioo_mem_nhdsLT lt)).exists
    exact gap s hs inside
  have edge {p : P} (hp : p.1∈I) (v : p.2≠0) : (p.1,G p • p.2)∈frontier Ω := by
    apply front (top hp v).2
    have beyond : ∀ s∈Ioi (G p), (p.1,s • p.2)∉Ω := fun s hs mem =>
      (not_le.mpr hs) (le_csSup (bdd v) ⟨(positive hp v).le.trans (le_of_lt hs),mem⟩)
    exact ((eventually_of_mem self_mem_nhdsWithin beyond).frequently).filter_mono
      nhdsWithin_le_nhds
  have unique {p : P} (hp : p.1∈I) (v : p.2≠0) {r : ℝ} (hr : 0<r)
      (fr : (p.1,r • p.2)∈frontier Ω) : r=G p := by
    have le : r≤G p := le_csSup (bdd v) ⟨hr.le,closed.frontier_subset fr⟩
    by_contra ne
    obtain ⟨s,outside,hs⟩ := ((cross hp hr fr).2.and
      (Ioo_mem_nhdsGT (lt_of_le_of_ne le ne))).exists
    exact outside (below hp v (hr.le.trans hs.1.le) hs.2.le).2
  have sG (p : P) (hp : p.1∈I) (v : p.2≠0) : ContDiffAt ℝ ∞ G p := by
    let r := G p
    have rpos : 0<r := positive hp v
    have fr : (p.1,r • p.2)∈frontier Ω := edge hp v
    obtain ⟨φ,smooth,loc,outward⟩ := boundary _ _ hp fr
    have dφ : DifferentiableAt ℝ φ (p.1,r • p.2) := smooth.differentiableAt (by simp)
    have zero : φ (p.1,r • p.2)=0 := defining_zero closed fr smooth.continuousAt loc
    let F (z : P × ℝ) := φ (z.1.1,z.2 • z.1.2)
    let z : P × ℝ := (p,r)
    have hF : ContDiffAt ℝ ∞ F z := smooth.comp z
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.smul contDiffAt_fst.snd))
    let L := fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ P ℝ
    let a := fderiv ℝ (fun y => φ (p.1,y)) (r • p.2) p.2
    have ha : 0<a := by
      have hh := outward
      rw [map_smul,smul_eq_mul] at hh
      exact (mul_pos_iff_of_pos_left rpos).mp hh
    have dsec : DifferentiableAt ℝ (fun y => φ (p.1,y)) (r • p.2) :=
      dφ.comp (r • p.2) ((differentiableAt_const p.1).prodMk differentiableAt_id)
    have d₁ : HasFDerivAt (fun s : ℝ => F (p,s)) L r :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp r (hasFDerivAt_prodMk_right (𝕜:=ℝ) p r)
    have d₂ : HasDerivAt (fun s : ℝ => F (p,s)) a r := by
      simpa only [Function.comp_def,id_eq,one_smul] using
        (dsec.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const p.2))
    have hL : L = a • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simpa using d₁.hasDerivAt.unique d₂
    have inv : L.IsInvertible := by
      apply ContinuousLinearMap.IsInvertible.of_inverse (g:=a⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      · ext; simp [hL,smul_smul,ha.ne']
      · ext; simp [hL,smul_smul,ha.ne']
    let ψ := hF.implicitFunction (by simp) inv
    have psi : ContDiffAt ℝ ∞ ψ p := hF.contDiffAt_implicitFunction (by simp) inv
    have base : ψ p=r := hF.implicitFunction_apply_self (by simp) inv
    have nb : ∀ᶠ q in 𝓝 p, 0<ψ q :=
      psi.continuousAt.eventually (Ioi_mem_nhds (by rw [base]; exact rpos))
    have tend : Tendsto (fun q : P => ((q.1,ψ q • q.2) : P)) (𝓝 p) (𝓝 (p.1,r • p.2)) := by
      have h : ContinuousAt (fun q : P => ((q.1,ψ q • q.2) : P)) p :=
        continuousAt_fst.prodMk (psi.smul contDiffAt_snd).continuousAt
      have h' : Tendsto (fun q : P => ((q.1,ψ q • q.2) : P)) (𝓝 p) (𝓝 (p.1,ψ p • p.2)) := h
      rwa [base] at h'
    have near : ∀ᶠ w in 𝓝 ((p.1,r • p.2) : P), DifferentiableAt ℝ φ w :=
      ((smooth.of_le (show (1:WithTop ℕ∞)≤∞ by simp)).eventually (by simp)).mono
        (fun w h => h.differentiableAt (by simp))
    have slopeCont : ContinuousAt (fun w : P => fderiv ℝ φ w ((0:ℝ),w.2)) (p.1,r • p.2) :=
      ((smooth.fderiv_right (m:=0) (by simp)).continuousAt).clm_apply
        (continuousAt_const.prodMk continuousAt_snd)
    have slopeBase : 0<fderiv ℝ φ (p.1,r • p.2) ((0:ℝ),r • p.2) := by
      have h := outward
      rwa [section_fderiv dφ] at h
    have slopePos : ∀ᶠ w in 𝓝 ((p.1,r • p.2) : P), 0<fderiv ℝ φ w ((0:ℝ),w.2) :=
      slopeCont.eventually (Ioi_mem_nhds slopeBase)
    apply psi.congr_of_eventuallyEq
    filter_upwards [nb,hF.eventually_apply_implicitFunction (by simp) inv,
      (openI.preimage continuous_fst).mem_nhds hp,
      (isOpen_compl_singleton.preimage (continuous_snd : Continuous (Prod.snd : P → E))).mem_nhds v,
      tend.eventually near,tend.eventually slopePos,tend.eventually loc.eventually_nhds,
      tend.eventually loc] with q pos eq ht hv dq slope locq memq
    have dq' : DifferentiableAt ℝ φ (q.1,ψ q • q.2) := dq
    have zq : φ (q.1,ψ q • q.2)=0 := eq.trans zero
    have inside : (q.1,ψ q • q.2)∈Ω := memq.mpr zq.le
    have out : 0<fderiv ℝ (fun y => φ (q.1,y)) (ψ q • q.2) (ψ q • q.2) := by
      rw [section_fderiv dq']; exact slope
    have frq : (q.1,ψ q • q.2)∈frontier Ω := front inside
      (((ray_crossing pos dq' zq locq out).2.frequently).filter_mono nhdsWithin_le_nhds)
    exact (unique ht hv pos frq).symm
  exact ⟨G,sG,fun p hp v => positive hp v,fun p r hp v hr =>
    ⟨fun mem => le_csSup (bdd v) ⟨hr,mem⟩,fun le => (below hp v hr le).2⟩⟩

/-- A transverse seam rounding in the earlier sense has the axis in the
interior and an outward local defining function at every frontier point of
the bands, namely the supplied one. The local hypotheses below are
therefore weaker than a function on the whole bands. -/
theorem boundary_local_of_transverse_seam_rounding (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ}
    (Φ : P → ℝ) (smooth : ∀ t x, abs (|t|-3)<2*δ → ContDiffAt ℝ ∞ Φ (t,x))
    (section_mem : ∀ t x, abs (|t|-3)<2*δ → ((t,x)∈Ω ↔ Φ (t,x)≤0))
    (center : ∀ t, abs (|t|-3)<2*δ → Φ (t,0)<0)
    (outward : ∀ t x, abs (|t|-3)<2*δ → Φ (t,x)=0 →
      0 < fderiv ℝ (fun y => Φ (t,y)) x x) :
    (∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω) ∧
    ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
      (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x := by
  have band : IsOpen {q : P | abs (|q.1|-3)<2*δ} :=
    isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const
  have loc (t : ℝ) (x : E) (ht : abs (|t|-3)<2*δ) : ∀ᶠ q in 𝓝 ((t,x) : P), (q∈Ω ↔ Φ q≤0) := by
    filter_upwards [band.mem_nhds (show ((t,x) : P)∈{q : P | abs (|q.1|-3)<2*δ} from ht)] with q hq
    exact section_mem q.1 q.2 hq
  constructor
  · intro t ht
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(smooth t 0 ht).continuousAt.eventually (Iio_mem_nhds (center t ht)),
      loc t 0 ht] with q neg mem
    exact mem.mpr (le_of_lt neg)
  · intro t x ht fr
    exact ⟨Φ,smooth t x ht,loc t x ht,outward t x ht
      (defining_zero compact.isClosed fr (smooth t x ht).continuousAt (loc t x ht))⟩

variable [NeZero m]

/-- The capped body is a disk if its actual frontier in the two seam bands
is outward transverse in local charts. At each frontier point of a band the
body is the germ of the nonpositive set of a smooth function whose radial
derivative at that point is positive, and the axis is interior at every
band height. Neither a defining function on a whole band nor uniqueness of
the radial crossing is assumed. -/
theorem disk_of_boundary_local_rounding (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ}
    (hd : 0<δ) (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m) := by
  obtain ⟨G,smooth,positive,section_mem⟩ := boundary_radius Ω compact
    (I:={t : ℝ | abs (|t|-3)<2*δ})
    (isOpen_lt ((continuous_abs.sub continuous_const).abs) continuous_const) center boundary
  apply disk_of_local_seam_profiles Ω hd small outside G
  · intro t v ht hv
    exact smooth (t,v) ht (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))
  · intro t v ht hv
    exact positive (t,v) ht (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))
  · intro t v r ht hv hr
    exact section_mem (t,v) r ht (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)) hr

/-- The same recognition with the local data given on open chart domains:
each frontier point of a band has an open neighborhood and a function smooth
on it whose nonpositive set there is the body, with positive radial
derivative at the point. Vanishing at the point is automatic. -/
theorem disk_of_boundary_chart_rounding (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ}
    (hd : 0<δ) (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω → ∃ (U : Set P) (φ : P → ℝ),
      IsOpen U ∧ (t,x)∈U ∧ ContDiffOn ℝ ∞ φ U ∧ (∀ q∈U, (q∈Ω ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m) := by
  apply disk_of_boundary_local_rounding Ω compact hd small outside center
  intro t x ht fr
  obtain ⟨U,φ,openU,mem,smooth,iff,outward⟩ := boundary t x ht fr
  exact ⟨φ,smooth.contDiffAt (openU.mem_nhds mem),
    eventually_of_mem (openU.mem_nhds mem) iff,outward⟩

/-- Disk recognition from the actual boundary with monotone material
profiles. Each frontier point of a band has a local defining function which
either has positive radial derivative there, or lies within the tiny
coordinate window of the corner circle and has a monotone material profile.
The radial derivative in the second case is derived from `rim_radius_cover`
and `monotone_rim_outward`. -/
theorem disk_of_boundary_local_material_rounding {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (Ω : Set P), IsCompact Ω → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) →
      (∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω) →
      (∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧
        (0<fderiv ℝ (fun y => φ (t,y)) x x ∨
          (abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ ∧ MonotoneMaterialProfile ε φ t x))) →
      (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
        (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
        (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
        ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
      ∀ coordinates : P ≃ₘ[ℝ] V, ∃ B : SmoothDiskEmbedding (m+1), B.image=coordinates '' Ω := by
  obtain ⟨σ,hσ,half,material⟩ := monotone_material_outward (m:=m) hε
  refine ⟨σ,hσ,half,?_⟩
  intro Ω compact δ hd small outside center boundary
  have disk := disk_of_boundary_local_rounding Ω compact hd small outside center (by
    intro t x ht fr
    obtain ⟨φ,smooth,loc,direct|⟨near,rim,profile⟩⟩ := boundary t x ht fr
    · exact ⟨φ,smooth,loc,direct⟩
    · exact ⟨φ,smooth,loc,material φ t x ((smooth.differentiableAt (by simp)).comp x
        ((differentiableAt_const t).prodMk differentiableAt_id)) near rim profile⟩)
  refine ⟨disk,fun coordinates => ?_⟩
  obtain ⟨D,H,body,-,-,-⟩ := disk
  refine ⟨(SmoothDiskEmbedding.round (0:V) 1 zero_lt_one).postcompose
    ((D.trans H).trans coordinates),?_⟩
  rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image,←body]
  exact image_comp (⇑coordinates) (⇑(D.trans H)) (closedBall 0 1)

/-- The purely material case: every frontier point of a band lies in the
coordinate window of the corner circle and its local defining function has
a monotone material profile. No transversality is assumed anywhere. -/
theorem disk_of_boundary_material_rounding {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (Ω : Set P), IsCompact Ω → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) →
      (∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω) →
      (∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω → abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ) →
      (∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧
        MonotoneMaterialProfile ε φ t x) →
      (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
        (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
        (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
        ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
      ∀ coordinates : P ≃ₘ[ℝ] V, ∃ B : SmoothDiskEmbedding (m+1), B.image=coordinates '' Ω := by
  obtain ⟨σ,hσ,half,mixed⟩ := disk_of_boundary_local_material_rounding (m:=m) hε
  refine ⟨σ,hσ,half,?_⟩
  intro Ω compact δ hd small outside center near boundary
  apply mixed Ω compact hd small outside center
  intro t x ht fr
  obtain ⟨φ,smooth,loc,profile⟩ := boundary t x ht fr
  exact ⟨φ,smooth,loc,Or.inr ⟨(near t x ht fr).1,(near t x ht fr).2,profile⟩⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
