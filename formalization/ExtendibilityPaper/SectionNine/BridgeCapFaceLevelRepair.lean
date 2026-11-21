import ExtendibilityPaper.SectionNine.BridgeCapRimChart
import ExtendibilityPaper.SectionNine.BridgeFrameOneSidedLevel

/-! Extend the zero section of a prescribed attaching disk across its rim
without altering the given cylinder at any point above the closed disk. -/
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E

private def shiftLevel (h : E → ℝ) (sh : ContDiff ℝ ∞ h) : P ≃ₘ[ℝ] P where
  toFun p := (p.1+h p.2,p.2)
  invFun p := (p.1-h p.2,p.2)
  left_inv p := Prod.ext (by simp) rfl
  right_inv p := Prod.ext (by simp) rfl
  contMDiff_toFun := ((contDiff_fst.add (sh.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.sub (sh.comp contDiff_snd)).prodMk contDiff_snd).contMDiff

/-- A positive transverse derivative is required only on the face. The
zero of the signed defining function is allowed to drift beyond the rim.
A smooth change of coordinates, identical on the entire material cylinder,
puts the extended zero section on that level and selects the correct side. -/
theorem repair_face_level {D : P → ℝ} {U : Set P} (op : IsOpen U)
    (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ U) (smooth : ContDiffOn ℝ ∞ D U)
    (zero : ∀ x∈closedBall (0:E) 1, D (0,x)=0)
    (slope : ∀ x∈closedBall (0:E) 1, 0<fderiv ℝ D (0,x) (1,0)) :
    ∃ (R : P ≃ₘ[ℝ] P) (W : Set P), IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
      MapsTo R W U ∧ (∀ t x, x∈closedBall (0:E) 1 → R (t,x)=(t,x)) ∧
      ∀ p∈W, (D (R p)=0 ↔ p.1=0) ∧ (0<D (R p) ↔ 0<p.1) := by
  let K := ({0}:Set ℝ) ×ˢ closedBall (0:E) 1
  have ck : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨B,sB,near⟩ := BridgeFrame.compact_extension_on_open op ck cover smooth
  obtain ⟨O,oo,ko,eq⟩ := mem_nhdsSet_iff_exists.mp near
  have germ {p : P} (hp : p∈K) : B=ᶠ[𝓝 p] D := mem_of_superset (oo.mem_nhds (ko hp)) eq
  have value (x : E) (hx : x∈closedBall 0 1) : B (0,x)=0 :=
    ((germ (p:=(0,x)) ⟨rfl,hx⟩).eq_of_nhds).trans (zero x hx)
  have pos (x : E) (hx : x∈closedBall 0 1) : 0<fderiv ℝ B (0,x) (1,0) := by
    rw [(germ (p:=(0,x)) ⟨rfl,hx⟩).fderiv_eq]; exact slope x hx
  let F (p : P) : P := (B p,p.2)
  have sF : ContDiff ℝ ∞ F := sB.prodMk contDiff_snd
  have fix (p : P) (hp : p∈K) : F p=p := by
    rcases p with ⟨t,x⟩; have ht : t=0 := hp.1; subst t
    exact Prod.ext (value _ hp.2) rfl
  have reg (p : P) (hp : p∈K) : (fderiv ℝ F p).IsInvertible := by
    let L := fderiv ℝ B p
    have der := (sB.differentiable (by simp) p).hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜:=ℝ) (p:=p))
    have spec : fderiv ℝ F p=L.prod (ContinuousLinearMap.snd ℝ ℝ E) := der.fderiv
    have positive : 0<L (1,0) := by
      rcases p with ⟨t,x⟩; have ht : t=0 := hp.1; subst t; exact pos _ hp.2
    have inj : Injective (fderiv ℝ F p) := by
      intro v w heq
      apply sub_eq_zero.mp
      let q := v-w
      have hq : (L.prod (ContinuousLinearMap.snd ℝ ℝ E)) q=0 := by
        rw [←spec]; change (fderiv ℝ F p) (v-w)=0; rw [map_sub,heq,sub_self]
      change q=0
      have z : q.2=0 := congrArg Prod.snd hq
      have u : L q=0 := congrArg Prod.fst hq
      have block : q=q.1 • ((1,0):P) := Prod.ext (by simp) (by simpa using z)
      have mul : q.1*L (1,0)=0 := by simpa only [map_smul,smul_eq_mul] using (congrArg L block).symm.trans u
      exact Prod.ext ((mul_eq_zero.mp mul).resolve_right positive.ne') z
    let A := (LinearEquiv.ofBijective (fderiv ℝ F p).toLinearMap
      ⟨inj,(LinearMap.injective_iff_surjective (f:=(fderiv ℝ F p).toLinearMap)).mp inj⟩).toContinuousLinearEquiv
    exact ⟨A,rfl⟩
  obtain ⟨e,src,_,si,forward⟩ := smooth_chart_around_compact ck sF
    (fun p hp q hq h => (fix p hp).symm.trans (h.trans (fix q hq))) reg
  have exactFace (p : P) (hp : p∈K) : e p=p := (forward (src hp)).trans (fix _ hp)
  have back (x : E) (hx : x∈closedBall 0 1) : e.symm (0,x)=(0,x) := by
    exact (congrArg e.symm (exactFace (0,x) ⟨rfl,hx⟩)).symm.trans (e.left_inv (src ⟨rfl,hx⟩))
  let V := {x : E | (0,x)∈e.target}
  have ov : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have kv : closedBall (0:E) 1 ⊆ V := by
    intro x hx
    have hit := e.map_source (src (show ((0:ℝ),x)∈K from ⟨rfl,hx⟩))
    rwa [exactFace (0,x) ⟨rfl,hx⟩] at hit
  let g (x : E) := (e.symm (0,x)).1
  have sg : ContDiffOn ℝ ∞ g V := contDiff_fst.contDiffOn.comp
    (si.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => hx)) (mapsTo_univ _ _)
  obtain ⟨h,sh,hg⟩ := BridgeFrame.compact_extension_on_open ov (isCompact_closedBall _ _) kv sg
  obtain ⟨Z,oz,dz,hz⟩ := mem_nhdsSet_iff_exists.mp hg
  let R := shiftLevel h sh
  have h0 (x : E) (hx : x∈closedBall 0 1) : h x=0 :=
    (hz (dz hx)).trans (congrArg Prod.fst (back x hx))
  have fixed (t : ℝ) (x : E) (hx : x∈closedBall 0 1) : R (t,x)=(t,x) :=
    Prod.ext (by change t+h x=t; rw [h0 x hx,add_zero]) rfl
  let f (p : P) := B (R p)
  have sf : ContDiff ℝ ∞ f := sB.comp R.contDiff
  have deriv (t : ℝ) (x : E) : HasDerivAt (fun t => f (t,x)) (fderiv ℝ B (R (t,x)) (1,0)) t := by
    apply (sB.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    exact ((hasDerivAt_id t).add_const (h x)).prodMk (hasDerivAt_const t x)
  have sl : Continuous (fun p : P => fderiv ℝ B (R p) (1,0)) :=
    ((sB.continuous_fderiv (by simp)).comp R.continuous).clm_apply continuous_const
  let S := R ⁻¹' (U ∩ O) ∩ {p : P | 0<fderiv ℝ B (R p) (1,0)}
  have os : IsOpen S := ((op.inter oo).preimage R.continuous).inter (isOpen_lt continuous_const sl)
  have ks : K⊆S := by
    rintro ⟨t,x⟩ hp; have ht : t=0 := hp.1; subst t
    change R (0,x)∈U∩O ∧ 0<fderiv ℝ B (R (0,x)) (1,0)
    rw [fixed 0 x hp.2]; exact ⟨⟨cover hp,ko hp⟩,pos x hp.2⟩
  obtain ⟨I,J,oi,oj,zi,dj,fit⟩ := generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) os ks
  obtain ⟨b,hb,box⟩ := Metric.mem_nhds_iff.mp (oi.mem_nhds (zi (mem_singleton (0:ℝ))))
  let W := ball (0:ℝ) b ×ˢ (J∩(V∩Z))
  refine ⟨R,W,isOpen_ball.prod (oj.inter (ov.inter oz)),fun p hp =>
    ⟨(show p.1=(0:ℝ) from hp.1) ▸ mem_ball_self hb,dj hp.2,kv hp.2,dz hp.2⟩,
    fun p hp => (fit ⟨box hp.1,hp.2.1⟩).1.1,fixed,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx,vt,zt⟩
  have axis : B (R (0,x))=0 := by
    have norm := (forward (e.map_target vt)).symm.trans (e.right_inv vt)
    have snd : (e.symm (0,x)).2=x := congrArg Prod.snd norm
    have coord : R (0,x)=e.symm (0,x) := Prod.ext (by change 0+h x=_; rw [zero_add,hz zt]) snd.symm
    rw [coord]; exact congrArg Prod.fst norm
  have mono : StrictMonoOn (fun t => f (t,x)) (ball (0:ℝ) b) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
      (sf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    intro u hu
    change 0 < _root_.deriv (fun t => f (t,x)) u
    rw [(deriv u x).deriv]
    exact (fit (a:=(u,x)) ⟨box (interior_subset hu),hx⟩).2
  have hzero : (0:ℝ)∈ball 0 b := mem_ball_self hb
  have same : D (R (t,x))=f (t,x) := (eq (fit ⟨box ht,hx⟩).1.2).symm
  rw [same]
  simpa only [show f (0,x)=0 from axis] using And.intro (mono.eq_iff_eq ht hzero) (mono.lt_iff_lt hzero ht)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
