import ExtendibilityPaper.SectionNine.BridgeFrameMaterialWidth
import ExtendibilityPaper.SectionNine.BridgeFrameSafeTube

/-! Whole-source straightening with quantitative clearance after thinning
the material tube. The explicit endpoint retains a protected sheared lead. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def translate (a : Ambient d) : Ambient d ≃ₘ[ℝ] Ambient d where
  toFun x := x+a
  invFun x := x-a
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- The endpoint has one complete affine frame, with a transverse lead
which maintains clearance from the full distal ball. -/
structure StraightenedHandle (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    {g : ℝ × V → Ambient d} (P : AffinePorts g) (k : ℝ) (F L : Set (Ambient d)) (δ : ℝ) where
  path : ℝ → ImmersedRegion d M N
  left : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  right : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  vector : V
  length : ℝ
  boundary : ∀ t, (path t).boundary=f.boundary
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (path z.1).map z.2)
  start : ∀ x, (path 0).map x=f.map x
  left_track : ∀ t x, x∈C.left → (path t).map x=left t (f.map x)
  right_track : ∀ t x, x∈C.right → (path t).map x=right t (f.map x)
  clearance : ∀ t, ∀ x∈left t '' F, ∀ y∈right t '' L, δ≤dist x y
  endpoint : ∀ x∈C.neck, (path 1).map x=g 0+P.first (compress k (C.chart x))+
    (weight (P.width/3) (2*P.width/3) (C.chart x).1*length) • P.first (0,vector)

/-- Assemble one of two comparison motions with a prescribed common
lead and with the terminal cap transformations kept literally visible. -/
theorem carry_matched_tube_tracked {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g) (P : AffinePorts g)
    (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    (k : ℝ) (hk : 0<k) (v : V) (T r : ℝ) (hsmall : r<P.radius)
    (hmaterial : ∀ x∈C.neck, f.map x=g (compress k (C.chart x)))
    (hchart : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖k • (C.chart x).2‖≤r)
    (hleft : ∀ x∈C.left∩C.neck, (C.chart x).1≤P.width/3)
    (hright : ∀ x∈C.right∩C.neck, 1-P.width≤(C.chart x).1)
    (hregular : ∀ t s, s∈Icc (0:ℝ) 1 → ∀ y : V, ‖y‖≤r → Injective (fderiv ℝ (neckMotion P v T t) (s,y)))
    (F D : Set (Ambient d)) (δ : ℝ) (J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hJ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2)) (hJ₀ : ∀ x, J 0 x=x)
    (hJeq : ∀ t x, J t x=integratedCore (materialFrame g) (g (0,0)) t 1+
        materialFrame g (endTime t) (P.last.symm (x-g (1,0))))
    (hclear : ∀ t, ∀ x∈F, ∀ y∈D, δ≤dist (x+(leadClock t*T) • P.first (0,v)) (J (frameClock t) y)) :
    ∃ m : StraightenedHandle f C P k F D δ, m.vector=v ∧ m.length=T ∧
      (∀ t x, m.left t x=x+(leadClock (Real.smoothTransition t)*T) • P.first (0,v)) ∧
      (∀ t x, m.right t x=J (frameClock (Real.smoothTransition t)) x) := by
  let H (t : ℝ) := translate ((leadClock t*T) • P.first (0,v))
  let J' (t : ℝ) := J (frameClock t)
  let G (t : ℝ) := neckMotion P v T t ∘ compress k
  have hcoord : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => (z.1,compress k z.2)) :=
    contDiff_fst.prodMk (smooth_compress.comp ((contDiff_const (c:=k)).prodMk
      (contDiff_snd (E:=ℝ) (F:=ℝ × V))))
  have hG := (smooth_neckMotion P hg v T).comp hcoord
  change ContDiff ℝ ∞ (Function.uncurry G) at hG
  have hsG (t : ℝ) (x : M) (hx : x∈C.neck) : Injective (fderiv ℝ (G t) (C.chart x)) := by
    have hs := (smooth_neckMotion P hg v T).comp ((contDiff_const (c:=t)).prodMk (contDiff_id (E:=ℝ × V)))
    change ContDiff ℝ ∞ (neckMotion P v T t) at hs
    have hc : ContDiff ℝ ∞ (compress k : ℝ × V → ℝ × V) :=
      smooth_compress.comp ((contDiff_const (c:=k)).prodMk (contDiff_id (E:=ℝ × V)))
    change Injective (fderiv ℝ (neckMotion P v T t ∘ compress k) (C.chart x))
    rw [fderiv_comp _ (hs.differentiable (by simp) _) (hc.differentiable (by simp) _)]
    exact (hregular t _ (hchart _ hx).1 _ (hchart _ hx).2).comp (regular_compress _ hk.ne' _)
  have hH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) :=
    contDiff_snd.add (((smooth_leadClock.comp contDiff_fst).mul contDiff_const).smul contDiff_const)
  have hJ' : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J' z.1 z.2) :=
    hJ.comp ((smooth_frameClock.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨p,hb,hs,hl,hr',hn⟩ := glue_chart_motion f C G hG (fun t _ => hsG t) H J' hH hJ'
    (fun t _ x hx => by
      rw [hmaterial _ hx.2]
      exact neckMotion_left P hg v T t _ ⟨(hchart _ hx.2).1.1,hleft _ hx⟩ _ ((hchart _ hx.2).2.trans_lt hsmall))
    (fun t _ x hx => by
      change G t (C.chart x)=J (frameClock t) (f.map x)
      rw [hmaterial _ hx.2,hJeq]
      exact neckMotion_right P hg v T t _ ⟨hright _ hx,(hchart _ hx.2).1.2⟩ _ ((hchart _ hx.2).2.trans_lt hsmall))
  refine ⟨⟨p,fun t => H (Real.smoothTransition t),fun t => J' (Real.smoothTransition t),v,T,hb,hs,?_,hl,hr',?_,?_⟩,rfl,rfl,?_,?_⟩
  · intro x
    rcases C.cover x with h|h|h
    · rw [hl 0 x h]
      change f.map x+(leadClock (Real.smoothTransition 0)*T) • P.first (0,v)=f.map x
      simp
    · simpa [J',hJ₀] using hr' 0 x h
    · simpa [G,neckMotion_start P hg,hmaterial _ h] using hn 0 x h
  · rintro t _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hclear _ x hx y hy
  · intro x hx
    simpa [G,neckMotion_end,compress] using hn 1 x hx

  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- Assemble one of two comparison motions with a prescribed common
lead and with the terminal cap transformations kept literally visible. -/
theorem carry_matched_tube {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g) (P : AffinePorts g)
    (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    (k : ℝ) (hk : 0<k) (v : V) (T r : ℝ) (hsmall : r<P.radius)
    (hmaterial : ∀ x∈C.neck, f.map x=g (compress k (C.chart x)))
    (hchart : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖k • (C.chart x).2‖≤r)
    (hleft : ∀ x∈C.left∩C.neck, (C.chart x).1≤P.width/3)
    (hright : ∀ x∈C.right∩C.neck, 1-P.width≤(C.chart x).1)
    (hregular : ∀ t s, s∈Icc (0:ℝ) 1 → ∀ y : V, ‖y‖≤r → Injective (fderiv ℝ (neckMotion P v T t) (s,y)))
    (F D : Set (Ambient d)) (δ : ℝ) (J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hJ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2)) (hJ₀ : ∀ x, J 0 x=x)
    (hJeq : ∀ t x, J t x=integratedCore (materialFrame g) (g (0,0)) t 1+
        materialFrame g (endTime t) (P.last.symm (x-g (1,0))))
    (hclear : ∀ t, ∀ x∈F, ∀ y∈D, δ≤dist (x+(leadClock t*T) • P.first (0,v)) (J (frameClock t) y)) :
    ∃ m : StraightenedHandle f C P k F D δ, m.vector=v ∧ m.length=T ∧
      (∀ x, m.left 1 x=x+T • P.first (0,v)) ∧ ∀ x, m.right 1 x=J 1 x := by
  obtain ⟨m,hm,hT,hl,hr⟩ := carry_matched_tube_tracked hg P f C k hk v T r hsmall
    hmaterial hchart hleft hright hregular F D δ J hJ hJ₀ hJeq hclear
  exact ⟨m,hm,hT,fun x => by simpa using hl 1 x,fun x => by simpa using hr 1 x⟩

/-- A uniform width for all complete regular deformations of this tube
is computed before selecting a material realization or either end ball. -/
theorem straighten_thin_handle [FiniteDimensional ℝ V] [Nontrivial V]
    {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (P : AffinePorts g) : ∃ r>0, ∀ (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
      (k : ℝ) (_ : 0<k)
      (_ : ∀ x∈C.neck, f.map x=g (compress k (C.chart x)))
      (_ : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖k • (C.chart x).2‖≤r)
      (_ : ∀ x∈C.left∩C.neck, (C.chart x).1≤P.width/3)
      (_ : ∀ x∈C.right∩C.neck, 1-P.width≤(C.chart x).1)
      (q c : Ambient d) (R S δ : ℝ) (_ : 0<R) (_ : 0<S) (_ : 0≤δ)
      (_ : Disjoint (ball q R) (ball c S))
      (_ : ∀ x∈closedBall q R, ∀ y∈closedBall c S, δ≤dist x y),
      Nonempty (StraightenedHandle f C P k (closedBall q R) (closedBall c S) δ) := by
  obtain ⟨r,hr,hsmall,hregular⟩ := regular_neckMotion P hg (fun s hs => (hreg s hs).injective)
  refine ⟨r,hr,?_⟩
  intro f C k hk hmaterial hchart hleft hright q c R S δ hR hS hd hdis hsep
  obtain ⟨v,T,J,_,hJ,hJ₀,hJeq,hclear⟩ := safe_cap_motion hg hreg P.first P.last
    (P.last_frame 1 ⟨by linarith [P.width_pos],le_rfl⟩) q c hR hS hd hdis hsep
  obtain ⟨m,_⟩ := carry_matched_tube hg P f C k hk v T r hsmall hmaterial hchart hleft hright
    (hregular v T) _ _ δ J hJ hJ₀ hJeq hclear
  exact ⟨m⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
