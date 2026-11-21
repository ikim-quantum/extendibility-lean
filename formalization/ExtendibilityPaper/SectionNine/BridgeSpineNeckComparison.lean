import ExtendibilityPaper.SectionNine.BridgeSpineAffinePorts
import ExtendibilityPaper.SectionNine.BridgeFrameCommonTube
import ExtendibilityPaper.SectionNine.BridgeSpineMatchedNeck

/-! Compare two prescribed immersed necks with matching attachment
germs on one material chart, including the motions on both overlap bands. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Data on a positive-width material tube, with the full maps on open
attachment bands available for gluing to the moving end collars. -/
structure NeckMotion (g : ℝ × V → E) (shift : ℝ → E) (A B : Set E) (δ width : ℝ) where
  neck : ℝ → ℝ × V → E
  distal : ℝ → E ≃ₘ[ℝ] E
  smooth : ContDiff ℝ ∞ (uncurry neck)
  distal_smooth : ContDiff ℝ ∞ (fun z : ℝ × E => distal z.1 z.2)
  start : ∀ z, neck 0 z=g z
  distal_start : ∀ x, distal 0 x=x
  regular : ∀ t s, s∈Icc (0:ℝ) 1 → ∀ y, ‖y‖≤width → Injective (fderiv ℝ (neck t) (s,y))
  left : ∀ t s, s∈Icc (0:ℝ) width → ∀ y, ‖y‖≤width → neck t (s,y)=g (s,y)+shift t
  right : ∀ t s, s∈Icc (1-width) 1 → ∀ y, ‖y‖≤width → neck t (s,y)=distal t (g (s,y))
  gap : ∀ t, ∀ x∈A, ∀ y∈B, δ≤dist (x+shift t) (distal t y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem regular_reparam {g : ℝ × V → E} (sg : ContDiff ℝ ∞ g)
    (D : (ℝ × V) ≃ₘ[ℝ] (ℝ × V)) (x : ℝ × V) (rg : (fderiv ℝ g (D x)).IsInvertible) :
    (fderiv ℝ (g ∘ D) x).IsInvertible := by
  rw [fderiv_comp _ (sg.differentiable (by simp) _) (D.contDiff.differentiable (by simp) _)]
  apply rg.comp
  refine ⟨D.mfderivToContinuousLinearEquiv (by simp) x,?_⟩
  change mfderiv 𝓘(ℝ,ℝ × V) 𝓘(ℝ,ℝ × V) D x=_; rw [mfderiv_eq_fderiv]; rfl

theorem compare_necks_of_matching_germs [Nontrivial V] (g h : ℝ × V → E)
    (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h)
    {U : Set (ℝ × V)} (oU : IsOpen U) (axis : ∀ s∈Icc (0:ℝ) 1, (s,0)∈U)
    (rg : ∀ z∈U, (fderiv ℝ g z).IsInvertible ∧ (fderiv ℝ h z).IsInvertible)
    (g₀ : g=ᶠ[𝓝 0] h) (g₁ : g=ᶠ[𝓝 (1,0)] h)
    (S : Set (ℝ × V)) (oS : IsOpen S) (s₀ : (0:ℝ × V)∈S) (s₁ : ((1,0):ℝ × V)∈S)
    (c d : E) {R T δ : ℝ} (hR : 0<R) (hT : 0<T) (hd : 0≤δ)
    (dis : Disjoint (ball c R) (ball d T))
    (gap : ∀ x∈closedBall c R, ∀ y∈closedBall d T, δ≤dist x y) :
    ∃ (D : (ℝ × V) ≃ₘ[ℝ] (ℝ × V)) (w : ℝ) (shift : ℝ → E),
      D 0=0 ∧ D (1,0)=(1,0) ∧ D '' U=U ∧ (∀ z∉S, D z=z) ∧
      0<w ∧ ContDiff ℝ ∞ shift ∧ shift 0=0 ∧
      ∃ (F : NeckMotion (g ∘ D) shift (closedBall c R) (closedBall d T) δ w)
        (H : NeckMotion (h ∘ D) shift (closedBall c R) (closedBall d T) δ w),
        F.neck 1=H.neck 1 ∧ ∀ x, F.distal 1 x=H.distal 1 x := by
  let U₀ := axis 0 ⟨le_rfl,zero_le_one⟩
  let U₁ := axis 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨D,D₀,D₁,DU,keep,P,Q,L,B,rad⟩ := common_affine_source_ports g h sg oU U₀ U₁ S oS s₀ s₁
    (rg 0 U₀).1 (rg _ U₁).1 g₀ g₁
  have into : MapsTo D U U := mapsTo_iff_image_subset.mpr DU.le
  have pg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := regular_reparam sg D (s,0) (rg _ (into (axis s hs))).1
  have qh (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := regular_reparam sh D (s,0) (rg _ (into (axis s hs))).2
  have hsg := sg.comp D.contDiff
  have hsh := sh.comp D.contDiff
  have p₀ : (g ∘ D) (0,0)=(h ∘ D) (0,0) := by change g (D 0)=h (D 0); rw [D₀]; exact g₀.self_of_nhds
  have p₁ : (g ∘ D) (1,0)=(h ∘ D) (1,0) := by simp only [comp_apply,D₁]; exact g₁.self_of_nhds
  have sameWidth : P.width=Q.width := by simp only [AffinePorts.width,rad]
  obtain ⟨v,k,J,K,sJ,sK,start,last,common,jm,km,clear⟩ :=
    common_tube_endpoint hsg hsh pg qh P Q p₀ p₁ L B sameWidth c d hR hT hd dis gap
  obtain ⟨a,apos,ar,rega⟩ := regular_neckMotion P hsg (fun s hs => (pg s hs).injective)
  obtain ⟨b,bpos,br,regb⟩ := regular_neckMotion Q hsh (fun s hs => (qh s hs).injective)
  let w := min (min a b) (P.width/3)
  have wa : w≤a := (min_le_left ..).trans (min_le_left ..)
  have wb : w≤b := (min_le_left ..).trans (min_le_right ..)
  have wc : w≤P.width/3 := min_le_right ..
  have wd : w≤P.width := by linarith [P.width_pos]
  have mid : ContDiff ℝ ∞ (fun t : ℝ => leadClock t*k) := by unfold leadClock; fun_prop
  let shift (t : ℝ) := (leadClock t*k) • P.first (0,v)
  let F : NeckMotion (g ∘ D) shift (closedBall c R) (closedBall d T) δ w := by
    refine ⟨neckMotion P v k,fun t => J (frameClock t),smooth_neckMotion P hsg v k,
      sJ.comp ((smooth_frameClock.comp contDiff_fst).prodMk contDiff_snd),neckMotion_start P hsg v k,
      by simpa using fun x => (start x).1,?_,?_,?_,fun t x hx y hy => (clear t x hx y hy).1⟩
    · exact fun t s hs y hy => rega v k t s hs y (hy.trans wa)
    · exact fun t s hs y hy => neckMotion_left P hsg v k t s ⟨hs.1,hs.2.trans wc⟩ y ((hy.trans wa).trans_lt ar)
    · intro t s hs y hy
      rw [neckMotion_right P hsg v k t s ⟨by linarith [hs.1],hs.2⟩ y ((hy.trans wa).trans_lt ar),jm]
  let H : NeckMotion (h ∘ D) shift (closedBall c R) (closedBall d T) δ w := by
    refine ⟨neckMotion Q v k,fun t => K (frameClock t),smooth_neckMotion Q hsh v k,
      sK.comp ((smooth_frameClock.comp contDiff_fst).prodMk contDiff_snd),neckMotion_start Q hsh v k,
      by simpa using fun x => (start x).2,?_,?_,?_,?_⟩
    · exact fun t s hs y hy => regb v k t s hs y (hy.trans wb)
    · intro t s hs y hy
      rw [neckMotion_left Q hsh v k t s ⟨hs.1,hs.2.trans (sameWidth ▸ wc)⟩ y ((hy.trans wb).trans_lt br)]
      simp only [shift,L]
    · intro t s hs y hy
      rw [neckMotion_right Q hsh v k t s ⟨by linarith [hs.1],hs.2⟩ y ((hy.trans wb).trans_lt br),km]
    · intro t x hx y hy; simpa only [shift,L] using (clear t x hx y hy).2
  refine ⟨D,w,shift,D₀,D₁,DU,keep,lt_min (lt_min apos bpos) (div_pos P.width_pos (by norm_num)),
    mid.smul contDiff_const,by simp [shift],F,H,funext common,?_⟩
  change ∀ x, J (frameClock 1) x=K (frameClock 1) x
  simpa using last

end ExtendibilityPaper.SectionNine.BridgeSpine
