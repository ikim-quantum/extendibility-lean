import ExtendibilityPaper.SectionNine.BridgeCapSeamProfiles

/-! Disk recognition for roundings given only on the two physical seam
bands. The cap tips and the middle of the handle retain their actual
boundary, including the zero-radius slices at the poles. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E

private theorem reference_seam_radius {δ : ℝ} (hd : 0<δ) (small : δ≤1/4) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] P) (R : ℝ → ℝ), ContDiff ℝ ∞ R ∧ (∀ t, 0<R t) ∧
      (∀ t, 4 ≤ |t| → R t=R 0) ∧
      (∀ t x, |t|≤7/2 → ((t,x) ∈ D '' closedBall 0 1 ↔ ‖x‖≤R t)) ∧
      ∀ t x, δ ≤ abs (|t|-3) → ((t,x) ∈ D '' closedBall 0 1 ↔ (t,x) ∈ handleBody m) := by
  obtain ⟨D,g,sg,pg,profile,off,_⟩ := rounded_handle_disk (m:=m) hd (by linarith)
  let χ : ContDiffBump (0:ℝ) := ⟨7/2,15/4,by norm_num,by norm_num⟩
  let T (t : ℝ) := χ t*t
  have sm : ContDiff ℝ ∞ T := χ.contDiff.mul contDiff_id
  have vanish {t : ℝ} (h : 15/4 ≤ |t|) : χ t = 0 := χ.zero_of_le_dist
    (by simpa only [dist_zero_right,Real.norm_eq_abs] using h)
  have prodpos (t : ℝ) : 0<g (T t)*(16-(T t)^2) := by
    apply mul_pos (pg _)
    have bound : |T t| ≤ 15/4 := by
      by_cases h : 15/4 ≤ |t|
      · norm_num [T,vanish h]
      · dsimp only [T]
        rw [abs_mul,abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (le_of_not_ge h)
    have sq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤15/4)).mpr bound
    rw [sq_abs] at sq
    linarith
  let R (t : ℝ) := Real.sqrt (g (T t)*(16-(T t)^2))
  refine ⟨D,R,((sg.comp sm).mul (contDiff_const.sub (sm.pow 2))).sqrt (fun t => (prodpos t).ne'),
    fun t => Real.sqrt_pos.mpr (prodpos t),?_,?_,?_⟩
  · intro t h
    simp [R,T,vanish (by linarith : 15/4≤|t|)]
  · intro t x ht
    have atT : T t=t := by
      have one := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ht)
      simp [T,one]
    have sq := Real.sq_sqrt (prodpos t).le
    change R t ^ 2 = _ at sq
    rw [atT] at sq
    rw [profile,←sq]
    exact sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)
  · intro t x far
    apply off
    rcases le_abs.mp far with lo|hi
    · right; linarith
    · left; linarith

private theorem seam_cutoff {δ : ℝ} (hd : 0<δ) (small : δ≤1/4) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t, abs (|t|-3)≤δ → w t=1) ∧
      ∀ t, 3*δ/2 ≤ abs (|t|-3) → w t=0 := by
  let a : ContDiffBump (0:ℝ) := ⟨3-3*δ/2,3-δ,by linarith,by linarith⟩
  let b : ContDiffBump (0:ℝ) := ⟨3+δ,3+3*δ/2,by linarith,by linarith⟩
  have off (χ : ContDiffBump (0:ℝ)) {t : ℝ} (h : χ.rOut≤|t|) : χ t=0 :=
    χ.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs] using h)
  have on' (χ : ContDiffBump (0:ℝ)) {t : ℝ} (h : |t|≤χ.rIn) : χ t=1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h)
  refine ⟨fun t => (1-a t)*b t,(contDiff_const.sub a.contDiff).mul b.contDiff,?_,?_⟩
  · intro t h
    obtain ⟨l,r⟩ := abs_le.mp h
    simp [off a (show 3-δ ≤ |t| by linarith),on' b (show |t|≤3+δ by linarith)]
  · intro t h
    rcases le_abs.mp h with l|r
    · simp [off b (show 3+3*δ/2 ≤ |t| by linarith)]
    · simp [on' a (show |t|≤3-3*δ/2 by linarith)]

/-- A rounded physical attachment is a smooth disk if, in each of two
arbitrarily narrow seam bands, its transverse sections have a smooth
positive radial profile. The profiles may vary around each rim, and need
only be supplied locally. Outside those bands the set is the prescribed
union of the caps and the handle. -/
theorem disk_of_local_seam_profiles [NeZero m] (Ω : Set P) {δ : ℝ} (hd : 0<δ) (small : δ≤1/4)
    (outside : ∀ t x, δ ≤ abs (|t|-3) → ((t,x) ∈ Ω ↔ (t,x) ∈ handleBody m))
    (G : P → ℝ)
    (smooth : ∀ t v, abs (|t|-3)<2*δ → ‖v‖=1 → ContDiffAt ℝ ∞ G (t,v))
    (positive : ∀ t v, abs (|t|-3)<2*δ → ‖v‖=1 → 0<G (t,v))
    (section_mem : ∀ t v r, abs (|t|-3)<2*δ → ‖v‖=1 → 0≤r →
      ((t,r • v) ∈ Ω ↔ r≤G (t,v))) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧
      (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x) ∈ D '' closedBall 0 1 ↔ (t,x) ∈ handleBody m) := by
  obtain ⟨D,R,sR,posR,plateau,profile,refOutside⟩ := reference_seam_radius (m:=m) hd small
  obtain ⟨w,sw,one,zero⟩ := seam_cutoff hd small
  let radius (p : P) := R p.1 + w p.1*(G p-R p.1)
  have htBound {t : ℝ} (near : abs (|t|-3)<2*δ) : |t|≤7/2 := by
    linarith [(abs_lt.mp near).2]
  have agree {t : ℝ} (near : abs (|t|-3)<2*δ) (away : δ≤abs (|t|-3)) {v : E} (hv : ‖v‖=1) :
      G (t,v)=R t := by
    have same (r : ℝ) (hr : 0≤r) : r≤G (t,v) ↔ r≤R t := by
      have eq := (section_mem t v r near hv hr).symm.trans ((outside _ _ away).trans
        ((refOutside _ _ away).symm.trans (profile _ _ (htBound near))))
      simpa only [norm_smul,Real.norm_of_nonneg hr,hv,mul_one] using eq
    exact le_antisymm ((same _ (positive _ _ near hv).le).mp le_rfl) ((same _ (posR _).le).mpr le_rfl)
  have equal {t : ℝ} {v : E} (away : δ≤abs (|t|-3)) (hv : ‖v‖=1) : radius (t,v)=R t := by
    by_cases near : abs (|t|-3)<2*δ
    · simp [radius,agree near away hv]
    · simp [radius,zero t (by linarith)]
  have within {t : ℝ} {v : E} (near : abs (|t|-3)≤δ) : radius (t,v)=G (t,v) := by
    simp [radius,one _ near]
  have sExt (t : ℝ) (v : E) (hv : ‖v‖=1) : ContDiffAt ℝ ∞ radius (t,v) := by
    by_cases near : abs (|t|-3)<2*δ
    · have s := sR.contDiffAt.comp (t,v) contDiffAt_fst
      exact s.add ((sw.contDiffAt.comp (t,v) contDiffAt_fst).mul ((smooth _ _ near hv).sub s))
    · apply (sR.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq
      have cont : Continuous (fun p : P => abs (|p.1|-3)) := (continuous_fst.abs.sub continuous_const).abs
      have nb : {p : P | 3*δ/2<abs (|p.1|-3)} ∈ 𝓝 (t,v) := (isOpen_lt continuous_const cont).mem_nhds
        (show 3*δ/2<abs (|t|-3) by linarith)
      filter_upwards [nb] with q hq
      simp [radius,zero q.1 hq.le]
  have pos (t : ℝ) (v : E) (hv : ‖v‖=1) : 0<radius (t,v) := by
    rcases le_total δ (abs (|t|-3)) with far|near
    · rw [equal far hv]; exact posR _
    · rw [within near]; exact positive _ _ (by linarith) hv
  have ends (t : ℝ) (v : E) (ht : 4≤|t|) (hv : ‖v‖=1) := equal (t:=t)
    (by linarith [le_abs_self (|t|-3)] : δ≤abs (|t|-3)) hv
  obtain ⟨H,ax,axis,rad,dir,core,fix⟩ := compare_spherical_seams R sR posR plateau radius sExt pos ends
  have fixed (t : ℝ) (x : E) (far : δ≤abs (|t|-3)) : H (t,x)=(t,x) := fix _ _ (fun _ => equal far)
  have membership (p : P) : H p ∈ Ω ↔ p ∈ D '' closedBall 0 1 := by
    rcases p with ⟨t,x⟩
    by_cases far : δ≤abs (|t|-3)
    · rw [fixed _ _ far,outside _ _ far,refOutside _ _ far]
    have near : abs (|t|-3)<2*δ := by linarith
    rw [profile _ _ (htBound near)]
    by_cases z : x=0
    · subst x
      let v := (RoundBall.boundaryBasepoint m).val
      have hv : ‖v‖=1 := mem_sphere_zero_iff_norm.mp (RoundBall.boundaryBasepoint m).property
      have hΩ := (section_mem t v 0 near hv le_rfl).mpr (positive _ _ near hv).le
      simpa only [axis,norm_zero] using iff_of_true (by simpa only [zero_smul] using hΩ : (t,(0:E))∈Ω) (posR t).le
    let v := rayDirection x
    have hv : ‖v‖=1 := by simp [v,rayDirection,norm_smul,(norm_ne_zero_iff.mpr z)]
    let y := (H (t,x)).2
    have rep : H (t,x)=(t,‖y‖ • v) := by
      refine Prod.ext (show (H (t,x)).1=t from ax _) ?_
      change y=‖y‖ • rayDirection x
      rw [←dir t x]
      change y=‖y‖ • (‖y‖⁻¹ • y)
      by_cases hy : y=0
      · simp [hy]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]
    have comp := rad t x z
    rw [within (le_of_not_ge far)] at comp
    rw [rep,section_mem _ _ _ near hv (norm_nonneg y)]
    exact comp
  refine ⟨D,H,?_,fixed,core,refOutside⟩
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (membership _).mpr ⟨x,hx,rfl⟩
  · intro hp
    obtain ⟨x,hx,hit⟩ := (membership (H.symm p)).mp (by rwa [H.apply_symm_apply])
    exact ⟨x,hx,(congrArg H hit).trans (H.apply_symm_apply _)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
