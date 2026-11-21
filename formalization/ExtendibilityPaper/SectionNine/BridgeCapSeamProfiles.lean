import ExtendibilityPaper.SectionNine.BridgeCapRadialSeams

/-! A radial description of a rounded seam is only needed on the sphere
of directions. Extend it across the axis and obtain the positive radius
and displacement bounds by compactness. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "P" => ℝ × E

theorem compare_spherical_seams (R : ℝ → ℝ) (sr : ContDiff ℝ ∞ R) (posR : ∀ t, 0<R t)
    (plateau : ∀ t, 4 ≤ |t| → R t=R 0)
    (G : P → ℝ) (sG : ∀ t v, ‖v‖=1 → ContDiffAt ℝ ∞ G (t,v))
    (posG : ∀ t v, ‖v‖=1 → 0<G (t,v)) (ends : ∀ t v, 4 ≤ |t| → ‖v‖=1 → G (t,v)=R t) :
    ∃ H : P ≃ₘ[ℝ] P, (∀ p, (H p).1=p.1) ∧ (∀ t, H (t,0)=(t,0)) ∧
      (∀ t x, x≠0 → (‖(H (t,x)).2‖ ≤ G (t,rayDirection x) ↔ ‖x‖ ≤ R t)) ∧
      (∀ t x, rayDirection (H (t,x)).2=rayDirection x) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, (∀ v : E, ‖v‖=1 → G (t,v)=R t) → H (t,x)=(t,x) := by
  let χ : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  let g (p : P) := χ p.2 * R p.1 + (1-χ p.2) * G (p.1,rayDirection p.2)
  have inCore {x : E} (hx : ‖x‖≤1/2) : χ x=1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  have dirNorm {x : E} (hx : x≠0) : ‖rayDirection x‖=1 := by simp [rayDirection,norm_smul,(norm_ne_zero_iff.mpr hx)]
  have matchUnit (t : ℝ) (v : E) (hv : ‖v‖=1) : g (t,v)=G (t,v) := by
    have off : χ v=0 := χ.zero_of_le_dist (by change 1≤dist v 0; rw [dist_zero_right,hv])
    simp [g,off,rayDirection,hv]
  have sExt : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hz : p.2=0
    · apply (sr.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq
      have nb := (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖p.2‖<(1/2:ℝ) by rw [hz,norm_zero]; norm_num)
      filter_upwards [nb] with q hq
      simp [g,inCore hq.le]
    · have hn := (contDiffAt_norm ℝ hz).comp p (contDiffAt_snd (n:=∞))
      have dir : ContDiffAt ℝ ∞ (fun p : P => rayDirection p.2) p :=
        (hn.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_snd
      have ang := (sG p.1 _ (dirNorm hz)).comp p (contDiffAt_fst.prodMk dir)
      have bump := (χ.contDiff.comp (show ContDiff ℝ ∞ (Prod.snd : P → E) from contDiff_snd)).contDiffAt (x:=p)
      exact (bump.mul (sr.contDiffAt.comp p contDiffAt_fst)).add ((contDiffAt_const.sub bump).mul ang)
  let K := Icc (-4:ℝ) 4 ×ˢ sphere (0:E) 1
  have compact : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  let v₀ := (RoundBall.boundaryBasepoint m).val
  have unit₀ : ‖v₀‖=1 := mem_sphere_zero_iff_norm.mp (RoundBall.boundaryBasepoint m).property
  have memK {t : ℝ} {v : E} (ht : |t|≤4) (hv : ‖v‖=1) : (t,v)∈K :=
    ⟨abs_le.mp ht,mem_sphere_zero_iff_norm.mpr hv⟩
  have nonempty : K.Nonempty := ⟨(0,v₀),memK (by norm_num) unit₀⟩
  have sOn : ContinuousOn G K := fun p hp => (sG p.1 p.2
    (mem_sphere_zero_iff_norm.mp hp.2)).continuousAt.continuousWithinAt
  let low (p : P) := min (R p.1) (G p)
  obtain ⟨q,hq,minimal⟩ := compact.exists_isMinOn nonempty
    ((sr.continuous.comp continuous_fst).continuousOn.inf sOn : ContinuousOn low K)
  let c := min (low q) (R 0)
  have hc : 0<c := lt_min (lt_min (posR _) (posG _ _ (mem_sphere_zero_iff_norm.mp hq.2))) (posR _)
  have lowAll (t : ℝ) (v : E) (hv : ‖v‖=1) : c ≤ R t ∧ c ≤ G (t,v) := by
    by_cases ht : |t|≤4
    · exact le_min_iff.mp ((min_le_left _ _).trans (minimal (memK ht hv)))
    rw [ends _ _ (le_of_not_ge ht) hv,plateau _ (le_of_not_ge ht)]
    exact ⟨min_le_right _ _,min_le_right _ _⟩
  obtain ⟨M,hM⟩ := compact.bddAbove_image ((sOn.sub (sr.continuous.comp continuous_fst).continuousOn).abs)
  have diffAll (t : ℝ) (v : E) (hv : ‖v‖=1) : |G (t,v)-R t|≤max M 0 := by
    by_cases ht : |t|≤4
    · exact (hM ⟨_,memK ht hv,rfl⟩).trans (le_max_left _ _)
    simp [ends _ _ (le_of_not_ge ht) hv]
  have lowExt (p : P) : c ≤ min (R p.1) (g p) := by
    have r := (lowAll p.1 v₀ unit₀).1
    refine le_min r ?_
    by_cases z : p.2=0
    · simpa [g,z,inCore (x:=(0:E)) (by norm_num)] using r
    have h := (lowAll p.1 _ (dirNorm z)).2
    change c ≤ χ p.2 * R p.1 + (1-χ p.2) * G _
    nlinarith only [mul_le_mul_of_nonneg_left r (χ.nonneg (x:=p.2)),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (χ.le_one (x:=p.2)))]
  have boundExt (p : P) : |g p-R p.1|≤max M 0 := by
    by_cases z : p.2=0
    · simp [g,z,inCore (x:=(0:E)) (by norm_num)]
    have eq : g p-R p.1=(1-χ p.2)*(G (p.1,rayDirection p.2)-R p.1) := by dsimp [g]; ring
    rw [eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [χ.nonneg (x:=p.2)])).trans (diffAll _ _ (dirNorm z))
  obtain ⟨H,ax,rad,dir,fix⟩ := compare_radial_seams (R ∘ Prod.fst) g (sr.comp contDiff_fst) sExt
    hc lowExt boundExt (show 0<c/2 by linarith) (by linarith)
  have axis (t : ℝ) : H (t,0)=(t,0) := fix _ _ (Or.inl (by simp [g,rayDirection,inCore (x:=(0:E)) (by norm_num)]))
  refine ⟨H,ax,axis,?_,dir,⟨c/2,by linarith,?_⟩,?_⟩
  · intro t x hx
    simpa only [comp_apply,matchUnit _ _ (dirNorm hx)] using rad t x
  · intro t x small
    apply fix _ _ (Or.inr (Or.inl _))
    have h := lowExt (t,rayDirection x)
    change ‖x‖≤min (R t) (g (t,rayDirection x))-c/2
    linarith
  · intro t x equal
    by_cases z : x=0
    · simpa [z] using axis t
    apply fix _ _ (Or.inl _)
    rw [matchUnit _ _ (dirNorm z),equal _ (dirNorm z)]
    rfl

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
