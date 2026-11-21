import ExtendibilityPaper.SectionNine.BridgeSpineCollarInterpolation
import ExtendibilityPaper.SectionNine.BridgeSpineCollarCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Extend a face interpolation across the entire compact source. Only
the differential on the face is compared. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
private abbrev Z (d : ℕ) := Ambient d × ℝ
private abbrev Op (d : ℕ) := Z d →L[ℝ] Ambient d

omit [NeZero d] in
private theorem localized_derivative {Φ : Ambient d → Ambient d} {v : Ambient d} {a b t : ℝ}
    {L : Ambient d →L[ℝ] Ambient d}
    (hΦ : HasFDerivAt Φ (a • ContinuousLinearMap.id ℝ _ + L) v) :
    let J := ContinuousLinearMap.fst ℝ (Ambient d) ℝ
    let D := ((t*b) • L).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (t • Φ v))
    HasFDerivAt (fun z : Z d => t • (z.2 • Φ z.1)) (((t*b*a) • J)+D) (v,b) := by
  intro J D
  have fstD : HasFDerivAt (Prod.fst : Z d → Ambient d) J (v,b) := hasFDerivAt_fst
  have sndD : HasFDerivAt (Prod.snd : Z d → ℝ) (ContinuousLinearMap.snd ℝ _ _) (v,b) := hasFDerivAt_snd
  have DΦ : HasFDerivAt Φ (a • ContinuousLinearMap.id ℝ _ + L) ((v,b) : Z d).1 := hΦ
  have h := (sndD.smul (DΦ.comp (v,b) fstD)).const_smul t
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  change t • (b • (a • z.1 + L z.1) + z.2 • Φ v) =
    (t*b*a) • z.1 + ((t*b) • L z.1 + z.2 • t • Φ v)
  module

/-- On any prescribed open neighborhood of the marked compact face, smooth
the difference of the two endpoint maps into the starting immersion. At the
end they agree on an open collar; every slice is regular on the whole source. -/
theorem splice_face_germ (f q : M → Ambient d) (sf : ContMDiff (𝓡∂ d) (𝓡 d) ∞ f)
    (sq : ContMDiff (𝓡∂ d) (𝓡 d) ∞ q) (reg : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) f x))
    {K U : Set M} (kc : IsCompact K) (uo : IsOpen U) (ks : K ⊆ U)
    (fixed : ∀ x ∈ K, q x=0)
    (face : ∀ a ∈ Icc (0:ℝ) 1, ∀ x ∈ K, Injective (mfderiv (𝓡∂ d) (𝓡 d)
      (fun y => f y + a • q y) x)) :
    ∃ H : ℝ → M → Ambient d, ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H) ∧
      (∀ x, H 0 x=f x) ∧ (∀ t, EqOn (H t) f K) ∧ (∀ t, EqOn (H t) f Uᶜ) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) (H t) x)) ∧
      H 1 =ᶠ[𝓝ˢ K] fun x => f x + q x := by
  let straight (a : ℝ) (y : M) := f y+a • q y
  have sm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry straight) :=
    (sf.comp contMDiff_snd).add (contMDiff_fst.smul (sq.comp contMDiff_snd))
  obtain ⟨T,V,_,vo,ht,hk,sub⟩ := generalized_tube_lemma isCompact_Icc kc (open_regular_slices straight sm)
    (fun p hp => face p.1 hp.1 p.2 hp.2)
  obtain ⟨ψ,zero,one,unit⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ d)
    (vo.inter uo).isClosed_compl kc.isClosed
    (Set.disjoint_compl_left_iff_subset.mpr (subset_inter hk ks)) (n:=⊤)
  let F := tsupport (ψ : M → ℝ)
  have near0 {x : M} (hx : x∉V ∩ U) : (ψ : M → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
    zero.filter_mono (nhds_le_nhdsSet hx)
  have inside : F ⊆ V ∩ U := by
    intro x hx
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (near0 h)) hx
  let Q (x : M) : Z d := (q x,ψ x)
  have sQ : ContMDiff (𝓡∂ d) 𝓘(ℝ,Z d) ∞ Q := sq.prodMk_space ψ.contMDiff
  let J := ContinuousLinearMap.fst ℝ (Ambient d) ℝ
  let B (p : ℝ × Op d) (x : M) := f x + (p.1 • J + p.2) (Q x)
  have coeff : ContDiff ℝ ∞ (fun p : ℝ × Op d => p.1 • J+p.2) :=
    (contDiff_fst.smul contDiff_const).add contDiff_snd
  have sB : ContMDiff (𝓘(ℝ,ℝ × Op d).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry B) :=
    (sf.comp contMDiff_snd).add ((coeff.contMDiff.comp contMDiff_fst).clm_apply (sQ.comp contMDiff_snd))
  let P := (Icc (0:ℝ) 1) ×ˢ ({0} : Set (Op d))
  have cp : IsCompact P := isCompact_Icc.prod isCompact_singleton
  obtain ⟨W,_,wo,_,wp,wF,safe⟩ := generalized_tube_lemma cp ((isClosed_tsupport ψ).isCompact)
    (open_regular_slices B sB) (by
      rintro ⟨⟨a,L⟩,x⟩ ⟨⟨ha,hL⟩,hx⟩
      obtain rfl : L=0 := hL
      have eq : B (a,0) = straight a := by ext y; simp [B,straight,Q,J]
      change Injective (mfderiv _ _ (B (a,0)) x)
      rw [eq]
      exact sub (show (a,x)∈T ×ˢ V from ⟨ht ha,(inside hx).1⟩))
  obtain ⟨ε,he,margin⟩ := cp.exists_cthickening_subset_open wo wp
  obtain ⟨Φ,sΦ,ident,small,jets⟩ := truncate_displacement (E:=Ambient d) (half_pos he) (half_pos he)
  let H (t : ℝ) (x : M) := f x + t • (ψ x • Φ (q x))
  have sH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H) :=
    (sf.comp contMDiff_snd).add (contMDiff_fst.smul ((ψ.contMDiff.comp contMDiff_snd).smul
      ((sΦ.contMDiff.comp sq).comp contMDiff_snd)))
  refine ⟨H,sH,fun x => by simp [H],fun t x hx => by simp [H,fixed x hx,ident.eq_of_nhds],
    fun t x hx => by simp [H,(near0 (x:=x) (fun hh => hx hh.2)).eq_of_nhds],?_,?_⟩
  · intro t ht' x
    by_cases hx : x ∈ F
    · obtain ⟨a,ha,L,hL,hΦ⟩ := jets (q x)
      let b := ψ x
      let c := t*b*a
      let D : Op d := ((t*b) • L).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (t • Φ (q x)))
      have tb : t*b ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ht'.1 (unit x).1,
        (mul_le_of_le_one_left (unit x).1 ht'.2).trans (unit x).2⟩
      have hc : c ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg tb.1 ha.1,(mul_le_of_le_one_left ha.1 tb.2).trans ha.2⟩
      have hD : ‖D‖ ≤ ε := by
        apply (ContinuousLinearMap.opNorm_le_bound _ he.le ?_)
        intro z
        change ‖(t*b) • L z.1 + z.2 • (t • Φ (q x))‖ ≤ ε * ‖z‖
        have h₁ := (norm_smul_le (t*b) (L z.1)).trans (mul_le_of_le_one_left (norm_nonneg _)
          (by rw [Real.norm_eq_abs,abs_of_nonneg tb.1]; exact tb.2))
        have h₂ := (norm_smul_le t (Φ (q x))).trans (mul_le_of_le_one_left (norm_nonneg _)
          (by rw [Real.norm_eq_abs,abs_of_nonneg ht'.1]; exact ht'.2))
        have a₁ := (h₁.trans (L.le_opNorm _)).trans
          (mul_le_mul hL (norm_fst_le z) (norm_nonneg _) (half_pos he).le)
        have a₂ := (norm_smul_le z.2 (t • Φ (q x))).trans
          (mul_le_mul (norm_snd_le z) (h₂.trans (small _)) (norm_nonneg _) (norm_nonneg _))
        linarith [norm_add_le ((t*b) • L z.1) (z.2 • (t • Φ (q x)))]
      have loc := margin (mem_cthickening_of_dist_le (c,D) (c,0) _ P ⟨hc,rfl⟩
        (by simpa [Prod.dist_eq] using hD))
      have good := safe (show ((c,D),x)∈W ×ˢ _ from ⟨loc,wF hx⟩)
      change Injective (mfderiv _ _ (B (c,D)) x) at good
      let A (z : Z d) := t • (z.2 • Φ z.1)
      have da : HasFDerivAt A (c • J + D) (Q x) := localized_derivative hΦ
      have same : mfderiv (𝓡∂ d) (𝓡 d) (A ∘ Q) x =
          mfderiv (𝓡∂ d) (𝓡 d) ((c • J+D) ∘ Q) x := by
        rw [mfderiv_comp x da.hasMFDerivAt.mdifferentiableAt (sQ.mdifferentiableAt (by simp)),
          mfderiv_comp x (c • J+D).hasFDerivAt.hasMFDerivAt.mdifferentiableAt (sQ.mdifferentiableAt (by simp))]
        rw [da.hasMFDerivAt.mfderiv,(c • J+D).hasFDerivAt.hasMFDerivAt.mfderiv]
      change Injective (mfderiv _ _ (f + A ∘ Q) x)
      change Injective (mfderiv _ _ (f + (c • J+D) ∘ Q) x) at good
      rw [mfderiv_add (sf.mdifferentiableAt (by simp)) (da.hasMFDerivAt.mdifferentiableAt.comp x
        (sQ.mdifferentiableAt (by simp))),same]
      rwa [mfderiv_add (sf.mdifferentiableAt (by simp))
        ((c • J+D).hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x (sQ.mdifferentiableAt (by simp)))] at good
    · have z := notMem_tsupport_iff_eventuallyEq.mp hx
      have eq : H t =ᶠ[𝓝 x] f := z.mono fun y hy => by simp [H,show ψ y=0 from hy]
      rw [eq.mfderiv_eq]
      exact reg x
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have hq : Tendsto q (𝓝 x) (𝓝 0) := fixed x hx ▸ sq.continuous.continuousAt
    filter_upwards [one.filter_mono (nhds_le_nhdsSet hx),hq.eventually ident] with y hy ey
    simp [H,hy,show Φ (q y)=q y from ey]
end ExtendibilityPaper.SectionNine.BridgeSpine
