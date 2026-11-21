import ExtendibilityPaper.SectionNine.BridgeFrameIncrement
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Simultaneous extension of two independent ambient cap motions on
disjoint compact tracks. Composing short localized increments gives a
single ambient diffeomorphism which agrees with both prescribed motions on
their marked material sets at the original time. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compose uniformly short increments to carry prescribed material labels exactly. -/
theorem realize_increments_preserving {Y : Type*} (label : E → Y) (G : ℝ → ℝ → E → E) (P : ℝ → Z → E)
    (hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2))
    (hdiag : ∀ a x, G a a x=x) (R : ℝ) (hfix : ∀ a b x, R<‖x‖ → G a b x=x)
    (hlabel : ∀ a b x, label (G a b x)=label x)
    (htrack : ∀ a∈Icc (0:ℝ) 1, ∀ b∈Icc (0:ℝ) 1, ∀ z, G a b (P a z)=P b z) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, label (H t x)=label x) ∧ ∀ t∈Icc (0:ℝ) 1, ∀ z, H t (P 0 z)=P t z := by
  obtain ⟨δ,hδ,hstep⟩ := near_diagonal_diffeomorphism G hG hdiag R hfix
  obtain ⟨N,hN⟩ := exists_nat_gt (2/δ)
  have hN₀ : 0<(N:ℝ) := (div_pos (by norm_num) hδ).trans hN
  have hwidth : 2/(N:ℝ)≤δ := (div_le_iff₀ hN₀).mpr (by nlinarith [(div_lt_iff₀ hδ).mp hN])
  let u (k : ℕ) (t : ℝ) := ((k:ℝ)/(N:ℝ))*boundedTime t
  have hu (k : ℕ) : ContDiff ℝ ∞ (u k) := contDiff_const.mul boundedTime_smooth
  have hf (k : ℕ) (hk : k≤N) : (k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN₀.le,(div_le_one hN₀).mpr (by exact_mod_cast hk)⟩
  have hub (k : ℕ) (hk : k≤N) (t : ℝ) : u k t∈Icc (-2:ℝ) 2 := by
    have h := hf k hk
    have hb := boundedTime_mem t
    dsimp [u]
    constructor <;> nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hb.2),
      mul_nonneg h.1 (sub_nonneg.mpr hb.1),h.2]
  have hui (k : ℕ) (hk : k≤N) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : u k t∈Icc (0:ℝ) 1 := by
    dsimp only [u]
    rw [boundedTime_eq ht]
    exact ⟨mul_nonneg (hf k hk).1 ht.1,(mul_le_of_le_one_left ht.1 (hf k hk).2).trans ht.2⟩
  have hdu (k : ℕ) (t : ℝ) : |u (k+1) t-u k t|≤δ := by
    have he : u (k+1) t-u k t=boundedTime t/N := by simp [u,Nat.cast_add]; ring
    rw [he,abs_div,abs_of_pos hN₀]
    exact (div_le_div_of_nonneg_right (abs_le.mpr (boundedTime_mem t)) hN₀.le).trans hwidth
  have hu₀ (k : ℕ) : u k 0=0 := by simp [u,boundedTime]
  have hbuild (k : ℕ) (hk : k≤N) :
      ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ t x, label (H t x)=label x) ∧ ∀ t∈Icc (0:ℝ) 1, ∀ z, H t (P 0 z)=P (u k t) z := by
    induction k with
    | zero =>
      refine ⟨fun _ => Diffeomorph.refl _ _ _,contDiff_snd,fun _ => rfl,fun _ _ => rfl,?_⟩
      intro t ht z
      simp [u]
    | succ k ih =>
      obtain ⟨A,hA,hA₀,hAl,hAt⟩ := ih (Nat.le_of_succ_le hk)
      choose J hJ using fun t => hstep _ (hub k (Nat.le_of_succ_le hk) t) _ (hdu k t)
      let B (t : ℝ) := (A t).trans (J t)
      refine ⟨B,?_,?_,?_,?_⟩
      · change ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 (A z.1 z.2))
        simp only [hJ]
        exact hG.comp ((((hu k).comp contDiff_fst).prodMk ((hu (k+1)).comp contDiff_fst)).prodMk hA)
      · intro x
        change J 0 (A 0 x)=x
        rw [hJ,hA₀,hu₀,hu₀,hdiag]
      · intro t x
        change label (J t (A t x))=label x
        rw [hJ,hlabel,hAl]
      · intro t ht z
        change J t (A t (P 0 z))=_
        rw [hJ,hAt t ht]
        exact htrack _ (hui k (Nat.le_of_succ_le hk) ht) _ (hui _ hk ht) z
  obtain ⟨H,hH,h₀,hI,h⟩ := hbuild N le_rfl
  refine ⟨H,hH,h₀,hI,fun t ht z => ?_⟩
  simpa [u,hN₀.ne',boundedTime_eq ht] using h t ht z

/-- Compose uniformly short increments to carry prescribed material labels exactly. -/
theorem realize_increments (G : ℝ → ℝ → E → E) (P : ℝ → Z → E)
    (hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2))
    (hdiag : ∀ a x, G a a x=x) (R : ℝ) (hfix : ∀ a b x, R<‖x‖ → G a b x=x)
    (htrack : ∀ a∈Icc (0:ℝ) 1, ∀ b∈Icc (0:ℝ) 1, ∀ z, G a b (P a z)=P b z) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ ∀ t∈Icc (0:ℝ) 1, ∀ z, H t (P 0 z)=P t z := by
  obtain ⟨H,hH,hH₀,_,ht⟩ := realize_increments_preserving (fun _ : E => ()) G P hG hdiag R hfix
    (fun _ _ _ => rfl) htrack
  exact ⟨H,hH,hH₀,ht⟩

private def swept (H : ℝ → E ≃ₘ[ℝ] E) (K : Set E) : Set (ℝ × E) :=
  (fun z : ℝ × E => (z.1,H z.1 z.2)) '' (Icc (0:ℝ) 1 ×ˢ K)

omit [FiniteDimensional ℝ E] in
private theorem compact_swept (H : ℝ → E ≃ₘ[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2)) : IsCompact (swept H K) :=
  (isCompact_Icc.prod hK).image (continuous_fst.prodMk hH.continuous)

private theorem cutoffs {S T : Set (ℝ × E)} (hS : IsCompact S) (hT : IsCompact T)
    (hd : Disjoint S T) :
    ∃ R : ℝ, ∃ χ ψ : (ℝ × E) → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ z∈S, χ z=1 ∧ ψ z=0) ∧ (∀ z∈T, χ z=0 ∧ ψ z=1) ∧
      ∀ z, R<‖z.2‖ → χ z=0 ∧ ψ z=0 := by
  obtain ⟨R,_,hball⟩ := (hS.union hT).isBounded.subset_ball_lt 0 0
  let U := ball (0:ℝ × E) R
  obtain ⟨χ,hχ,_,hsupp,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball.inter hT.isClosed.isOpen_compl) hS.isClosed (show S⊆U\T from fun z hz =>
      ⟨hball (Or.inl hz),fun ht => disjoint_left.mp hd hz ht⟩)
  obtain ⟨ψ,hψ,_,hpsupp,h₂⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball.inter hS.isClosed.isOpen_compl) hT.isClosed (show T⊆U\S from fun z hz =>
      ⟨hball (Or.inr hz),fun hs => disjoint_left.mp hd hs hz⟩)
  have hzero {f : (ℝ × E) → ℝ} {V : Set (ℝ × E)} (hs : support f=V) {z} (hz : z∉V) : f z=0 :=
    notMem_support.mp (hs ▸ hz)
  refine ⟨R,χ,ψ,hχ,hψ,fun z hz => ⟨(h₁ z).mp hz,hzero hpsupp (fun h => h.2 hz)⟩,
    fun z hz => ⟨hzero hsupp (fun h => h.2 hz),(h₂ z).mp hz⟩,?_⟩
  intro z hz
  have h : z∉U := by
    change ¬dist z 0<R
    simpa only [dist_zero_right,Prod.norm_def,not_lt] using (hz.le.trans (le_max_right _ _))
  exact ⟨hzero hsupp (fun hh => h hh.1),hzero hpsupp (fun hh => h hh.1)⟩

private def localized (H : ℝ → E ≃ₘ[ℝ] E) (χ : (ℝ × E) → ℝ) (a b : ℝ) (x : E) :=
  χ (a,x) • (H b ((H a).symm x)-x)

private theorem smooth_localized (H : ℝ → E ≃ₘ[ℝ] E) (χ : (ℝ × E) → ℝ)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2)) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => localized H χ z.1.1 z.1.2 z.2) := by
  have h0 : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => (z.1.1,z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  exact (hχ.comp h0).smul ((hH.comp ((contDiff_snd.comp contDiff_fst).prodMk
    ((Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH).comp h0))).sub contDiff_snd)

/-- Two independent cap isotopies extend simultaneously on their actual
disjoint compact material tracks. The extension starts at identity and
uses exactly the prescribed time on both sets. -/
theorem simultaneous_tracking (H J : ℝ → E ≃ₘ[ℝ] E) {K L : Set E}
    (hK : IsCompact K) (hL : IsCompact L)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2))
    (hJ : ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2))
    (hd : ∀ t∈Icc (0:ℝ) 1, Disjoint (H t '' K) (J t '' L)) :
    ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ ∀ t∈Icc (0:ℝ) 1, (∀ x∈K, A t (H 0 x)=H t x) ∧
        (∀ x∈L, A t (J 0 x)=J t x) := by
  have hdis : Disjoint (swept H K) (swept J L) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨a,x⟩,⟨ha,hx⟩,rfl⟩ ⟨⟨b,y⟩,⟨_,hy⟩,he⟩
    have hba : b=a := congrArg Prod.fst he
    subst b
    exact disjoint_left.mp (hd a ha) ⟨x,hx,rfl⟩ ⟨y,hy,congrArg Prod.snd he⟩
  obtain ⟨R,χ,ψ,hχ,hψ,hfirst,hsecond,hout⟩ :=
    cutoffs (compact_swept H hK hH) (compact_swept J hL hJ) hdis
  let G (a b : ℝ) (x : E) := x + localized H χ a b x + localized J ψ a b x
  let P (t : ℝ) : K ⊕ L → E := Sum.elim (fun x => H t x) (fun x => J t x)
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2) :=
    (contDiff_snd.add (smooth_localized H χ hH hχ)).add (smooth_localized J ψ hJ hψ)
  obtain ⟨A,hA,h₀,h⟩ := realize_increments G P hG (fun a x => by simp [G,localized]) R
    (fun a b x hx => by simp [G,localized,(hout (a,x) hx).1,(hout (a,x) hx).2])
    (by
      intro a ha b _ z
      cases z with
      | inl x =>
        have h := hfirst _ ⟨(a,(x:E)),⟨ha,x.property⟩,rfl⟩
        simp [P,G,localized,h.1,h.2]
      | inr x =>
        have h := hsecond _ ⟨(a,(x:E)),⟨ha,x.property⟩,rfl⟩
        simp [P,G,localized,h.1,h.2])
  exact ⟨A,hA,h₀,fun t ht => ⟨fun x hx => h t ht (Sum.inl ⟨x,hx⟩),
    fun x hx => h t ht (Sum.inr ⟨x,hx⟩)⟩⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
