import ExtendibilityPaper.SectionNine.MergingReadoutSeedTransversal
import ExtendibilityPaper.SectionNine.MergingReadoutSeedWidth

/-! Separated pairs and the lens family. If every point of `K` is at
distance at least `ξ` from every point of `G`, the transversality margin of
the two constraints `infDist · K ≤ h` and `m ≤ infDist · G` is explicit:
the nearest points `k`, `g` of a doubly active point `y` satisfy
`dist k g ^ 2 = dist y k ^ 2 + dist y g ^ 2 - 2 ⟪y - k, y - g⟫`, so the
lower bound `ξ ≤ dist k g` bounds the inner product away from the product
of the distances whenever `|h - m|` is smaller than `ξ`. In particular the
radii may cross `h = m`. The family of these sets over an interval of `h`
is a reach path, and roundifiability of the regularized neighborhoods is
the same at both ends. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Separation gives transversality.** -/
theorem TransversePair.of_separated {K G : Set E} {R h m ε μ ξ : ℝ} (hK : IsCompact K)
    (hG : IsCompact G) (neK : K.Nonempty) (neG : G.Nonempty) (hR : 0 < R)
    (reachK : HasReach K R) (reachG : HasReach G R) (hh : 0 < h) (hhR : h ≤ R/2) (hm : 0 < m)
    (hmR : m ≤ R/4) (hε : 0 < ε) (hεh : ε ≤ h/2) (hεm : ε ≤ m/2) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hξ : 0 ≤ ξ) (sep : ∀ k∈K, ∀ g∈G, ξ ≤ dist k g)
    (bound : (|h-m|+2*ε)^2+4*μ^2*((h+ε)*(m+ε)) ≤ ξ^2) : TransversePair K G R h m ε μ := by
  refine ⟨hK,hG,neK,neG,hR,reachK,reachG,hh,hhR,hm,hmR,hε,hεh,hεm,hμ,hμ1,?_⟩
  intro y k g hk hg ek eg bK bG
  rw [←ek] at bK
  rw [←eg] at bG
  set a := dist y k
  set b := dist y g
  have a0 : 0 ≤ a := dist_nonneg
  have b0 : 0 ≤ b := dist_nonneg
  obtain ⟨aK,Ka⟩ := abs_le.mp bK
  obtain ⟨bG',Gb⟩ := abs_le.mp bG
  have sq : ξ^2 ≤ dist k g^2 := pow_le_pow_left₀ hξ (sep k hk g hg) 2
  have expand : dist k g^2=a^2+b^2-2*⟪y-k,y-g⟫_ℝ := by
    rw [dist_eq_norm k g,show k-g=(y-g)-(y-k) by abel,norm_sub_sq_real,←dist_eq_norm,
      ←dist_eq_norm,real_inner_comm]
    ring
  have diff : |a-b| ≤ |h-m|+2*ε :=
    abs_le.mpr ⟨by linarith [neg_abs_le (h-m)],by linarith [le_abs_self (h-m)]⟩
  have sqab : (a-b)^2 ≤ (|h-m|+2*ε)^2 := by
    rw [←sq_abs (a-b)]
    exact pow_le_pow_left₀ (abs_nonneg _) diff 2
  have prod : a*b ≤ (h+ε)*(m+ε) := mul_le_mul (by linarith) (by linarith) b0 (by linarith)
  have μprod : 4*μ^2*(a*b) ≤ 4*μ^2*((h+ε)*(m+ε)) :=
    mul_le_mul_of_nonneg_left prod (by positivity)
  have e2 : (a-b)^2=a^2-2*(a*b)+b^2 := by ring
  have : (1-2*μ^2)*(a*b)=a*b-2*μ^2*(a*b) := by ring
  rw [this]
  linarith

/-- Hausdorff closeness for all parameter differences from closeness for
small ones. -/
theorem subset_cthickening_of_local {B : ℝ → Set E} {L τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ)
    (loc : ∀ t∈Icc (0:ℝ) 1, ∀ t'∈Icc (0:ℝ) 1, t ≤ t' → t'-t ≤ τ →
      B t ⊆ cthickening (L*(t'-t)) (B t'))
    {t t' : ℝ} (ht : t∈Icc (0:ℝ) 1) (ht' : t'∈Icc (0:ℝ) 1) (le : t ≤ t') :
    B t ⊆ cthickening (L*(t'-t)) (B t') := by
  apply PositiveStepPropagation.propagate (P:=fun u => B t ⊆ cthickening (L*(u-t)) (B u)) le hτ
  · rw [sub_self,mul_zero]
    exact self_subset_cthickening _
  · intro a ha b hb ab small prev
    have ha' : a∈Icc (0:ℝ) 1 := ⟨ht.1.trans ha.1,ha.2.trans ht'.2⟩
    have hb' : b∈Icc (0:ℝ) 1 := ⟨ht.1.trans hb.1,hb.2.trans ht'.2⟩
    refine prev.trans ((cthickening_subset_of_subset _ (loc a ha' b hb' ab small)).trans ?_)
    refine (cthickening_cthickening_subset (mul_nonneg hL (sub_nonneg.mpr ha.1))
      (mul_nonneg hL (sub_nonneg.mpr ab)) _).trans ?_
    rw [show L*(a-t)+L*(b-a)=L*(b-t) by ring]

theorem isCompact_lens {K G : Set E} (hK : IsCompact K) (neK : K.Nonempty) (h m : ℝ) :
    IsCompact {x : E | infDist x K ≤ h ∧ m ≤ infDist x G} := by
  have closed : IsClosed {x : E | infDist x K ≤ h ∧ m ≤ infDist x G} :=
    (isClosed_le (continuous_infDist_pt K) continuous_const).inter
      (isClosed_le continuous_const (continuous_infDist_pt G))
  apply (hK.cthickening (r:=h)).of_isClosed_subset closed
  rintro x ⟨hx,-⟩
  obtain ⟨k,hk,e⟩ := hK.exists_infDist_eq_dist neK x
  exact mem_cthickening_of_dist_le x k h K hk (by rw [←e]; exact hx)

end General

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Hausdorff closeness along the lens family. -/
theorem lens_close {K G : Set (Ambient d)} {R m ε μ h₀ h₁ : ℝ} (hh : h₀ ≤ h₁)
    (T : ∀ h∈Icc h₀ h₁, TransversePair K G R h m ε μ) {t t' : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (ht' : t'∈Icc (0:ℝ) 1) (le : t ≤ t') :
    {x : Ambient d | infDist x K ≤ h₀+t'*(h₁-h₀) ∧ m ≤ infDist x G} ⊆
      cthickening (4*(h₁-h₀)/μ*(t'-t))
        {x : Ambient d | infDist x K ≤ h₀+t*(h₁-h₀) ∧ m ≤ infDist x G} := by
  have T₀ := T h₀ ⟨le_rfl,hh⟩
  have hμ := T₀.hμ
  have hm := T₀.hm
  have gap : 0 ≤ h₁-h₀ := sub_nonneg.mpr hh
  have level (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : h₀+t*(h₁-h₀)∈Icc h₀ h₁ :=
    ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  have hL : 0 ≤ 4*(h₁-h₀)/μ := by positivity
  let δ₀ := min (ε/2) (min (μ^2*h₀/32) (μ^2*m/8))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos T₀.hε)
    (lt_min (by have := T₀.hh; positivity) (by positivity))
  let τ := δ₀/(h₁-h₀+1)
  have hτ : 0 < τ := div_pos hδ₀ (by linarith)
  have τgap : τ*(h₁-h₀) ≤ δ₀ := by
    simp only [τ]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith
  have loc : ∀ u∈Icc (0:ℝ) 1, ∀ u'∈Icc (0:ℝ) 1, u ≤ u' → u'-u ≤ τ →
      (fun v : ℝ => {x : Ambient d | infDist x K ≤ h₀+(1-v)*(h₁-h₀) ∧ m ≤ infDist x G}) u ⊆
        cthickening (4*(h₁-h₀)/μ*(u'-u))
          ((fun v : ℝ => {x : Ambient d | infDist x K ≤ h₀+(1-v)*(h₁-h₀) ∧ m ≤ infDist x G})
            u') := by
    rintro u hu u' hu' le small y ⟨hy,hG⟩
    have Tu := T (h₀+(1-u')*(h₁-h₀)) (level (1-u') ⟨by linarith [hu'.2],by linarith [hu'.1]⟩)
    have δ0 : 0 ≤ (u'-u)*(h₁-h₀) := mul_nonneg (sub_nonneg.mpr le) gap
    have δle : (u'-u)*(h₁-h₀) ≤ δ₀ := (mul_le_mul_of_nonneg_right small gap).trans τgap
    have low : h₀ ≤ h₀+(1-u')*(h₁-h₀) := (level (1-u')
      ⟨by linarith [hu'.2],by linarith [hu'.1]⟩).1
    obtain ⟨y',hy',near⟩ := Tu.exists_near (y:=y) δ0 (δle.trans (min_le_left _ _))
      ((δle.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (by
        have := mul_le_mul_of_nonneg_left low (sq_nonneg μ)
        linarith))
      (δle.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hy.trans (le_of_eq (by ring))) (by linarith)
    apply mem_cthickening_of_dist_le y y' _ _ hy'
    refine near.trans (le_of_eq ?_)
    field_simp
  have key := subset_cthickening_of_local hL hτ loc (t:=1-t') (t':=1-t)
    ⟨by linarith [ht'.2],by linarith [ht'.1]⟩ ⟨by linarith [ht.2],by linarith [ht.1]⟩
    (by linarith)
  simp only [sub_sub_cancel] at key
  rwa [show 1-t-(1-t')=t'-t by ring] at key

omit [NeZero d] in
/-- **The lens family is a reach path.** -/
theorem lens_reachPath {K G : Set (Ambient d)} {R m ε μ h₀ h₁ ρ : ℝ} (hh : h₀ ≤ h₁)
    (T : ∀ h∈Icc h₀ h₁, TransversePair K G R h m ε μ)
    (ne : {x : Ambient d | infDist x K ≤ h₀ ∧ m ≤ infDist x G}.Nonempty) (hρ : 0 < ρ)
    (hρμ : ρ ≤ μ*m/16) (hρR : ρ ≤ R/4) (hρε : 4*ρ^2 ≤ m*ε) (hρh : 64*ρ^2 ≤ μ^2*m*h₀)
    (hρm : 16*ρ^2 ≤ μ^2*m^2) :
    ReachPath (fun t => {x : Ambient d | infDist x K ≤ h₀+t*(h₁-h₀) ∧ m ≤ infDist x G}) ρ
      (4*(h₁-h₀)/μ) := by
  have T₀ := T h₀ ⟨le_rfl,hh⟩
  have hμ := T₀.hμ
  have hm := T₀.hm
  have gap : 0 ≤ h₁-h₀ := sub_nonneg.mpr hh
  have level (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : h₀+t*(h₁-h₀)∈Icc h₀ h₁ :=
    ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  have mono {t t' : ℝ} (le : t ≤ t') :
      {x : Ambient d | infDist x K ≤ h₀+t*(h₁-h₀) ∧ m ≤ infDist x G} ⊆
        {x : Ambient d | infDist x K ≤ h₀+t'*(h₁-h₀) ∧ m ≤ infDist x G} := by
    rintro x ⟨hx,hG⟩
    exact ⟨hx.trans (by nlinarith),hG⟩
  refine ⟨fun t _ => isCompact_lens T₀.compactK T₀.neK _ _,
    fun t ht => ne.mono (fun x hx => ⟨hx.1.trans (by nlinarith [ht.1]),hx.2⟩),
    fun t ht => (T _ (level t ht)).hasReach hρ hρμ hρR hρε
      (hρh.trans (mul_le_mul_of_nonneg_left (level t ht).1 (by positivity))) hρm,
    by positivity,fun t _ t' _ le => Or.inl (mono le),?_⟩
  intro t ht t' ht' le
  exact ⟨(mono le).trans (self_subset_cthickening _),lens_close hh T ht ht' le⟩

/-- **Roundifiability across the lens family**, in particular across equal
radii. -/
theorem lens_roundifiable_iff {K G : Set (Ambient d)} {R m ε μ h₀ h₁ ρ w η : ℝ}
    (hh : h₀ ≤ h₁) (T : ∀ h∈Icc h₀ h₁, TransversePair K G R h m ε μ)
    (ne : {x : Ambient d | infDist x K ≤ h₀ ∧ m ≤ infDist x G}.Nonempty) (hρ : 0 < ρ)
    (hρμ : ρ ≤ μ*m/16) (hρR : ρ ≤ R/4) (hρε : 4*ρ^2 ≤ m*ε) (hρh : 64*ρ^2 ≤ μ^2*m*h₀)
    (hρm : 16*ρ^2 ≤ μ^2*m^2) (hw : 0 < w) (hwρ : w ≤ ρ/8) (hη : 0 < η) (hηw : η ≤ w/16384)
    (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable
        (smoothDistanceSublevel {x : Ambient d | infDist x K ≤ h₀ ∧ m ≤ infDist x G} w η hη)
        {z | smoothDistance {x : Ambient d | infDist x K ≤ h₀ ∧ m ≤ infDist x G} η hη z < w}
        c ↔
      SmoothRoundIsotopy.Roundifiable
        (smoothDistanceSublevel {x : Ambient d | infDist x K ≤ h₁ ∧ m ≤ infDist x G} w η hη)
        {z | smoothDistance {x : Ambient d | infDist x K ≤ h₁ ∧ m ≤ infDist x G} η hη z < w}
        c := by
  have key := (lens_reachPath hh T ne hρ hρμ hρR hρε hρh hρm).roundifiable_iff hw hwρ hη hηw c
  simp only [zero_mul,add_zero,one_mul,add_sub_cancel] at key
  exact key

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TransversePair.of_separated
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.lens_close
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.lens_reachPath
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.lens_roundifiable_iff
