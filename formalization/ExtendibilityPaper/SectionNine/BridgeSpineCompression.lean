import ExtendibilityPaper.SectionNine.BridgeFrameIncrement
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Compression on the round model of a bridge source. The two protected
balls lie inside a larger ball. Each ambient diffeomorphism restricts to a
self-embedding of the region with the two holes removed. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def repeatMove (f : E ≃ₘ[ℝ] E) : ℕ → E ≃ₘ[ℝ] E
  | 0 => Diffeomorph.refl _ _ ∞
  | n+1 => (repeatMove f n).trans f

/-- Fix the smaller balls pointwise. Inside the larger ball, the final
image is confined to the enlarged ends and an arbitrarily thin neighborhood
of the segment. The deformation is smooth jointly in time and position. -/
theorem compress_round_source (u v : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (sep : 2 ≤ dist u v) {a b ε : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1/2) (hε : 0<ε) :
    ∃ F : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2) ∧
      (∀ x, F 0 x=x) ∧ (∀ t, EqOn (F t) id (closedBall u a ∪ closedBall v a)) ∧
      (∀ t, MapsTo (F t) (closedBall 0 3) (closedBall 0 3)) ∧
      ∀ x∈closedBall (0:E) 3, F 1 x∈closedBall u b ∪ closedBall v b ∨
        ∃ y∈segment ℝ u v, dist (F 1 x) y < ε := by
  let B (p : E) : ContDiffBump p := ⟨a,b,ha,hab⟩
  let base : ContDiffBump (0:E) := ⟨3,4,by norm_num,by norm_num⟩
  let side : ContDiffBump v := ⟨1/2,1,by norm_num,by norm_num⟩
  let χ (x : E) := base x * ((1-B u x)*(1-B v x))
  let P (x : E) := (1-side x) • u + side x • v
  have ch (x : E) : χ x ∈ Icc (0:ℝ) 1 := by
    have mul01 {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : s*t∈Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩
    exact mul01 ⟨base.nonneg,base.le_one⟩ (mul01
      ⟨sub_nonneg.mpr (B u).le_one,sub_le_self _ (B u).nonneg⟩
      ⟨sub_nonneg.mpr (B v).le_one,sub_le_self _ (B v).nonneg⟩)
  have point (x : E) : P x∈segment ℝ u v :=
    ⟨_,_,sub_nonneg.mpr side.le_one,side.nonneg,by ring,rfl⟩
  have ins (x : E) : P x∈closedBall (0:E) 3 :=
    (convex_closedBall (0:E) 3).segment_subset (by simpa using hu.trans (by norm_num : (1:ℝ)≤3))
      (by simpa using hv.trans (by norm_num : (1:ℝ)≤3)) (point x)
  let G (s t : ℝ) (x : E) := x+((t-s)*χ x) • (P x-x)
  have sm : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2) := by
    have hχ : ContDiff ℝ ∞ χ := base.contDiff.mul ((contDiff_const.sub (B u).contDiff).mul
      (contDiff_const.sub (B v).contDiff))
    have hp : ContDiff ℝ ∞ P := ((contDiff_const.sub side.contDiff).smul contDiff_const).add
      (side.contDiff.smul contDiff_const)
    unfold G
    fun_prop
  obtain ⟨δ,hδ,small⟩ := near_diagonal_diffeomorphism G sm (by simp [G]) 4 (by
    intro s t x hx
    have ho : base x=0 := base.zero_of_le_dist (by simpa [base] using hx.le)
    simp [G,χ,ho])
  let k := min δ (1/2)
  have hk : 0<k := lt_min hδ (by norm_num)
  have hk1 : k≤1 := (min_le_right _ _).trans (by norm_num)
  let clock (t : ℝ) := k * Real.smoothTransition t
  have ct (t : ℝ) : clock t∈Icc (0:ℝ) k :=
    ⟨mul_nonneg hk.le (Real.smoothTransition.nonneg _),mul_le_of_le_one_right hk.le (Real.smoothTransition.le_one _)⟩
  choose D act using fun t : ℝ => small 0 (by constructor <;> norm_num) (clock t)
    (by simpa [abs_of_nonneg (ct t).1] using (ct t).2.trans (min_le_left δ (1/2)))
  have step (t : ℝ) (x : E) : D t x=(1-clock t*χ x) • x+(clock t*χ x) • P x := by
    rw [act]; simp only [G,sub_zero,smul_sub,sub_smul,one_smul]; abel
  have coef (t : ℝ) (x : E) : clock t*χ x∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (ct t).1 (ch x).1,(mul_le_of_le_one_right (ct t).1 (ch x).2).trans ((ct t).2.trans hk1)⟩
  have maps (t : ℝ) : MapsTo (D t) (closedBall 0 3) (closedBall 0 3) := by
    intro x hx
    rw [step]
    exact convex_closedBall _ _ hx (ins x) (sub_nonneg.mpr (coef t x).2) (coef t x).1 (by ring)
  let ends (r : ℝ) := closedBall u r ∪ closedBall v r
  have fixed (t : ℝ) (x : E) (hx : x∈ends a) : D t x=x := by
    rcases hx with h|h
    · simp [step,χ,(B u).one_of_mem_closedBall h]
    · simp [step,χ,(B v).one_of_mem_closedBall h]
  have stay (x : E) (hx : x∈ends b) : D 1 x∈ends b := by
    rw [step]
    rcases hx with h|h
    · have far : 1≤dist x v := by linarith [dist_triangle u x v, dist_comm u x, mem_closedBall.mp h]
      have he : P x=u := by simp [P,side.zero_of_le_dist (show side.rOut≤dist x v from far)]
      rw [he]
      exact Or.inl (convex_closedBall _ _ h (mem_closedBall_self (ha.trans hab).le)
        (sub_nonneg.mpr (coef 1 x).2) (coef 1 x).1 (by ring))
    · have he : P x=v := by simp [P,side.one_of_mem_closedBall (mem_closedBall.mpr ((mem_closedBall.mp h).trans hb.le))]
      rw [he]
      exact Or.inr (convex_closedBall _ _ h (mem_closedBall_self (ha.trans hab).le)
        (sub_nonneg.mpr (coef 1 x).2) (coef 1 x).1 (by ring))
  have active (x : E) (hx : x∈closedBall (0:E) 3) (out : x∉ends b) :
      D 1 x=(1-k) • x+k • P x := by
    have h₁ := (B u).zero_of_le_dist (le_of_not_ge (fun h => out (Or.inl (mem_closedBall.mpr h))))
    have h₂ := (B v).zero_of_le_dist (le_of_not_ge (fun h => out (Or.inr (mem_closedBall.mpr h))))
    simp [step,χ,clock,base.one_of_mem_closedBall hx,h₁,h₂]
  have iterMap (t : ℝ) (n : ℕ) : MapsTo (repeatMove (D t) n) (closedBall 0 3) (closedBall 0 3) := by
    induction n with
    | zero => exact fun _ hx => hx
    | succ n ih => exact (maps t).comp ih
  have estimate (n : ℕ) (x : E) (hx : x∈closedBall (0:E) 3) :
      repeatMove (D 1) n x∈ends b ∨ ∃ y∈segment ℝ u v,
        dist (repeatMove (D 1) n x) y ≤ (1-k)^n*4 := by
    induction n with
    | zero =>
      refine Or.inr ⟨u,left_mem_segment ℝ u v,?_⟩
      simpa [repeatMove] using (dist_triangle x 0 u).trans
        (show dist x 0+dist 0 u≤4 by rw [dist_zero_left]; linarith [mem_closedBall.mp hx])
    | succ n ih =>
      let z := repeatMove (D 1) n x
      change D 1 z∈ends b ∨ _
      by_cases hz : z∈ends b
      · exact Or.inl (stay z hz)
      obtain ⟨y,hy,err⟩ := ih.resolve_left hz
      refine Or.inr ⟨(1-k) • y+k • P z,convex_segment u v hy (point z) (sub_nonneg.mpr hk1) hk.le (by ring),?_⟩
      change dist (D 1 z) _ ≤ _
      rw [active z (iterMap 1 n hx) hz,dist_add_right,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hk1)]
      have e := mul_le_mul_of_nonneg_left err (sub_nonneg.mpr hk1)
      rw [dist_eq_norm] at e
      exact e.trans_eq (by ring)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0<ε/4 by positivity) (show 1-k<1 by linarith)
  have sd : ContDiff ℝ ∞ (fun z : ℝ × E => D z.1 z.2) := by
    have sc : ContDiff ℝ ∞ clock := contDiff_const.mul Real.smoothTransition.contDiff
    simp_rw [act]
    exact sm.comp (((contDiff_const (c:=0)).prodMk (sc.comp contDiff_fst)).prodMk contDiff_snd)
  have sn (m : ℕ) : ContDiff ℝ ∞ (fun z : ℝ × E => repeatMove (D z.1) m z.2) := by
    induction m with
    | zero => exact contDiff_snd
    | succ m ih => exact sd.comp (contDiff_fst.prodMk ih)
  have id₀ (m : ℕ) (x : E) : repeatMove (D 0) m x=x := by
    induction m with
    | zero => rfl
    | succ m ih => change D 0 (repeatMove (D 0) m x)=x; rw [ih,step]; simp [clock]
  have fixn (t : ℝ) (m : ℕ) (x : E) (hx : x∈ends a) : repeatMove (D t) m x=x := by
    induction m with
    | zero => rfl
    | succ m ih => change D t (repeatMove (D t) m x)=x; rw [ih]; exact fixed t x hx
  refine ⟨fun t => repeatMove (D t) n,sn n,id₀ n,fun t x hx => fixn t n x hx,fun t => iterMap t n,?_⟩
  intro x hx
  exact (estimate n x hx).imp_right (fun ⟨y,hy,e⟩ => ⟨y,hy,e.trans_lt (by linarith)⟩)


/-- The free boundary is the sphere of radius three. The two boundary
spheres of the deleted balls are the labeled bridge ends. -/
def roundSource (u v : E) (r : ℝ) : Set E :=
  closedBall 0 3 \ (ball u r ∪ ball v r)

/-- The collars and the portion of the joining segment in the source form
a spine: every neighborhood contains the image of a smooth compression
that is the identity on both collars throughout. -/
theorem compress_round_source_into (u v : E) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (sep : 2≤dist u v) {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (U : Set E) (openU : IsOpen U)
    (contains : roundSource u v r ∩ (closedBall u a ∪ closedBall v a ∪ segment ℝ u v) ⊆ U) :
    ∃ F : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2) ∧
      (∀ x, F 0 x=x) ∧ (∀ t, EqOn (F t) id (closedBall u a ∪ closedBall v a)) ∧
      (∀ t, MapsTo (F t) (roundSource u v r) (roundSource u v r)) ∧
      MapsTo (F 1) (roundSource u v r) U := by
  let W := roundSource u v r
  let K := closedBall u a ∪ closedBall v a ∪ segment ℝ u v
  have closedW : IsClosed W := isClosed_closedBall.inter (isOpen_ball.union isOpen_ball).isClosed_compl
  have cs : IsCompact (segment ℝ u v) := by
    rw [segment_eq_image]
    apply isCompact_Icc.image
    fun_prop
  have compactK : IsCompact K := ((isCompact_closedBall u a).union (isCompact_closedBall v a)).union cs
  have large : K ⊆ U ∪ Wᶜ := by
    intro x hx
    by_cases h : x∈W
    · exact Or.inl (contains ⟨h,hx⟩)
    · exact Or.inr h
  obtain ⟨ε,hε,fit⟩ := compactK.exists_cthickening_subset_open (openU.union closedW.isOpen_compl) large
  let b := a + min ε ((1/2-a)/2)
  have hsmall : 0<min ε ((1/2-a)/2) := lt_min hε (by linarith)
  have ab : a<b := by dsimp [b]; linarith
  have bl : b<1/2 := by dsimp [b]; linarith [min_le_right ε ((1/2-a)/2)]
  obtain ⟨F,smooth,start,fix,outer,squeeze⟩ := compress_round_source u v hu hv sep (hr.trans hra) ab bl hε
  have stay (t : ℝ) : MapsTo (F t) W W := by
    intro x hx
    refine ⟨outer t hx.1,fun bad => hx.2 ?_⟩
    have small : F t x∈closedBall u a ∪ closedBall v a := bad.imp
      (fun h => mem_closedBall.mpr ((mem_ball.mp h).trans hra).le)
      (fun h => mem_closedBall.mpr ((mem_ball.mp h).trans hra).le)
    have eq : F t x=x := (F t).injective (fix t small)
    simpa only [eq] using bad
  refine ⟨F,smooth,start,fix,stay,fun x hx => ?_⟩
  apply (fit _).resolve_right (not_not.mpr (stay 1 hx))
  have inflate (p : E) (sub : closedBall p a ⊆ K) : closedBall p b ⊆ cthickening ε K := by
    apply Subset.trans _ (cthickening_subset_of_subset ε sub)
    rw [cthickening_closedBall hε.le (hr.trans hra).le]
    exact closedBall_subset_closedBall (by dsimp [b]; linarith [min_le_left ε ((1/2-a)/2)])
  rcases squeeze x hx.1 with (h|h)|⟨y,hy,close⟩
  · exact inflate u (fun _ h => Or.inl (Or.inl h)) h
  · exact inflate v (fun _ h => Or.inl (Or.inr h)) h
  · exact mem_cthickening_of_dist_le _ _ _ K (Or.inr hy) close.le

end ExtendibilityPaper.SectionNine.BridgeSpine
