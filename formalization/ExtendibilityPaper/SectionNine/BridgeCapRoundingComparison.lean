import ExtendibilityPaper.Geometry.CompactTranslationIsotopy

/-! Compare graph roundings by changes of coordinates supported near the
moving graph. Only the size of the vertical displacement controls the
fiberwise inverse. The graph slopes can be arbitrary. -/
noncomputable section
open Set Metric Function
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem graph_step {w : ℝ} (hw : 0 < w) :
    ∃ a : ℝ, 0 < a ∧ ∀ (f g : X → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ x, |g x-f x| ≤ a) →
      ∃ D : (X × ℝ) ≃ₘ[ℝ] (X × ℝ),
        (∀ x t, (D (x,t)).1 = x) ∧ (∀ x, StrictMono (fun t => (D (x,t)).2)) ∧
        (∀ x, D (x,f x) = (x,g x)) ∧
        ∀ x t, (g x=f x ∨ w ≤ |t-f x|) → D (x,t) = (x,t) := by
  let χ : ContDiffBump (0:ℝ) := ⟨w/2,w,by linarith,by linarith⟩
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    χ.hasCompactSupport (χ.contDiff : ContDiff ℝ ∞ χ) (by simp)
  let a : ℝ := (2*(1+(K:ℝ)))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,ha,?_⟩
  intro f g sf sg small
  let H (x : X) (t : ℝ) := t + (g x-f x)*χ (t-f x)
  have slope (x : X) : |g x-f x| *(K:ℝ) ≤ 1/2 := by
    calc
      _ ≤ a*(1+(K:ℝ)) := mul_le_mul (small x) (by linarith) K.coe_nonneg ha.le
      _ = 1/2 := by dsimp [a]; field_simp
  have dev (x : X) : LipschitzWith (1/2) (fun t => H x t-t) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    simp only [H,add_sub_cancel_left,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    calc
      _ = |g x-f x| * dist (χ (t-f x)) (χ (u-f x)) := by
        rw [Real.dist_eq,←mul_sub,abs_mul,Real.dist_eq]
      _ ≤ |g x-f x| *((K:ℝ)*dist t u) := mul_le_mul_of_nonneg_left
        (by simpa only [dist_sub_right] using lip.dist_le_mul (t-f x) (u-f x)) (abs_nonneg _)
      _ ≤ (1/2:ℝ)*dist t u := by rw [←mul_assoc]; gcongr; exact slope x
  have joint : ContDiff ℝ ∞ (fun p : X × ℝ => H p.1 p.2) :=
    contDiff_snd.add (((sg.sub sf).comp contDiff_fst).mul
      (χ.contDiff.comp (contDiff_snd.sub (sf.comp contDiff_fst))))
  let L (x : X) := perturbationDiffeomorph (H x) (by norm_num : (1/2:ℝ≥0)<1) (dev x)
    (joint.comp (contDiff_const.prodMk contDiff_id))
  let D := SmoothDiffeomorphFamilyInverse.totalDiffeomorph L joint
  refine ⟨D,fun _ _ => rfl,?_,?_,?_⟩
  · intro x t u h
    change H x t < H x u
    have d := (dev x).dist_le_mul t u
    rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr h)] at d
    have up := (abs_le.mp d).2
    norm_num at up
    linarith
  · intro x
    change (x,H x (f x)) = _
    have one : χ 0=1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    simp [H,one]
  · intro x t h
    change (x,H x t) = _
    rcases h with same|outside
    · simp [H,same]
    · have zero : χ (t-f x)=0 := χ.zero_of_le_dist (by
        change w ≤ dist (t-f x) 0; simpa only [dist_zero_right,Real.norm_eq_abs] using outside)
      simp [H,zero]

/-- Two smooth seam profiles of bounded vertical difference are related by a
global smooth diffeomorphism on the product chart. It carries the region on
each side to the corresponding region and fixes everything off an arbitrarily
thin neighborhood of the vertical segments between the profiles. -/
theorem compare_seam_graphs (f g : X → ℝ) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (M : ℝ) (bounded : ∀ x, |g x-f x| ≤ M) {w : ℝ} (hw : 0 < w) :
    ∃ D : (X × ℝ) ≃ₘ[ℝ] (X × ℝ),
      (∀ x t, (D (x,t)).1=x) ∧ (∀ x, D (x,f x)=(x,g x)) ∧
      (∀ x t, ((D (x,t)).2 ≤ g x ↔ t ≤ f x) ∧ ((D (x,t)).2 < g x ↔ t < f x)) ∧
      ∀ x t, (f x=g x ∨ t ≤ min (f x) (g x)-w ∨ max (f x) (g x)+w ≤ t) →
        D (x,t)=(x,t) := by
  obtain ⟨a,ha,step⟩ := graph_step (X:=X) hw
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (M/a))
  have posN : 0 < (N:ℝ) := (le_max_left _ _).trans_lt hN
  have gap : M ≤ (N:ℝ)*a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hN.le)
  let inc (x : X) := (g x-f x)/N
  let F (j : ℕ) (x : X) := f x + (j:ℝ)*inc x
  have sF (j : ℕ) : ContDiff ℝ ∞ (F j) := sf.add
    (contDiff_const.mul ((sg.sub sf).div_const N))
  have diff (j : ℕ) (x : X) : F (j+1) x-F j x=inc x := by simp [F]; ring
  have small (j : ℕ) (x : X) : |F (j+1) x-F j x| ≤ a := by
    rw [diff]
    dsimp only [inc]
    rw [abs_div,abs_of_pos posN,div_le_iff₀ posN,mul_comm a]
    exact (bounded x).trans gap
  let fixed (x : X) (t : ℝ) := f x=g x ∨ t ≤ min (f x) (g x)-w ∨ max (f x) (g x)+w ≤ t
  have protect (j : ℕ) (hj : j ≤ N) (x : X) (t : ℝ) (ht : fixed x t) :
      F (j+1) x=F j x ∨ w ≤ |t-F j x| := by
    rcases ht with eq|lo|hi
    · left
      simp [F,inc,eq]
    all_goals right
    all_goals
      have cj : 0 ≤ (j:ℝ)/N := div_nonneg (Nat.cast_nonneg _) posN.le
      have cj' : (j:ℝ)/N ≤ 1 := (div_le_one posN).mpr (by exact_mod_cast hj)
      have form : F j x=(1-(j:ℝ)/N)*f x + ((j:ℝ)/N)*g x := by dsimp [F,inc]; ring
      have middle : F j x ∈ uIcc (f x) (g x) := by
        rw [form]
        exact convex_uIcc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr cj') cj (by ring)
      have low := middle.1
      have high := middle.2
      change min _ _ ≤ F j x at low
      change F j x ≤ max _ _ at high
    · exact (neg_le_abs (t-F j x)).trans' (by linarith)
    · exact (le_abs_self _).trans' (by linarith)
  have run (j : ℕ) (hj : j ≤ N) :
      ∃ D : (X × ℝ) ≃ₘ[ℝ] (X × ℝ),
        (∀ x t, (D (x,t)).1=x) ∧ (∀ x, StrictMono (fun t => (D (x,t)).2)) ∧
        (∀ x, D (x,f x)=(x,F j x)) ∧ ∀ x t, fixed x t → D (x,t)=(x,t) := by
    induction j with
    | zero =>
      exact ⟨Diffeomorph.refl _ _ ∞,fun _ _ => rfl,fun _ => strictMono_id,
        fun x => by simp [F],fun _ _ _ => rfl⟩
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨A,ax,am,ap,af⟩ := ih hj'
      obtain ⟨B,bx,bm,bp,bf⟩ := step _ _ (sF j) (sF _) (small j)
      have comp (x : X) (t : ℝ) : A (x,t)=(x,(A (x,t)).2) := Prod.ext (ax x t) rfl
      refine ⟨A.trans B,fun x t => ?_,fun x t u lt => ?_,fun x => ?_,fun x t ht => ?_⟩
      · change (B (A (x,t))).1 = x
        rw [comp x t,bx]
      · change (B (A (x,t))).2 < (B (A (x,u))).2
        rw [comp x t,comp x u]
        exact bm x (am x lt)
      · change B (A (x,f x))=_
        rw [ap,bp]
      · change B (A (x,t))=_
        rw [af x t ht,bf x t (protect j hj' x t ht)]
  obtain ⟨D,dx,dm,dp,df⟩ := run N le_rfl
  have finalF (x : X) : F N x=g x := by dsimp [F,inc]; field_simp; ring
  simp only [finalF] at dp
  refine ⟨D,dx,dp,?_,df⟩
  intro x t
  have center : (D (x,f x)).2=g x := congrArg Prod.snd (dp x)
  rw [←center]
  exact ⟨(dm x).le_iff_le,(dm x).lt_iff_lt⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
