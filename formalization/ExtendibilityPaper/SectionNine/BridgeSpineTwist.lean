import ExtendibilityPaper.SectionNine.BridgeSpineSeparation

/-! Separate the two material ends, carry out a prescribed smooth ambient
loop on one end, then return it. The fillings can coincide initially. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

def turnTime (s : ℝ) := Real.smoothTransition (3*s-1)
def travelTime (s : ℝ) := firstJoinClock s-lastJoinClock s

private theorem travel_nonneg (s : ℝ) : 0≤travelTime s := by
  by_cases h : s≤2/3
  · have z : lastJoinClock s=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simpa [travelTime,z,firstJoinClock] using Real.smoothTransition.nonneg (3*s)
  · have z : firstJoinClock s=1 := Real.smoothTransition.one_of_one_le (by linarith)
    exact sub_nonneg.mpr (z ▸ Real.smoothTransition.le_one _)

private theorem travel_middle {s : ℝ} (hs : s∈Icc (1/3:ℝ) (2/3)) : travelTime s=1 := by
  have l : firstJoinClock s=1 := Real.smoothTransition.one_of_one_le (by linarith [hs.1])
  have r : lastJoinClock s=0 := Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])
  simp [travelTime,l,r]

/-- The left collar follows the supplied loop in a translated position.
Throughout the turn, the moving compact filling is at least D away from
the fixed one. Both collar maps return pointwise to their initial values. -/
theorem separate_turn_return (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) {A B : Set (Ambient d)}
    (hA : IsCompact A) (hB : IsCompact B) (D : ℝ)
    (P : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sP : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P z.1 z.2))
    (P₀ : ∀ x, P 0 x=x) (P₁ : ∀ x, P 1 x=x) :
    ∃ (v₀ : Ambient d) (F : ℝ → ImmersedRegion d M N),
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (F z.1).map z.2) ∧
      (∀ x, (F 0).map x=f.map x) ∧ (∀ t, (F t).boundary=f.boundary) ∧
      (∀ t, EqOn (F t).map (fun x => P (turnTime (slideTime t)) (f.map x)+
        travelTime (slideTime t) • v₀) (j.map ⁻¹' closedBall u a)) ∧
      (∀ t, EqOn (F t).map f.map (j.map ⁻¹' closedBall v a)) ∧
      EqOn (F 1).map f.map (j.map ⁻¹' (closedBall u a ∪ closedBall v a)) ∧
      ∀ s∈Icc (0:ℝ) 1, ∀ x∈A, ∀ y∈B, D≤dist (P s x+v₀) y := by
  obtain ⟨p,q,diff,_,lift⟩ := lift_port_motions j f ij u v hu hv sep hr hra ha model id
  let w := p-q
  let ε := dist p q/4
  have hd : 0<dist p q := dist_pos.mpr diff
  let K := (fun z : ℝ × Ambient d => P z.1 z.2) '' (Icc (0:ℝ) 1 ×ˢ (A ∪ closedBall p ε))
  have compact : IsCompact K :=
    (isCompact_Icc.prod (hA.union (isCompact_closedBall p ε))).image sP.continuous
  obtain ⟨k,hk,far⟩ := far_slide w (sub_ne_zero.mpr diff) compact (hB.union (isCompact_closedBall q ε)) (max D 1)
  let H (t : ℝ) := (P (turnTime t)).trans (capTranslation (travelTime t • (k • w)))
  let J (_ : ℝ) := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  have eval (t : ℝ) (x : Ambient d) : H t x=P (turnTime t) x+travelTime t • (k • w) := rfl
  have ct : ContDiff ℝ ∞ turnTime := by unfold turnTime; fun_prop
  have cm : ContDiff ℝ ∞ travelTime := by unfold travelTime firstJoinClock lastJoinClock; fun_prop
  have sH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) :=
    (sP.comp ((ct.comp contDiff_fst).prodMk contDiff_snd)).add ((cm.comp contDiff_fst).smul contDiff_const)
  have H₀ (x : Ambient d) : H 0 x=x := by
    rw [eval]; norm_num [turnTime,travelTime,firstJoinClock,lastJoinClock,
      Real.smoothTransition.zero_of_nonpos,P₀]
  have dis (t : ℝ) (_ : t∈Icc (0:ℝ) 1) :
      Disjoint (H t '' closedBall p ε) (J t '' closedBall q ε) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    change y=H t x at eq
    by_cases middle : t∈Icc (1/3:ℝ) (2/3)
    · have mem : P (turnTime t) x∈K := ⟨(turnTime t,x),
        ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,Or.inr hx⟩,rfl⟩
      have bound := far _ mem y (Or.inr hy)
      rw [eval,travel_middle middle,one_smul] at eq
      rw [←eq,dist_self] at bound
      linarith [le_max_right D 1]
    · have still : P (turnTime t) x=x := by
        rcases lt_or_ge t (1/3) with ht|ht
        · rw [show turnTime t=0 from Real.smoothTransition.zero_of_nonpos (by linarith),P₀]
        · have late : 2/3<t := lt_of_not_ge (fun h => middle ⟨ht,h⟩)
          rw [show turnTime t=1 from Real.smoothTransition.one_of_one_le (by linarith),P₁]
      let s := travelTime t*k
      have hs : 0 ≤ s := mul_nonneg (travel_nonneg t) hk
      have shift : dist (p+s • w) q=(1+s)*dist p q := by
        rw [dist_eq_norm,show p+s • w-q=(1+s) • w by rw [add_smul,one_smul]; dsimp [w]; abel,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1+s),← dist_eq_norm]
      rw [eval,still,smul_smul] at eq
      change y=x+s • w at eq
      have tri := dist_triangle (p+s • w) y q
      rw [shift,eq,dist_add_right,←eq] at tri
      have h₁ := mem_closedBall.mp hx
      rw [dist_comm] at h₁
      have h₂ := mem_closedBall.mp hy
      dsimp [ε] at h₁ h₂
      nlinarith [mul_nonneg hs hd.le]
  obtain ⟨F,sF,start,bF,left,right⟩ := lift ε (by dsimp [ε]; positivity) H J sH contDiff_snd H₀
    (fun _ => rfl) dis
  refine ⟨k • w,F,sF,start,bF,left,right,?_,?_⟩
  · intro x hx; rcases hx with hx|hx
    · rw [left 1 hx]; change P _ _ + _ • _=_
      have two := Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤2)
      have three := Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤3)
      norm_num [slideTime,turnTime,travelTime,firstJoinClock,lastJoinClock,P₁,two,three]
    · exact right 1 hx
  · intro s hs x hx y hy
    exact (le_max_left D 1).trans (far _ ⟨(s,x),⟨hs,Or.inl hx⟩,rfl⟩ _ (Or.inl hy))

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.separate_turn_return do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
