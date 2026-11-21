import ExtendibilityPaper.SectionNine.BridgeSpineMotion
import ExtendibilityPaper.SectionNine.BridgeFrameMiddleChart

/-! The moving end may start on top of the fixed end. Only the two small
neck attachment neighborhoods must travel disjointly. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

theorem separate_along_ray (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) :
    ∃ w : Ambient d, w≠0 ∧ ∀ k : ℝ, 0≤k → ∃ F : ℝ → ImmersedRegion d M N,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (F z.1).map z.2) ∧
      (∀ x, (F 0).map x=f.map x) ∧ (∀ t, (F t).boundary=f.boundary) ∧
      (∀ t, EqOn (F t).map (fun x => f.map x+(slideTime t*k) • w) (j.map ⁻¹' closedBall u a)) ∧
      ∀ t, EqOn (F t).map f.map (j.map ⁻¹' closedBall v a) := by
  obtain ⟨p,q,diff,_,cover⟩ := lift_port_motions j f ij u v hu hv sep hr hra ha model id
  let w := p-q
  have hd : 0<dist p q := dist_pos.mpr diff
  let ε := dist p q/4
  refine ⟨w,sub_ne_zero.mpr diff,?_⟩
  intro k hk
  let H (t : ℝ) := capTranslation ((t*k) • w)
  let J (_ : ℝ) := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  have separated (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Disjoint (H t '' closedBall p ε) (J t '' closedBall q ε) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    change y=x+(t*k) • w at eq
    have shift : dist (p+(t*k) • w) q=(1+t*k)*dist p q := by
      rw [dist_eq_norm,show p+(t*k) • w-q=(1+t*k) • w by rw [add_smul,one_smul]; dsimp [w]; abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [mul_nonneg ht.1 hk] : 0≤1+t*k),← dist_eq_norm]
    have h := dist_triangle (p+(t*k) • w) y q
    rw [shift,eq,dist_add_right,← eq] at h
    have h' := mem_closedBall.mp hx
    rw [dist_comm] at h'
    have h'' := mem_closedBall.mp hy
    dsimp [ε] at h' h''
    nlinarith [mul_nonneg (mul_nonneg ht.1 hk) hd.le]
  have smoothH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) :=
    contDiff_snd.add ((contDiff_fst.mul contDiff_const).smul contDiff_const)
  exact cover ε (by dsimp [ε]; positivity) H J smoothH contDiff_snd
    (fun x => by change x+(0*k) • w=x; simp) (fun _ => rfl) separated

omit [NeZero d] in
/-- A sufficiently long translation along any given ray separates two
compact sets by a prescribed distance. -/
theorem far_slide (w : Ambient d) (hw : w≠0) {A B : Set (Ambient d)}
    (hA : IsCompact A) (hB : IsCompact B) (D : ℝ) :
    ∃ k : ℝ, 0≤k ∧ ∀ x∈A, ∀ y∈B, D≤dist (x+k • w) y := by
  obtain ⟨c,hc⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨b,hb⟩ := hB.isBounded.subset_closedBall 0
  let k := (|D|+|c|+|b|+1)/‖w‖
  have pos : 0<‖w‖ := norm_pos_iff.mpr hw
  refine ⟨k,by dsimp [k]; positivity,?_⟩
  intro x hx y hy
  have h₁ : ‖x‖≤c := by simpa [mem_closedBall] using hc hx
  have h₂ : ‖y‖≤b := by simpa [mem_closedBall] using hb hy
  have h := norm_sub_le (x+k • w-y) (x-y)
  rw [show x+k • w-y-(x-y)=k • w by abel,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by dsimp [k]; positivity : 0≤k),div_mul_cancel₀ _ pos.ne'] at h
  rw [dist_eq_norm]
  linarith [norm_sub_le x y,le_abs_self D,le_abs_self c,le_abs_self b]

/-- From arbitrary initial overlap the two compact fillings can be taken
to any prescribed terminal separation. Both collars follow their own
rigid motions throughout the regular homotopy of the whole source. -/
theorem separate_filled_ends (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) {A B : Set (Ambient d)}
    (hA : IsCompact A) (hB : IsCompact B) (D : ℝ) :
    ∃ (v₀ : Ambient d) (F : ℝ → ImmersedRegion d M N),
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (F z.1).map z.2) ∧
      (∀ x, (F 0).map x=f.map x) ∧ (∀ t, (F t).boundary=f.boundary) ∧
      (∀ t, EqOn (F t).map (fun x => f.map x+slideTime t • v₀) (j.map ⁻¹' closedBall u a)) ∧
      (∀ t, EqOn (F t).map f.map (j.map ⁻¹' closedBall v a)) ∧
      slideTime 1=1 ∧ ∀ x∈A, ∀ y∈B, D≤dist (x+v₀) y := by
  obtain ⟨w,hw,paths⟩ := separate_along_ray j f ij u v hu hv sep hr hra ha model
  obtain ⟨k,hk,far⟩ := far_slide w hw hA hB D
  obtain ⟨F,smooth,start,boundary,left,right⟩ := paths k hk
  refine ⟨k • w,F,smooth,start,boundary,?_,right,by norm_num [slideTime,lastJoinClock],far⟩
  intro t x hx; rw [left t hx,smul_smul]

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.separate_filled_ends do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
