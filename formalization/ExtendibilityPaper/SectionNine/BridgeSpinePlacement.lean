import ExtendibilityPaper.SectionNine.BridgeSpineMotion
import ExtendibilityPaper.SectionNine.BridgeFrameMiddleChart
import ExtendibilityPaper.SectionNine.BridgeFrameSphereRotation

/-! Independent placements of the two collars lift to a regular homotopy
on the round source. A temporary translation avoids collisions of the
two material port points; the translation vanishes at both endpoints. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame

private theorem avoid_zero {d : ℕ} (hd : 2≤d) (x y : Ambient d) (hx : x≠0) (hy : y≠0) :
    ∃ n : ℝ → Ambient d, ContDiff ℝ ∞ n ∧ n 0=x ∧ n 1=y ∧ ∀ t, n t≠0 := by
  let k := ‖y‖/‖x‖
  have hk : 0<k := div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)
  have norm : ‖x‖=‖k⁻¹ • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    dsimp [k]; field_simp [norm_ne_zero_iff.mpr hy,norm_ne_zero_iff.mpr hx]
  obtain ⟨A,sA,A₀,A₁⟩ := smooth_sphere_rotation (E:=Ambient d) (by simpa [Ambient] using hd) x _ norm
  let c (t : ℝ) := (1-Real.smoothTransition t)+Real.smoothTransition t*k
  have sc : ContDiff ℝ ∞ c := (contDiff_const.sub Real.smoothTransition.contDiff).add
    (Real.smoothTransition.contDiff.mul contDiff_const)
  have pos (t : ℝ) : 0<c t := by
    dsimp [c]
    rcases (Real.smoothTransition.nonneg t).eq_or_lt with he|hp
    · rw [←he]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one t)) (mul_pos hp hk)
  refine ⟨fun t => c t • A t x,sc.smul (sA.comp (contDiff_id.prodMk contDiff_const)),
    by simp [c,A₀],by simp [c,A₁,smul_smul,hk.ne'],?_⟩
  intro t
  exact smul_ne_zero (pos t).ne' (by simpa using (A t).injective.ne hx)

private theorem uniform_port_balls {d : ℕ} (P Q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sP : Continuous (fun z : ℝ × Ambient d => P z.1 z.2))
    (sQ : Continuous (fun z : ℝ × Ambient d => Q z.1 z.2))
    (p q : Ambient d) (apart : ∀ t∈Icc (0:ℝ) 1, P t p≠Q t q) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, Disjoint (P t '' closedBall p ε) (Q t '' closedBall q ε) := by
  let U := {z : ℝ × (Ambient d × Ambient d) | P z.1 z.2.1≠Q z.1 z.2.2}
  have oU : IsOpen U := isOpen_ne_fun (sP.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (sQ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have inc : Icc (0:ℝ) 1 ×ˢ {(p,q)} ⊆ U := by rintro ⟨t,z⟩ ⟨ht,hz⟩; rw [mem_singleton_iff] at hz; change z=(p,q) at hz; subst z; exact apart t ht
  obtain ⟨V,W,_,oW,iV,iW,inU⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton oU inc
  obtain ⟨ε,hε,fit⟩ := Metric.mem_nhds_iff.mp (oW.mem_nhds (iW (mem_singleton _)))
  refine ⟨ε/2,half_pos hε,?_⟩
  intro t ht; apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have inW : (x,y)∈W := fit (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact
    ⟨(mem_closedBall.mp hx).trans_lt (half_lt_self hε),(mem_closedBall.mp hy).trans_lt (half_lt_self hε)⟩)
  exact (show P t x≠Q t y from @inU (t,(x,y)) ⟨iV ht,inW⟩) eq.symm

variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Realize arbitrary independent ambient endpoint maps from isotopies of
the two collars. The correction is an ordinary translation of the first
collar only. Its smooth displacement is zero at both endpoints. -/
theorem place_both_collars (hd : 2≤d) (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) (P Q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sP : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P z.1 z.2))
    (sQ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => Q z.1 z.2))
    (P₀ : ∀ x, P 0 x=x) (Q₀ : ∀ x, Q 0 x=x) :
    ∃ (v₀ : ℝ → Ambient d) (F : ℝ → ImmersedRegion d M N),
      ContDiff ℝ ∞ v₀ ∧ v₀ 0=0 ∧ v₀ 1=0 ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (F z.1).map z.2) ∧
      (∀ x, (F 0).map x=f.map x) ∧ (∀ t, (F t).boundary=f.boundary) ∧
      (∀ t, EqOn (F t).map (fun x => P (slideTime t) (f.map x)+v₀ (slideTime t))
        (j.map ⁻¹' closedBall u a)) ∧
      (∀ t, EqOn (F t).map (Q (slideTime t) ∘ f.map) (j.map ⁻¹' closedBall v a)) ∧
      EqOn (F 1).map (P 1 ∘ f.map) (j.map ⁻¹' closedBall u a) ∧
      EqOn (F 1).map (Q 1 ∘ f.map) (j.map ⁻¹' closedBall v a) := by
  obtain ⟨p,q,diff,ends,lift⟩ := lift_port_motions j f ij u v hu hv sep hr hra ha model
    (fun x => (Q 1).symm (P 1 x))
  have terminal : P 1 p≠Q 1 q := fun h => ends (by rw [h,(Q 1).symm_apply_apply])
  obtain ⟨n,sn,n₀,n₁,nonzero⟩ := avoid_zero hd (p-q) (P 1 p-Q 1 q) (sub_ne_zero.mpr diff) (sub_ne_zero.mpr terminal)
  let v₀ (t : ℝ) := Q t q+n t-P t p
  have sv : ContDiff ℝ ∞ v₀ := ((sQ.comp (contDiff_id.prodMk contDiff_const)).add sn).sub
    (sP.comp (contDiff_id.prodMk contDiff_const))
  have z₀ : v₀ 0=0 := by dsimp [v₀]; rw [Q₀,P₀,n₀]; abel
  have z₁ : v₀ 1=0 := by dsimp [v₀]; rw [n₁]; abel
  let H (t : ℝ) := (P t).trans (capTranslation (v₀ t))
  have sH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) := sP.add (sv.comp contDiff_fst)
  have H₀ (x : Ambient d) : H 0 x=x := by change P 0 x+v₀ 0=x; rw [P₀,z₀,add_zero]
  obtain ⟨ε,he,apart⟩ := uniform_port_balls H Q sH.continuous sQ.continuous p q (fun t _ eq => by
    apply nonzero t
    change P t p+(Q t q+n t-P t p)=Q t q at eq
    have h : Q t q+n t=Q t q+0 := calc
      _ = P t p+(Q t q+n t-P t p) := by abel
      _ = Q t q+0 := eq.trans (add_zero _).symm
    exact add_left_cancel h)
  obtain ⟨F,sF,start,bF,left,right⟩ := lift ε he H Q sH sQ H₀ Q₀ apart
  have one : slideTime 1=1 := by norm_num [slideTime,lastJoinClock]
  refine ⟨v₀,F,sv,z₀,z₁,sF,start,bF,left,right,?_,?_⟩
  · intro x hx; rw [left 1 hx]; change P _ _+v₀ _=_; simp [one,z₁]
  · simpa [one] using right 1

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.place_both_collars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
