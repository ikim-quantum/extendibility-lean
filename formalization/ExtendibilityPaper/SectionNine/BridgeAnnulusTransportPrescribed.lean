import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportStep

/-! Continuation of a material occurrence out to any prescribed working
width below the tame radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}


variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]

/-- Retract to a smaller width by stopping each normal ray at its cutoff. -/
private def stopRay {c : ℝ} (hc : 0≤c) {u : ℝ} (z : Completion b u) : Completion b c :=
  ⟨(z.val.1,max (-c) z.val.2), by
    rcases z.property with h|⟨hn,_,hd⟩
    · left; change max (-c) z.val.2=0; rw [h,max_eq_right (neg_nonpos.mpr hc)]
    · exact Or.inr ⟨hn,le_max_left _ _,max_le (neg_nonpos.mpr hc) hd⟩⟩

private theorem continuous_stopRay {c : ℝ} (hc : 0≤c) {u : ℝ} :
    Continuous (stopRay (b:=b) (u:=u) hc) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.max (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private theorem stopRay_original {c : ℝ} (hc : 0≤c) {u : ℝ} (x : M) :
    stopRay hc (original b u x)=original b c x := by
  apply Subtype.ext
  exact Prod.ext rfl (max_eq_right (neg_nonpos.mpr hc))

private theorem displacement_le (p : Point b R) {c u : ℝ} (hc : 0≤c) (hcu : c≤u)
    (z : Completion b u) :
    ‖p.completedMap u z-p.completedMap c (stopRay hc z)‖ ≤ u-c := by
  obtain ⟨s,rfl⟩ := cover_surjective b u z
  cases s with
  | inl x =>
    change ‖p.completedMap u (original _ _ x) - p.completedMap c (stopRay hc (original _ _ x))‖ ≤ _
    simp only [stopRay_original,Point.completedMap_original,sub_self,norm_zero]
    linarith
  | inr e =>
    let v : Icc (-c) 0 := ⟨max (-c) e.2.val,le_max_left _ _,max_le (neg_nonpos.mpr hc) e.2.property.2⟩
    change ‖p.completedMap u (outer b u e)-p.completedMap c (outer b c (e.1,v))‖ ≤ _
    rw [Point.completedMap_outer,Point.completedMap_outer]
    have he := e.2.property.1
    have hv : e.2.val≤v.val := le_max_right _ _
    have hvs : v.val-e.2.val≤u-c := by
      dsimp [v]
      rcases max_cases (-c) e.2.val with h|h <;> rw [h.1] <;> linarith
    rw [show (p.f.map (b.inclusion e.1)-e.2.val • p.normal.map e.1) -
      (p.f.map (b.inclusion e.1)-v.val • p.normal.map e.1)=
      (v.val-e.2.val) • p.normal.map e.1 by rw [sub_smul]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv),p.normal.norm_one,mul_one]
    exact hvs

/-- Physical equality on the material region forces a joint continuous lift
of its closed completion at the very same prescribed width, on the original
sheet of an arbitrary immersed host. No scale loss occurs. -/
theorem exists_prescribed_width_lift (p : P → Point b R) (q : P → Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P × M,MH))
    (hj : ∀ t x, (q t).f.map (j (t,x))=(p t).f.map x)
    {w : ℝ} (hw : 0≤w) (hwR : w<R) :
    ∃ J : C(P × Completion b w,Completion bH w),
      (∀ t z, (q t).completedMap w (J (t,z))=(p t).completedMap w z) ∧
      (∀ t x, J (t,original b w x)=original bH w (j (t,x))) ∧
      ∀ t z, z.val.2≤(J (t,z)).val.2 := by
  let a := (w+R)/2
  have hwa : w<a := by dsimp [a]; linarith
  have haR : a<R := by dsimp [a]; linarith
  obtain ⟨δ,hδ,G,hG,hG₀⟩ := exists_uniform_inverse_step q hq hw hwa haR
  let Good (u : ℝ) := ∃ J : C(P × Completion b u,Completion bH w),
    (∀ t z, (q t).completedMap w (J (t,z))=(p t).completedMap u z) ∧
    ∀ t x, J (t,original b u x)=original bH w (j (t,x))
  have base : Good 0 := by
    let f (z : P × Completion b 0) := original bH w (j (z.1,z.2.val.1))
    have hf : Continuous f := (continuous_original bH w).comp
      (j.continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)))
    refine ⟨⟨f,hf⟩,?_,fun _ _ => rfl⟩
    intro t z
    have hs : z=original b 0 z.val.1 := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change z.val.2=0
      rcases z.property with h|h
      · exact h
      · exact le_antisymm h.2.2 (by simpa using h.2.1)
    change (q t).completedMap w (original bH w (j (t,z.val.1)))=_
    rw [Point.completedMap_original,hj,hs,Point.completedMap_original]
    rfl
  have step {c u : ℝ} (hc : 0≤c) (hcu : c≤u) (huw : u≤w) (huδ : u-c<δ)
      (h : Good c) : Good u := by
    obtain ⟨J,hJ,hJ₀⟩ := h
    let cut (z : P × Completion b u) : P × Completion b c := (z.1,stopRay hc z.2)
    have hcut : Continuous cut := continuous_id.prodMap (continuous_stopRay hc)
    let v (z : P × Completion b u) :=
      (p z.1).completedMap u z.2-(p z.1).completedMap c (stopRay hc z.2)
    have hv : Continuous v := ((Point.continuous_completedMap_joint (hc.trans hcu)).comp
      (hp.prodMap continuous_id)).sub (((Point.continuous_completedMap_joint hc).comp
        (hp.prodMap continuous_id)).comp hcut)
    have hvδ (z : P×Completion b u) : v z∈Metric.ball 0 δ := by
      rw [Metric.mem_ball,dist_zero_right]
      exact (displacement_le _ hc hcu _).trans_lt huδ
    let K (z : P×Completion b u) := G ((z.1,J (cut z)),⟨v z,hvδ z⟩)
    have hK : Continuous K := G.continuous.comp
      ((continuous_fst.prodMk (J.continuous.comp hcut)).prodMk (hv.subtype_mk _))
    have hKp (t : P) (z : Completion b u) :
        (q t).completedMap a (K (t,z))=(p t).completedMap u z := by
      change (q t).completedMap a (G _)=(p t).completedMap u z
      rw [hG,hJ]
      dsimp [v,cut]
      abel
    have hK₀ (t : P) (x : M) :
        K (t,original b u x)=original bH a (j (t,x)) := by
      have hi : J (cut (t,original b u x))=original bH w (j (t,x)) := by
        change J (t,stopRay hc (original b u x))=_
        rw [stopRay_original,hJ₀]
      have hv0 : (⟨v (t,original b u x),hvδ _⟩ : Metric.ball (0:Ambient d) δ)=
          ⟨0,Metric.mem_ball_self hδ⟩ := by
        apply Subtype.ext
        simp [v,stopRay_original,Point.completedMap_original]
      change G ((t,J _),_)=_
      rw [hi,hv0,hG₀,inclusion_original]
    have hh (t : P) (z : Completion b u) : z.val.2≤(K (t,z)).val.2 :=
      lift_height (p t) (q t) (hw.trans hwa.le) haR (hc.trans hcu) _ (hK.comp (continuous_const.prodMk continuous_id))
        (hKp t) (fun x => congrArg (fun z : Completion bH a => z.val.2) (hK₀ t x)) z
    let J' (z : P×Completion b u) : Completion bH w := ⟨(K z).val,
      (K z).property.imp_right (fun h => ⟨h.1,(neg_le_neg huw).trans
        ((height_lower_bound (hc.trans hcu) z.2).trans (hh z.1 z.2)),h.2.2⟩)⟩
    have hJ' : Continuous J' := (continuous_subtype_val.comp hK).subtype_mk _
    refine ⟨⟨J',hJ'⟩,fun t z => ((q t).completedMap_inclusion hwa.le (J' (t,z))).symm.trans (hKp t z),?_⟩
    intro t x
    apply WorkingCollar.inclusion_injective hwa.le
    exact hK₀ t x
  have induct (n : ℕ) : ∀ u, 0≤u → u≤w → u≤(n:ℝ)*(δ/2) → Good u := by
    induction n with
    | zero =>
      intro u hu _ hz
      rw [Nat.cast_zero,zero_mul] at hz
      exact (le_antisymm hz hu) ▸ base
    | succ n ih =>
      intro u hu huw hnu
      let c := min u ((n:ℝ)*(δ/2))
      have hc : 0≤c := le_min hu (by positivity)
      have hcu : c≤u := min_le_left _ _
      apply step hc hcu huw _ (ih c hc (hcu.trans huw) (min_le_right _ _))
      rw [Nat.cast_succ,add_mul] at hnu
      rcases min_cases u ((n:ℝ)*(δ/2)) with h|h <;> dsimp [c] <;> rw [h.1] <;> linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (w/(δ/2))
  obtain ⟨J,hJ,hJ₀⟩ := induct n w hw le_rfl ((div_lt_iff₀ (half_pos hδ)).mp hn).le
  exact ⟨J,hJ,hJ₀,fun t z => lift_height (p t) (q t) hw hwR hw _ (J.continuous.comp
    (continuous_const.prodMk continuous_id)) (hJ t)
    (fun x => congrArg (fun z : Completion bH w => z.val.2) (hJ₀ t x)) z⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli
