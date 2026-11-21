import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothGerms
import ExtendibilityPaper.SectionNine.BridgeCapLocalizedRoundSource

/-! The physical immersion of the cap and handle atlas of the fixed shape.

For the standard attachment of the actual fixed annuli and handle, one map
is defined on the model space. Near each cap it is the inverse of the
annulus chart, so it carries each model shell exactly onto the physical
annulus. On the model handle it is the handle chart of the fixed shape in
its cylinder coordinate. The two formulas agree where the handle enters a
cap neighborhood. Consequently, on every rounded body which differs from
the attached body only inside the cap neighborhoods, the map agrees near
each point with a smooth map of injective differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
open MovingAnnuli SectionEight Set Metric Topology Filter BridgeSpine BridgeSpine.CapHandle
variable {d : ℕ}

/-- The inverse of a smooth chart with smooth inverse is regular. -/
theorem chart_symm_regular {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : OpenPartialHomeomorph X Y)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target) {y : Y} (hy : y∈e.target) :
    Function.Injective (fderiv ℝ e.symm y) := by
  have de := (se.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp)
  have di := (si.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have near : e ∘ e.symm =ᶠ[𝓝 y] id :=
    mem_of_superset (e.open_target.mem_nhds hy) (fun _ h => e.right_inv h)
  have der := (de.hasFDerivAt.comp y di.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq near)
  intro v w eq
  have undo (z : Y) := congrArg (fun D : Y →L[ℝ] Y => D z) der
  exact (undo v).symm.trans ((congrArg (fderiv ℝ e (e.symm y)) eq).trans (undo w))

/-- The round unit ball of the model at one port. -/
def capBall (d : ℕ) (i : Bool) : Set (ℝ × Geometry.Ambient (d+1)) :=
  {p | (p.1-3*portSign i)^2+‖p.2‖^2≤1}

theorem capBall_closed (i : Bool) : IsClosed (capBall d i) :=
  isClosed_le (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.norm.pow 2)) continuous_const

theorem handleBody_subset : handleBody (d+1) ⊆
    physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1) ∪ capBall d false ∪ capBall d true := by
  rintro p (h|h)
  · exact Or.inl (Or.inl h)
  · change (|p.1|-3)^2+‖p.2‖^2≤1 at h
    by_cases sign : 0≤p.1
    · apply Or.inr
      change (p.1-3*portSign true)^2+‖p.2‖^2≤1
      rw [abs_of_nonneg sign] at h
      simpa [portSign] using h
    · apply Or.inl; apply Or.inr
      change (p.1-3*portSign false)^2+‖p.2‖^2≤1
      rw [abs_of_neg (lt_of_not_ge sign)] at h
      have e : p.1-3*portSign false= -(-p.1-3) := by norm_num [portSign]; ring
      rw [e,neg_sq]; exact h

/-- The model handle meets each cap ball only along its own attaching face. -/
theorem handle_capBall (i : Bool) {p : ℝ × Geometry.Ambient (d+1)}
    (hp : p∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)
    (h : physicalHandle p∈capBall d i) : portSign i*p.1=1 := by
  have m := physicalHandle_meets_caps (m:=d+1) (u:=p.1) (x:=p.2) (abs_le.mpr hp.1)
    (mem_closedBall_zero_iff.mp hp.2)
  change ((physicalHandle p).1-3*portSign i)^2+‖(physicalHandle p).2‖^2≤1 at h
  cases i
  · rw [show (physicalHandle p).1-3*portSign false=(physicalHandle p).1+3 by norm_num [portSign]] at h
    have hu : p.1= -1 := m.2.mp h
    simp [portSign,hu]
  · rw [show (physicalHandle p).1-3*portSign true=(physicalHandle p).1-3 by norm_num [portSign]] at h
    have hu : p.1=1 := m.1.mp h
    simp [portSign,hu]

local notation "P" => ℝ × Geometry.Ambient (d+1)
local notation "V" => Geometry.Ambient (d+1+1)

/-- **The physical immersion of the model atlas of the fixed shape.** -/
theorem BridgeShape.exists_physical_immersion (S : BridgeShape d)
    (A : StandardAttachment S.outerDisk S.holeDisk S.collarGerm) (round : A.Round) :
    ∃ (Nb : Bool → Set P) (Φ : P → V), (∀ i, IsOpen (Nb i)) ∧ Disjoint (Nb false) (Nb true) ∧
      (∀ i, Nb i ⊆ (A.annulus i).target) ∧ (∀ i, ∀ y∈Nb i, Φ y=(A.annulus i).symm y) ∧
      (∀ i, ∀ y∈capBall d i, y∉interior (A.placement i '' closedBall 0 (1/2)) → y∈Nb i) ∧
      (∀ i, ∀ z∈(S.outerDisk i).image \ interior (S.holeDisk i).image,
        A.annulus i z∈Nb i ∧ Φ (A.annulus i z)=z) ∧
      (∀ p∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1, Φ (physicalHandle p)=S.tubeMap p) ∧
      ∀ (Ω U : Set P), closure U ⊆ Nb false ∪ Nb true → (∀ p∉U, (p∈Ω ↔ p∈handleBody (d+1))) →
        ∀ y∈Ω \ (interior (A.placement false '' closedBall 0 (1/2)) ∪
            interior (A.placement true '' closedBall 0 (1/2))),
          ∃ O : Set P, IsOpen O ∧ y∈O ∧ ∃ Ψ : P → V, ContDiffOn ℝ ∞ Ψ O ∧
            (∀ y'∈O, Function.Injective (fderiv ℝ Ψ y')) ∧
            ∀ y'∈O ∩ (Ω \ (interior (A.placement false '' closedBall 0 (1/2)) ∪
              interior (A.placement true '' closedBall 0 (1/2)))), Φ y'=Ψ y' := by
  classical
  obtain ⟨e₀,dom,_,sie,eqe⟩ := physical_handle_chart (m:=d+1)
  let cyl : Set P := Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1
  have sq (i : Bool) : portSign i*portSign i=1 := by cases i <;> norm_num [portSign]
  have tube (i : Bool) : ∃ δ>0, ∀ t : ℝ, |t|<δ → ∀ x : Geometry.Ambient (d+1), ‖x‖≤1 → (t,x)∈A.seam i := by
    obtain ⟨u,v,ou,_,hu,hv,inSeam⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
      (isCompact_closedBall (0:Geometry.Ambient (d+1)) 1) (A.open_seam i) (A.closed_face i)
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ou 0 (hu rfl)
    exact ⟨δ,hδ,fun t ht x hx => inSeam ⟨hball (by simpa [Real.dist_eq] using ht),
      hv (mem_closedBall_zero_iff.mpr hx)⟩⟩
  choose δ hδ hseam using tube
  let far (i : Bool) : Set P := physicalHandle '' (cyl ∩ {p | portSign i*p.1≤1-δ i})
  have farClosed (i : Bool) : IsClosed (far i) :=
    (((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le (continuous_const.mul continuous_fst) continuous_const)).image
        smooth_physicalHandle.continuous).isClosed
  let Nb (i : Bool) : Set P := ((A.annulus i).target ∩ A.capOpen i) \ far i
  have oN (i : Bool) : IsOpen (Nb i) :=
    ((A.annulus i).open_target.inter (A.open_cap i)).sdiff (farClosed i)
  have disN : Disjoint (Nb false) (Nb true) :=
    A.cap_disjoint.mono (fun _ h => h.1.2) (fun _ h => h.1.2)
  let Φ : P → V := fun y => if y∈Nb false then (A.annulus false).symm y
    else if y∈Nb true then (A.annulus true).symm y else S.tubeMap (e₀.symm y)
  have onN (i : Bool) {y : P} (hy : y∈Nb i) : Φ y=(A.annulus i).symm y := by
    cases i
    · simp only [Φ,if_pos hy]
    · have out : y∉Nb false := fun h => disjoint_left.mp disN h hy
      simp only [Φ,if_neg out,if_pos hy]
  have offN {y : P} (h₀ : y∉Nb false) (h₁ : y∉Nb true) : Φ y=S.tubeMap (e₀.symm y) := by
    simp only [Φ,if_neg h₀,if_neg h₁]
  have inv₀ {p : P} (hp : p∈cyl) : e₀.symm (physicalHandle p)=p := by
    rw [←eqe (dom hp)]; exact e₀.left_inv (dom hp)
  have agree (i : Bool) {p : P} (hp : p∈cyl) (near : 1-δ i<portSign i*p.1) :
      (A.annulus i).symm (physicalHandle p)=S.tubeMap p := by
    let p' : P := (portSign i*p.1-1,p.2)
    have hx : ‖p.2‖≤1 := mem_closedBall_zero_iff.mp hp.2
    have hu : portSign i*p.1≤1 := by
      have h := hp.1
      cases i <;> simp only [portSign,if_true,Bool.false_eq_true,if_false] <;> linarith [h.1,h.2]
    have hs : p'∈A.seam i := hseam i _ (by
      rw [abs_lt]; constructor
      · change -δ i<portSign i*p.1-1; linarith
      · change portSign i*p.1-1<δ i; linarith [hδ i]) _ hx
    obtain ⟨src,val⟩ := A.material_end i p' hs (mem_closedBall_zero_iff.mpr hx)
    have back : ((portSign i*(1+p'.1),p'.2) : P)=p := by
      apply Prod.ext
      · change portSign i*(1+(portSign i*p.1-1))=p.1
        rw [show portSign i*(1+(portSign i*p.1-1))=portSign i*portSign i*p.1 by ring,sq,one_mul]
      · rfl
    rw [back] at val
    have germ : S.collarGerm i p'=S.tubeMap p := by rw [S.collarGerm_apply,back]
    rw [←val]
    exact ((A.annulus i).left_inv src).trans germ
  have capBallEq (i : Bool) : capBall d i=A.placement i '' closedBall 0 1 := by
    ext y
    constructor
    · intro hy
      refine ⟨(A.placement i).symm y,(round.round_cap i _).mp ?_,(A.placement i).apply_symm_apply y⟩
      rw [(A.placement i).apply_symm_apply]; exact hy
    · rintro ⟨z,hz,rfl⟩
      exact (round.round_cap i z).mpr hz
  have shellN (i : Bool) {y : P} (hb : y∈capBall d i)
      (hole : y∉interior (A.placement i '' closedBall 0 (1/2))) :
      y∈Nb i ∧ ∃ z∈(S.outerDisk i).image \ interior (S.holeDisk i).image, A.annulus i z=y := by
    have hb' : y∈A.placement i '' closedBall 0 1 := by rw [←capBallEq i]; exact hb
    have hy : y∈A.annulus i '' ((S.outerDisk i).image \ interior (S.holeDisk i).image) := by
      rw [A.shell_image]; exact ⟨hb',hole⟩
    obtain ⟨z,hz,rfl⟩ := hy
    refine ⟨⟨⟨(A.annulus i).map_source (A.shell_source i hz),A.filled_cap_inside i hb'⟩,?_⟩,z,hz,rfl⟩
    rintro ⟨p,⟨hp,hfar⟩,eq⟩
    have h1 := handle_capBall i hp (eq ▸ hb)
    have hfar' : portSign i*p.1≤1-δ i := hfar
    linarith [hδ i]
  have onHandle {p : P} (hp : p∈cyl) : Φ (physicalHandle p)=S.tubeMap p := by
    have nearOf (i : Bool) (hy : physicalHandle p∈Nb i) : 1-δ i<portSign i*p.1 := by
      by_contra h
      exact hy.2 ⟨p,⟨hp,not_lt.mp h⟩,rfl⟩
    by_cases h₀ : physicalHandle p∈Nb false
    · rw [onN false h₀]; exact agree false hp (nearOf false h₀)
    by_cases h₁ : physicalHandle p∈Nb true
    · rw [onN true h₁]; exact agree true hp (nearOf true h₁)
    rw [offN h₀ h₁,inv₀ hp]
  refine ⟨Nb,Φ,oN,disN,fun i _ h => h.1.1,fun i _ h => onN i h,fun i y hb hole => (shellN i hb hole).1,?_,
    fun p hp => onHandle hp,?_⟩
  · intro i z hz
    have hy : A.annulus i z∈A.annulus i '' ((S.outerDisk i).image \ interior (S.holeDisk i).image) :=
      mem_image_of_mem _ hz
    rw [A.shell_image] at hy
    have hb : A.annulus i z∈capBall d i := by rw [capBallEq i]; exact hy.1
    have hN := (shellN i hb hy.2).1
    exact ⟨hN,(onN i hN).trans ((A.annulus i).left_inv (A.shell_source i hz))⟩
  · intro Ω U hU hΩ y hy
    by_cases h₀ : y∈Nb false
    · exact ⟨Nb false,oN false,h₀,(A.annulus false).symm,
        (A.smooth_annulus_inverse false).mono (fun _ h => h.1.1),
        fun y' hy' => chart_symm_regular _ (A.smooth_annulus false) (A.smooth_annulus_inverse false) hy'.1.1,
        fun y' hy' => onN false hy'.1⟩
    by_cases h₁ : y∈Nb true
    · exact ⟨Nb true,oN true,h₁,(A.annulus true).symm,
        (A.smooth_annulus_inverse true).mono (fun _ h => h.1.1),
        fun y' hy' => chart_symm_regular _ (A.smooth_annulus true) (A.smooth_annulus_inverse true) hy'.1.1,
        fun y' hy' => onN true hy'.1⟩
    have hyU : y∉closure U := fun h => (hU h).elim h₀ h₁
    have notBall {y' : P} (hy' : y'∈Ω \ (interior (A.placement false '' closedBall 0 (1/2)) ∪
        interior (A.placement true '' closedBall 0 (1/2)))) (i : Bool) (hb : y'∈capBall d i) : y'∈Nb i := by
      apply (shellN i hb ?_).1
      cases i
      · exact fun h => hy'.2 (Or.inl h)
      · exact fun h => hy'.2 (Or.inr h)
    have hyB (i : Bool) : y∉capBall d i := by
      intro hb
      have hN := notBall hy i hb
      cases i
      · exact h₀ hN
      · exact h₁ hN
    let Reg : Set P := {p | Function.Injective (fderiv ℝ S.tubeMap p)}
    have oReg : IsOpen Reg :=
      ContinuousLinearMap.isOpen_injective.preimage (S.tubeMap_smooth.continuous_fderiv (by simp))
    let C : Set P := closure U ∪ capBall d false ∪ capBall d true
    have cC : IsClosed C := (isClosed_closure.union (capBall_closed false)).union (capBall_closed true)
    let O : Set P := (e₀.symm.source ∩ e₀.symm ⁻¹' Reg) ∩ Cᶜ
    have oO : IsOpen O := (e₀.symm.isOpen_inter_preimage oReg).inter cC.isOpen_compl
    have inCyl {y' : P} (hy' : y'∈Ω \ (interior (A.placement false '' closedBall 0 (1/2)) ∪
        interior (A.placement true '' closedBall 0 (1/2)))) (hC : y'∉C) : ∃ p∈cyl, physicalHandle p=y' := by
      have hU' : y'∉U := fun h => hC (Or.inl (Or.inl (subset_closure h)))
      rcases handleBody_subset ((hΩ y' hU').mp hy'.1) with (h|h)|h
      · exact h
      · exact (hC (Or.inl (Or.inr h))).elim
      · exact (hC (Or.inr h)).elim
    have hyC : y∉C := by
      rintro ((h|h)|h)
      · exact hyU h
      · exact hyB false h
      · exact hyB true h
    obtain ⟨p,hp,rfl⟩ := inCyl hy hyC
    have regCyl {p' : P} (hp' : p'∈cyl) : p'∈Reg :=
      S.tubeMap_regular (S.handleDomain_subset_bridgeDomain
        (S.tubeCoord_mem (abs_le.mpr hp'.1) (mem_closedBall_zero_iff.mp hp'.2)))
    have tgt {p' : P} (hp' : p'∈cyl) : physicalHandle p'∈e₀.target := by
      rw [←eqe (dom hp')]; exact e₀.map_source (dom hp')
    refine ⟨O,oO,⟨⟨tgt hp,?_⟩,hyC⟩,fun y' => S.tubeMap (e₀.symm y'),?_,?_,?_⟩
    · change e₀.symm (physicalHandle p)∈Reg
      rw [inv₀ hp]; exact regCyl hp
    · exact S.tubeMap_smooth.comp_contDiffOn (sie.mono (fun _ h => h.1.1))
    · intro y' hy'
      have di : DifferentiableAt ℝ e₀.symm y' :=
        (sie.contDiffAt (e₀.open_target.mem_nhds hy'.1.1)).differentiableAt (by simp)
      have dt : DifferentiableAt ℝ S.tubeMap (e₀.symm y') := S.tubeMap_smooth.differentiable (by simp) _
      change Function.Injective (fderiv ℝ (S.tubeMap ∘ e₀.symm) y')
      rw [fderiv_comp y' dt di]
      exact (show Function.Injective (fderiv ℝ S.tubeMap (e₀.symm y')) from hy'.1.2).comp
        (chart_symm_regular e₀ (by assumption) sie hy'.1.1)
    · rintro y' ⟨hO,hy'⟩
      obtain ⟨p',hp',rfl⟩ := inCyl hy' hO.2
      change Φ (physicalHandle p')=S.tubeMap (e₀.symm (physicalHandle p'))
      rw [onHandle hp',inv₀ hp']

end ExtendibilityPaper.SectionNine.HairpinJoin
