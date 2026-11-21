import ExtendibilityPaper.Geometry.SmoothChartStarRoundification
import ExtendibilityPaper.Geometry.SmoothDiskInteriorSupportedMotion
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath
import ExtendibilityPaper.Geometry.RoundAnnulusRegions
import ExtendibilityPaper.Geometry.RoundAnnulusTame

/-! A disk with material coordinates extending across its outer edge has a
smoothly parametrized exterior in every sufficiently large round enclosure.
The coordinates are local in physical space. The ambient isotopy and its
support are constructed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open Geometry
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem chart_derivative (e : OpenPartialHomeomorph (Ambient d) (Ambient d))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Ambient d} (hx : x ∈ e.source) : Function.Bijective (fderiv ℝ e x) := by
  have h := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h' := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have heq : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x h h', fderiv_id] at hd
  have hin : Function.Injective (fderiv ℝ e x) := by
    intro v w hvw
    change (ContinuousLinearMap.id ℝ (Ambient d)) v = (ContinuousLinearMap.id ℝ (Ambient d)) w
    rw [←hd]; exact congrArg (fderiv ℝ e.symm (e x)) hvw
  exact ⟨hin, (LinearMap.injective_iff_surjective (f := (fderiv ℝ e x).toLinearMap)).mp hin⟩

omit [NeZero d] in
private theorem roundifiable_chart_ball (e : OpenPartialHomeomorph (Ambient d) (Ambient d))
    (heu : e.source = univ) (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) {a : ℝ} (ha : 0<a) :
    SmoothRoundIsotopy.Roundifiable (e '' closedBall 0 a) (e '' ball 0 a) (e 0) := by
  let f (x : Ambient d) := ‖x‖^2-a^2
  have hclosed : e.source ∩ {x | f x≤0}=closedBall 0 a := by
    rw [heu,univ_inter]
    ext x
    simp only [mem_ofPred_eq,mem_closedBall_zero_iff,f]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have hopen : e.source ∩ {x | f x<0}=ball 0 a := by
    rw [heu,univ_inter]
    ext x
    simp only [mem_ofPred_eq,mem_ball_zero_iff,f]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have h₀ : (0:Ambient d)∈e.source := heu ▸ mem_univ _
  have hf : ContDiff ℝ ∞ f := (contDiff_norm_sq ℝ).sub contDiff_const
  have hrad (x : Ambient d) (_ : x∈e.source) (hx : f x=0) : 0<fderiv ℝ f x x := by
    rw [show fderiv ℝ f x=_ from
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const (a^2)).fderiv]
    simp only [two_smul,add_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
    dsimp [f] at hx
    nlinarith
  have hr := SmoothChartStarRoundification.exists_round_isotopy e he hi h₀ (chart_derivative e he hi h₀)
    hf (hclosed ▸ isCompact_closedBall _ _) (by simp [f]; positivity) hrad (by rw [heu]; exact subset_univ _)
  rw [hclosed,hopen] at hr
  exact hr

/-- The larger disk provides open material coordinates on both sides of the
selected subdisk boundary. Every material radius strictly below one is allowed. -/
theorem roundifiable_subdisk (F : SmoothDiskEmbedding d) {s : ℝ} (hs : 0<s) (hs₁ : s<1) :
    SmoothRoundIsotopy.Roundifiable (F.ambientMap '' closedBall 0 s)
      (F.ambientMap '' ball 0 s) (F.ambientMap 0) := by
  let u : OpenPartialHomeomorph (Ambient d) (Ambient d) := .univUnitBall
  let e := u.trans' F.interiorChart (by rfl)
  have he : ContDiffOn ℝ ∞ e e.source :=
    F.contDiffOn_interiorChart.comp OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn
      (fun x hx => u.map_source hx)
  have hi : ContDiffOn ℝ ∞ e.symm e.target :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp F.contDiffOn_interiorChart_symm
      (fun x hx => F.interiorChart.map_target hx)
  let a := s / Real.sqrt (1-s^2)
  have hpos : 0 < 1-s^2 := by nlinarith
  have hden := Real.sqrt_pos.mpr hpos
  have ha : 0<a := div_pos hs hden
  have hsq : a^2*(1-s^2)=s^2 := by
    dsimp [a]
    rw [div_pow,Real.sq_sqrt hpos.le,div_mul_cancel₀ _ hpos.ne']
  have hnorm (x : Ambient d) : ‖u x‖^2*(1+‖x‖^2)=‖x‖^2 := by
    change ‖(Real.sqrt (1+‖x‖^2))⁻¹ • x‖^2*(1+‖x‖^2)=_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow, inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  have hcompare (x : Ambient d) :
      (‖u x‖≤s ↔ ‖x‖≤a) ∧ (‖u x‖<s ↔ ‖x‖<a) := by
    have h₁ : 0 < 1+‖x‖^2 := by positivity
    have heq : (‖u x‖^2-s^2)*(1+‖x‖^2) = (‖x‖^2-a^2)*(1-s^2) := by
      nlinarith only [hnorm x,hsq]
    have hle : ‖u x‖^2≤s^2 ↔ ‖x‖^2≤a^2 := by
      simpa only [mul_le_mul_iff_left₀ h₁,mul_le_mul_iff_left₀ hpos,sub_nonpos] using
        (show (‖u x‖^2-s^2)*(1+‖x‖^2)≤0*(1+‖x‖^2) ↔ (‖x‖^2-a^2)*(1-s^2)≤0*(1-s^2) by rw [heq]; simp)
    have hlt : ‖u x‖^2<s^2 ↔ ‖x‖^2<a^2 := by
      simpa only [mul_lt_mul_iff_left₀ h₁,mul_lt_mul_iff_left₀ hpos,sub_neg] using
        (show (‖u x‖^2-s^2)*(1+‖x‖^2)<0*(1+‖x‖^2) ↔ (‖x‖^2-a^2)*(1-s^2)<0*(1-s^2) by rw [heq]; simp)
    simpa only [sq_le_sq₀ (norm_nonneg _) hs.le,sq_le_sq₀ (norm_nonneg _) ha.le,
      sq_lt_sq₀ (norm_nonneg _) hs.le,sq_lt_sq₀ (norm_nonneg _) ha.le] using And.intro hle hlt
  have himg (X Y : Set (Ambient d)) (hY : Y⊆u.target) (hiff : ∀ x, u x∈Y ↔ x∈X) :
      e '' X=F.ambientMap '' Y := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨u x,(hiff x).mpr hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hux := u.right_inv (hY hx)
      exact ⟨u.symm x,(hiff _).mp (by rwa [hux]),congrArg F.ambientMap hux⟩
  have hc := himg (closedBall 0 a) (closedBall 0 s) (closedBall_subset_ball hs₁)
    (fun x => by simpa only [mem_closedBall_zero_iff] using (hcompare x).1)
  have ho := himg (ball 0 a) (ball 0 s) (ball_subset_ball hs₁.le)
    (fun x => by simpa only [mem_ball_zero_iff] using (hcompare x).2)
  have hround := roundifiable_chart_ball e rfl he hi ha
  rw [hc,ho] at hround
  simpa only [e,u,OpenPartialHomeomorph.trans'_apply,OpenPartialHomeomorph.univUnitBall_apply_zero,
    SmoothDiskEmbedding.interiorChart_apply] using hround

/-- Coordinates on the actual exterior, with both endpoints and the full
closed ambient collar of the chosen outer sphere marked. -/
structure ExteriorAnnulus (S O : Set (Ambient d)) (c : Ambient d) (L depth : ℝ) where
  map : C^∞⟮𝓡∂ d, RoundAnnulus.Source d; 𝓡 d, Ambient d⟯
  embedding : IsClosedEmbedding map
  differential_injective : ∀ x, Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) map x)
  image_eq : range map = closedBall c L \ O
  inner_eq : range (map ∘ RoundAnnulus.innerInclusion d) = S \ O
  outer_eq : ∀ n, map (RoundAnnulus.outerInclusion d n) = c + L • (n : Ambient d)
  covers : S ∪ range map = closedBall c L
  outer_collar : {x | L-depth ≤ dist x c ∧ dist x c ≤ L} ⊆ range map

/-- Pull the standard shell back by the constructed ambient diffeomorphism.
The support radius is independent of the enclosing sphere radius. -/
theorem exists_exterior_of_roundifiable {S O : Set (Ambient d)} {c : Ambient d}
    (hrnd : SmoothRoundIsotopy.Roundifiable S O c) {r : ℝ} (hr : 0<r)
    {depth : ℝ} (hdepth : 0≤depth) :
    ∃ B : ℝ, 0<B ∧ S⊆ball c B ∧ ∃ H : ℝ→Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ H 1 '' S=closedBall c r ∧ H 1 '' O=ball c r ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x, x∉ball c B → H t x=x) ∧
      ∀ L, max B r + depth < L →
        ∃ A : ExteriorAnnulus S O c L depth,
          ∀ p, H 1 (A.map p) = RoundAnnulus.physicalMap d c L (L-r) p := by
  obtain ⟨B,hB,hS,H,hH,hHi,hzero,hfix,hclosed,hopen⟩ :=
    hrnd.exists_prescribed_radius hr
  refine ⟨B,hB,hS,H,hH,hHi,hzero,hclosed,hopen,hfix,?_⟩
  intro L hL
  have hBL : B+depth<L := by linarith [le_max_left B r]
  have hrL : r<L := by linarith [le_max_right B r]
  have hw : 0<L-r := sub_pos.mpr hrL
  have hwL : L-r<L := sub_lt_self _ hr
  let m := RoundAnnulus.physicalMap d c L (L-r)
  let a : C^∞⟮𝓡∂ d, RoundAnnulus.Source d; 𝓡 d, Ambient d⟯ :=
    ⟨(H 1).symm ∘ m,(H 1).symm.contMDiff.comp (RoundAnnulus.contMDiff_physicalMap_half d c L (L-r))⟩
  have ha (x) : H 1 (a x)=m x := (H 1).apply_symm_apply _
  have hin : Function.Injective (H 1 : Ambient d → Ambient d) := (H 1).injective
  have hfix₁ : ∀ x, x∉ball c L → H 1 x=x :=
    fun x hx => hfix 1 (by simp) x (fun hin => hx (ball_subset_ball (by linarith) hin))
  have hball := SmoothDiffeomorphMovingHoledBallImages.image_closedBall H 1 c L hfix₁
  have hdiff : H 1 '' (closedBall c L \ O) = RoundAnnulus.shell d c L (L-r) := by
    rw [image_sdiff hin,hball,hopen]
    ext x
    change (dist x c≤L ∧ ¬dist x c<r) ↔ L-(L-r)≤dist x c ∧ dist x c≤L
    rw [sub_sub_cancel,not_lt,and_comm]
  have hinner : H 1 '' (S \ O)=sphere c r := by
    rw [image_sdiff hin,hclosed,hopen,closedBall_sdiff_ball]
  have haim : range a=closedBall c L \ O := by
    apply hin.image_injective
    rw [← range_comp, show H 1 ∘ a = m from funext ha, hdiff]
    exact RoundAnnulus.physicalMap_range d c L (L-r) hw hwL
  have haInner : range (a ∘ RoundAnnulus.innerInclusion d)=S \ O := by
    apply hin.image_injective
    rw [←range_comp,hinner,←Function.comp_assoc,show H 1 ∘ a = m from funext ha]
    simpa only [sub_sub_cancel] using RoundAnnulus.physicalMap_inner_range d c L (L-r) hw hwL
  have hOS : O ⊆ S := by
    apply (Set.image_subset_image_iff hin).mp
    rw [hopen,hclosed]; exact ball_subset_closedBall
  refine ⟨{map := a
           embedding := a.contMDiff.continuous.isClosedEmbedding
             ((H 1).symm.injective.comp (RoundAnnulus.physicalMap_injective d c L (L-r) hw hwL))
           differential_injective := ?_
           image_eq := haim
           inner_eq := haInner
           outer_eq := ?_
           covers := ?_
           outer_collar := ?_},ha⟩
  · intro x
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) ((H 1).symm ∘ m) x)
    rw [mfderiv_comp x ((H 1).symm.contMDiff.mdifferentiableAt (by simp))
      ((RoundAnnulus.contMDiff_physicalMap_half d c L (L-r)).mdifferentiableAt (by simp))]
    exact ((H 1).symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (RoundAnnulus.physicalMap_derivative_injective_half d c L (L-r) hw hwL x)
  · intro n
    apply hin
    rw [ha, show m (RoundAnnulus.outerInclusion d n)=_ from RoundAnnulus.physicalMap_outer d c L (L-r) n]
    apply (hfix₁ _ _).symm
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (hr.trans hrL).le,RoundBall.RadialCollar.norm_sphere,mul_one]
    exact lt_irrefl _
  · rw [haim]
    have hSL : S⊆closedBall c L := hS.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
    ext x
    constructor
    · exact fun h => h.elim (fun hx => hSL hx) (fun hx => hx.1)
    · intro hx; by_cases ho : x∈O
      · exact Or.inl (hOS ho)
      · exact Or.inr ⟨hx,ho⟩
  · rw [haim]
    intro x hx
    exact ⟨hx.2,fun ho => (not_lt_of_ge hx.1)
      ((show dist x c<B from hS (hOS ho)).trans (by linarith))⟩

/-- The physical collar and disk fill a material subball of a smooth
chart. The exterior and the round enclosure are derived from that local
description, including an arbitrary prescribed fixed outer band. -/
theorem exists_exterior (F : SmoothDiskEmbedding d) {s : ℝ} (hs : 0<s) (hs₁ : s<1)
    {S O : Set (Ambient d)} (hS : F.ambientMap '' closedBall 0 s=S)
    (hO : F.ambientMap '' ball 0 s=O) {r depth : ℝ} (hr : 0<r) (hd : 0≤depth) :
    ∃ B : ℝ, 0<B ∧ ∀ L, max B r + depth < L →
      Nonempty (ExteriorAnnulus S O (F.ambientMap 0) L depth) := by
  have h := roundifiable_subdisk F hs hs₁
  rw [hS,hO] at h
  obtain ⟨B,hB,_,_,_,_,_,_,_,_,hall⟩ := exists_exterior_of_roundifiable h hr hd
  exact ⟨B,hB,fun L hL => let ⟨A,_⟩ := hall L hL; ⟨A⟩⟩

end ExtendibilityPaper.SectionNine.FilledDiskExterior

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.FilledDiskExterior.roundifiable_subdisk,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_exterior_of_roundifiable,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_exterior] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
