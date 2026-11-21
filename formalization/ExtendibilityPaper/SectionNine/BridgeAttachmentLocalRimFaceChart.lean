import ExtendibilityPaper.SectionNine.BridgeAttachmentLocalRim

/-! Rim charts of the attachment from open face charts.

An open face chart is a smooth injective immersion of an open set of the
parameter space into the unit sphere of the same dimension. By the inverse
function theorem it is an open map, so it is an open partial homeomorphism
onto an open subset of the sphere. Two disjoint faces of the middle disk stay
disjoint on a larger ball. These are the inputs of `RimData`, so each face of
`Attachment f h` has a rim chart built from open face charts extending the
attaching maps.

The glued homeomorphism of `attachment_homeomorph_past_rims` is the turn of
the face parameter on the collars of the open face charts it provides. In the
rim charts built from those same face charts it is therefore
`(θ,q) ↦ (O i θ,q)` on the whole chart domain, the rim included. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry

namespace LocalRim

/-- A map between manifolds of the same dimension which is smooth at a point
with injective derivative is open at that point. -/
theorem regular_map_nhds_le {k : ℕ} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (Ambient k) X]
    [TopologicalSpace Y] [ChartedSpace (Ambient k) Y]
    {f : X → Y} {x : X} (smooth : ContMDiffAt (𝓡 k) (𝓡 k) ∞ f x)
    (regular : Injective (mfderiv (𝓡 k) (𝓡 k) f x)) : 𝓝 (f x) ≤ map f (𝓝 x) := by
  let a := extChartAt (𝓡 k) x
  let b := extChartAt (𝓡 k) (f x)
  let z := a x
  let F := writtenInExtChartAt (𝓡 k) (𝓡 k) x f
  have sc : ContDiffAt ℝ ∞ F z := by
    simpa only [F,z,a,writtenInExtChartAt,ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ] using (contMDiffAt_iff.mp smooth).2
  have inj := regular
  rw [(smooth.mdifferentiableAt (by simp)).mfderiv_abuse,
    ModelWithCorners.range_eq_univ,fderivWithin_univ] at inj
  let D := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F z).toLinearMap inj).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt F (D : _ →L[ℝ] _) z := sc.hasStrictFDerivAt (by simp)
  have hx : map a.symm (𝓝 z) = 𝓝 x := by
    simpa only [ModelWithCorners.range_eq_univ,nhdsWithin_univ] using
      map_extChartAt_symm_nhdsWithin_range (I := 𝓡 k) x
  have hy : map b.symm (𝓝 (b (f x))) = 𝓝 (f x) := by
    simpa only [ModelWithCorners.range_eq_univ,nhdsWithin_univ] using
      map_extChartAt_symm_nhdsWithin_range (I := 𝓡 k) (f x)
  have value : F z = b (f x) := by
    change b (f (a.symm (a x))) = _
    rw [a.left_inv (mem_extChartAt_source x)]
  have ev : ∀ᶠ t in 𝓝 z, f (a.symm t) ∈ b.source := by
    have near := smooth.continuousAt (extChartAt_source_mem_nhds (I := 𝓡 k) (f x))
    change f ⁻¹' b.source ∈ map a.symm (𝓝 z)
    rwa [hx]
  have eq : (b.symm ∘ F) =ᶠ[𝓝 z] f ∘ a.symm := by
    filter_upwards [ev] with t ht
    exact b.left_inv ht
  have full := strict.map_nhds_eq_of_equiv
  rw [value] at full
  rw [←hy,←full,←hx,map_map,map_map,Filter.map_congr eq]

variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "T" => RoundBall.Boundary m
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

omit [NeZero m] in
/-- An open face chart is an open partial homeomorphism from its domain onto
an open subset of the sphere. -/
theorem openPartialHomeomorph_of_openFaceChartOn {F : E → S} {U : Set E}
    (c : OpenFaceChartOn F U) :
    ∃ e : OpenPartialHomeomorph E S, e.source = U ∧ ∀ x, e x = F x := by
  have open_map : IsOpenMap (fun x : U => F x.val) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    have loc := regular_map_nhds_le (c.smooth.contMDiffAt (c.isOpen.mem_nhds x.property))
      (c.regular x.val x.property)
    have sub : map Subtype.val (𝓝 x) = 𝓝 x.val :=
      c.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
    change 𝓝 (F x.val) ≤ map (F ∘ Subtype.val) (𝓝 x)
    rw [←map_map,sub]
    exact loc
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (c.injOn.toPartialEquiv F U)
    c.smooth.continuousOn open_map c.isOpen,rfl,fun _ => rfl⟩

omit [NeZero m] in
/-- Rim data at face `i` from open face charts extending the attaching maps of
both sides of the face and of the other face of the middle disk. Every
sufficiently small width `ε` and every depth `δ < 1` is admissible. -/
theorem exists_rimData (f h : Bool → RoundBall.Source m → S) (i : Bool)
    {F H F' : E → S} {UF UH UF' : Set E} (cF : OpenFaceChartOn F UF)
    (cH : OpenFaceChartOn H UH) (cF' : OpenFaceChartOn F' UF')
    (faceF : ∀ x : RoundBall.Source m, F x.val = f i x)
    (faceH : ∀ x : RoundBall.Source m, H x.val = h i x)
    (faceF' : ∀ x : RoundBall.Source m, F' x.val = f (!i) x)
    (apart : Disjoint (range (f i)) (range (f (!i)))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ D : RimData f h i, D.ε = ε ∧ D.δ = δ ∧ (∀ x, D.F x = F x) ∧ ∀ x, D.H x = H x := by
  obtain ⟨eF,sF,coeF⟩ := openPartialHomeomorph_of_openFaceChartOn cF
  obtain ⟨eH,sH,coeH⟩ := openPartialHomeomorph_of_openFaceChartOn cH
  have unit : Disjoint (F '' closedBall (0:E) 1) (F' '' closedBall (0:E) 1) := by
    refine apart.mono ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(faceF ⟨x,hx⟩).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(faceF' ⟨x,hx⟩).symm⟩
  obtain ⟨δ₁,hδ₁,inF,-,disj⟩ := OpenFaceChartOn.exists_disjoint_scale cF cF' unit
  obtain ⟨δ₂,hδ₂,inH⟩ := cH.exists_scale
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun ε ε0 εle ε1 δ δ0 δ1 => ?_⟩
  have le₁ : ε ≤ δ₁ := εle.trans (min_le_left _ _)
  have le₂ : ε ≤ δ₂ := εle.trans (min_le_right _ _)
  have sub₁ : ball (0:E) (1+ε) ⊆ closedBall (0:E) (1+δ₁) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have sub₂ : ball (0:E) (1+ε) ⊆ closedBall (0:E) (1+δ₂) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨{
    F := eF
    H := eH
    ε := ε
    δ := δ
    ε_pos := ε0
    ε_lt := ε1
    δ_pos := δ0
    δ_lt := δ1
    sourceF := by
      rw [sF]
      exact sub₁.trans inF
    sourceH := by
      rw [sH]
      exact sub₂.trans inH
    faceF := fun x => (coeF x.val).trans (faceF x)
    faceH := fun x => (coeH x.val).trans (faceH x)
    apart := by
      refine disj.mono ?_ ?_
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨x,sub₁ hx,(coeF x).symm⟩
      · rintro _ ⟨x,rfl⟩
        exact ⟨x.val,closedBall_subset_closedBall (by linarith) x.property,faceF' x⟩ },
    rfl,rfl,coeF,coeH⟩

/-- Two arbitrary three-disk attachments, with no relative framing condition.
At each face both attachments have rim charts, built from open face charts
extending the attaching maps, in which the glued homeomorphism is the turn
`(θ,q) ↦ (O i θ,q)` of the rim direction. The half-plane coordinate normal to
the rim is unchanged on the whole chart domain, the rim included. -/
theorem rimCharts_past_rims
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true))) :
    ∃ M : FaceMatch f g h k, ∀ i, ∃ (D : RimData f h i) (D' : RimData g k i),
      D'.ε = D.ε ∧ D'.δ = D.δ ∧
      (∀ x : RoundBall.Source m, 1 - D.ε < ‖x.val‖ →
        Attachment.middle f h (f i x).val ∈ D.rimChart.source) ∧
      (∀ y ∈ D.rimChart.target, (turn (M.O i) y.1,y.2) ∈ D'.rimChart.target ∧
        M.homeomorph (D.rimChart.symm y) = D'.rimChart.symm (turn (M.O i) y.1,y.2)) ∧
      (∀ q ∈ D.rimChart.source, M.homeomorph q ∈ D'.rimChart.source ∧
        D'.rimChart (M.homeomorph q) = (turn (M.O i) (D.rimChart q).1,(D.rimChart q).2)) := by
  obtain ⟨F,G,H,K,ε,M,hε,ext,charts,-,-,collars⟩ :=
    attachment_homeomorph_past_rims f g h k smooth inj reg apartf apartg
  refine ⟨M,fun i => ?_⟩
  obtain ⟨UF,cF⟩ := charts F (by simp) i
  obtain ⟨UF',cF'⟩ := charts F (by simp) (!i)
  obtain ⟨UH,cH⟩ := charts H (by simp) i
  obtain ⟨UG,cG⟩ := charts G (by simp) i
  obtain ⟨UG',cG'⟩ := charts G (by simp) (!i)
  obtain ⟨UK,cK⟩ := charts K (by simp) i
  have apf : Disjoint (range (f i)) (range (f (!i))) := by
    cases i
    · exact apartf
    · exact apartf.symm
  have apg : Disjoint (range (g i)) (range (g (!i))) := by
    cases i
    · exact apartg
    · exact apartg.symm
  obtain ⟨ε₁,hε₁,mk₁⟩ := exists_rimData f h i cF cH cF' (fun x => (ext i x).1)
    (fun x => (ext i x).2.2.1) (fun x => (ext (!i) x).1) apf
  obtain ⟨ε₂,hε₂,mk₂⟩ := exists_rimData g k i cG cK cG' (fun x => (ext i x).2.1)
    (fun x => (ext i x).2.2.2) (fun x => (ext (!i) x).2.1) apg
  have half : (0:ℝ) < 1/2 := by norm_num
  have η0 : 0 < min (min ε₁ ε₂) (min ε (1/2)) := lt_min (lt_min hε₁ hε₂) (lt_min hε half)
  have η₁ : min (min ε₁ ε₂) (min ε (1/2)) ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have η₂ : min (min ε₁ ε₂) (min ε (1/2)) ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have ηε : min (min ε₁ ε₂) (min ε (1/2)) ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have η1 : min (min ε₁ ε₂) (min ε (1/2)) < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨D,Dε,Dδ,DF,DH⟩ := mk₁ _ η0 η₁ η1 (1/4) (by norm_num) (by norm_num)
  obtain ⟨D',D'ε,D'δ,D'F,D'H⟩ := mk₂ _ η0 η₂ η1 (1/4) (by norm_num) (by norm_num)
  have inside : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → p.2 ∈ closedBall (0:E) (1+ε) := by
    intro p hp
    rw [Dε] at hp
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hp)
  refine ⟨D,D',D'ε.trans Dε.symm,D'δ.trans Dδ.symm,D.face_mem_source,?_⟩
  refine rimChart_turn D D' (D'ε.trans Dε.symm) (D'δ.trans Dδ.symm) (by rw [Dδ]) (M.O i)
    (Φ := M.homeomorph) ?_ ?_
  · intro p hp lo hi
    have e₁ : innerCollar D.F p = innerCollar (F i) p := by
      rw [innerCollar,innerCollar,DF]
    have e₂ : innerCollar D'.F (seamTurn (M.O i) p) =
        innerCollar (G i) (seamTurn (M.O i) p) := by
      rw [innerCollar,innerCollar,D'F]
    rw [e₁,e₂]
    exact (collars i p (inside p hp)).1 lo hi
  · intro p hp lo hi
    have e₁ : outerCollar D.H p = outerCollar (H i) p := by
      rw [outerCollar,outerCollar,DH]
    have e₂ : outerCollar D'.H (seamTurn (M.O i) p) =
        outerCollar (K i) (seamTurn (M.O i) p) := by
      rw [outerCollar,outerCollar,D'H]
    rw [e₁,e₂]
    exact (collars i p (inside p hp)).2 lo hi

end LocalRim

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.openPartialHomeomorph_of_openFaceChartOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.exists_rimData,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rimCharts_past_rims] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rimCharts_past_rims
