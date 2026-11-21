import ExtendibilityPaper.SectionNine.BridgeSpineNeck
import ExtendibilityPaper.SectionNine.BridgeSpineNeckCuts

/-! Put two prescribed material immersions into the same neck coordinates.
Agreement on the end collars gives exact germs at both attachments. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

theorem matched_neck_germs (j f h : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r)
    (same : EqOn f.map h.map (j.map ⁻¹' (ball u a ∪ ball v a))) :
    ∃ p q : Ambient d, p=AffineMap.lineMap u v (cutTime r a) ∧
      q=AffineMap.lineMap u v (1-cutTime r a) ∧ p∈ball u a ∧ q∈ball v a ∧ p≠q ∧
      segment ℝ u v ⊆ ball u a ∪ ball v a ∪ segment ℝ p q ∧
      let V := (ℝ ∙ (q-p))ᗮ
      ∃ (B : (ℝ × V) ≃L[ℝ] Ambient d) (e : ℝ × V → M)
        (g k : ℝ × V → Ambient d) (O : Set (ℝ × V)),
        (∀ s : ℝ, p+B (s,0)=AffineMap.lineMap p q s) ∧ IsOpen O ∧
        (∀ s∈Icc (0:ℝ) 1, (s,0)∈O) ∧ (∀ z∈O, j.map (e z)=p+B z) ∧
        ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ k ∧ EqOn g (f.map ∘ e) O ∧ EqOn k (h.map ∘ e) O ∧
        (∀ z∈O, (fderiv ℝ g z).IsInvertible ∧ (fderiv ℝ k z).IsInvertible) ∧
        g =ᶠ[𝓝 0] k ∧ g =ᶠ[𝓝 (1,0)] k := by
  obtain ⟨p,q,pc,qc,hp,hq,hpq,inside,cover⟩ := round_neck_cuts u v hu hv sep hr hra ha
  rw [←model] at inside
  obtain ⟨B,e,axis,reps⟩ := neck_coordinates j ij p q hpq.symm inside
  obtain ⟨g,U,sg,oU,cU,je,eqg,rg⟩ := reps f
  obtain ⟨k,W,sk,oW,cW,_,eqk,rk⟩ := reps h
  let V := (ℝ ∙ (q-p))ᗮ
  let A (z : ℝ × V) := p+B z
  have cA : Continuous A := continuous_const.add B.continuous
  have both (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (s,(0:V))∈U∩W := ⟨cU s hs,cW s hs⟩
  have germ (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (inCap : A (s,0)∈ball u a ∪ ball v a) :
      g =ᶠ[𝓝 (s,(0:V))] k := by
    filter_upwards [(oU.inter oW).mem_nhds (both s hs),
      cA.continuousAt ((isOpen_ball.union isOpen_ball).mem_nhds inCap)] with z hz hc
    calc g z = f.map (e z) := eqg hz.1
         _ = h.map (e z) := same (by change j.map (e z)∈ball u a ∪ ball v a; rw [je z hz.1]; exact hc)
         _ = k z := (eqk hz.2).symm
  refine ⟨p,q,pc,qc,hp,hq,hpq,cover,B,e,g,k,U∩W,axis,oU.inter oW,both,fun z hz => je z hz.1,
    sg,sk,eqg.mono inter_subset_left,eqk.mono inter_subset_right,fun z hz => ⟨rg z hz.1,rk z hz.2⟩,
    germ 0 ⟨le_rfl,zero_le_one⟩ ?_,germ 1 ⟨zero_le_one,le_rfl⟩ ?_⟩
  · change p+B (0,0)∈ball u a ∪ ball v a; rw [axis]; simpa using (Or.inl hp : p∈ball u a ∪ ball v a)
  · change p+B (1,0)∈ball u a ∪ ball v a; rw [axis]; simpa using (Or.inr hq : q∈ball u a ∪ ball v a)

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.matched_neck_germs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
