import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import ExtendibilityPaper.SectionNine.BridgeFrameAssembly
import ExtendibilityPaper.SectionNine.BridgeFrameWidth
import ExtendibilityPaper.SectionNine.BridgeFramePorts

/-! Transport a collared material handle through its open source charts,
while carrying both annular ends by ambient diffeomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : ImmersedRegion d M N)

/-- Source neighborhoods for the two caps and a material cylinder.
The coordinate map extends across the joins on the original manifold. -/
structure HandleCharts (M V : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  left : Set M
  right : Set M
  neck : Set M
  open_left : IsOpen left
  open_right : IsOpen right
  open_neck : IsOpen neck
  disjoint : Disjoint left right
  cover : ∀ x, x∈left ∨ x∈right ∨ x∈neck
  chart : M → ℝ × V
  smooth_chart : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ × V) ∞ chart neck
  regular_chart : ∀ x∈neck, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,ℝ × V) chart x)

variable (C : HandleCharts (d:=d) M V)

/-- An explicit cylinder regular homotopy and its physical end motions
give one regular homotopy on the original fixed material source. -/
theorem glue_chart_motion (G : ℝ → ℝ × V → Ambient d)
    (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (hreg : ∀ t∈Icc (0:ℝ) 1, ∀ x∈C.neck, Injective (fderiv ℝ (G t) (C.chart x)))
    (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2))
    (hJ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2))
    (hL : ∀ t∈Icc (0:ℝ) 1, ∀ x∈C.left ∩ C.neck, G t (C.chart x)=H t (f.map x))
    (hR : ∀ t∈Icc (0:ℝ) 1, ∀ x∈C.right ∩ C.neck, G t (C.chart x)=J t (f.map x)) :
    ∃ q : ℝ → ImmersedRegion d M N, (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ t x, x∈C.left → (q t).map x=H (Real.smoothTransition t) (f.map x)) ∧
      (∀ t x, x∈C.right → (q t).map x=J (Real.smoothTransition t) (f.map x)) ∧
      ∀ t x, x∈C.neck → (q t).map x=G (Real.smoothTransition t) (C.chart x) := by
  let b := Real.smoothTransition
  have hb : ∀ t, b t∈Icc (0:ℝ) 1 := fun t => ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  let U : Fin 3 → Set M := ![C.left,C.right,C.neck]
  let A (P : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (t : ℝ) (x : M) := P (b t) (f.map x)
  let F : Fin 3 → ℝ → M → Ambient d := ![A H,A J,fun t x => G (b t) (C.chart x)]
  have hPost (P : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
      (hp : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P z.1 z.2)) :
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (Function.uncurry (A P)) :=
    f.contMDiff_postcompose_family (fun t => P (b t)) (hp.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  have hNeck : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × M => G (b z.1) (C.chart z.2)) (univ ×ˢ C.neck) := by
    have hp : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡∂ d)) 𝓘(ℝ,ℝ × (ℝ × V)) ∞
        (fun z : ℝ × M => (b z.1,C.chart z.2)) (univ ×ˢ C.neck) :=
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).contMDiffOn).prodMk_space
        (C.smooth_chart.comp contMDiff_snd.contMDiffOn (fun _ h => h.2))
    exact hG.contMDiff.comp_contMDiffOn hp
  obtain ⟨q,hq,hs,he⟩ := glue_material_maps f U
    (fun j => by fin_cases j <;> first | exact C.open_left | exact C.open_right | exact C.open_neck)
    (fun x => by rcases C.cover x with h|h|h; exact ⟨0,h⟩; exact ⟨1,h⟩; exact ⟨2,h⟩) F
    (fun j => by fin_cases j <;> first | exact (hPost H hH).contMDiffOn | exact (hPost J hJ).contMDiffOn | exact hNeck)
    (by
      intro j t x hx
      fin_cases j
      · exact (f.postcompose (H (b t))).differential_injective x
      · exact (f.postcompose (J (b t))).differential_injective x
      · change Injective (mfderiv (𝓡∂ d) (𝓡 d) (G (b t) ∘ C.chart) x)
        have hg' : ContDiff ℝ ∞ (G (b t)) := hG.comp ((contDiff_const (c:=b t)).prodMk contDiff_id)
        rw [mfderiv_comp x (hg'.contMDiff.mdifferentiableAt (by simp))
          (((C.smooth_chart x hx).contMDiffAt (C.open_neck.mem_nhds hx)).mdifferentiableAt (by simp)),
          mfderiv_eq_fderiv]
        exact (hreg _ (hb t) _ hx).comp (C.regular_chart x hx))
    (by
      intro i j t x hi hj
      fin_cases i <;> fin_cases j
      · rfl
      · exact (disjoint_left.mp C.disjoint hi hj).elim
      · exact (hL _ (hb _) _ ⟨hi,hj⟩).symm
      · exact (disjoint_left.mp C.disjoint hj hi).elim
      · rfl
      · exact (hR _ (hb _) _ ⟨hi,hj⟩).symm
      · exact hL _ (hb _) _ ⟨hj,hi⟩
      · exact hR _ (hb _) _ ⟨hj,hi⟩
      · rfl)
  exact ⟨q,hq,hs,he 0,he 1,he 2⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
