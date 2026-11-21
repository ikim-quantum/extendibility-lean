import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! Glue end and tube motions on the fixed material manifold. Spatial
overlaps are open neighborhoods, so equality of the maps on an overlap also
gives equality of their full differentials. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (f : ImmersedRegion d M N)

/-- A jointly smooth local immersion on each member of an open material
cover defines a single regular homotopy on the original boundary marking. -/
theorem glue_material_maps {J : Type*} (U : J → Set M) (hU : ∀ j, IsOpen (U j))
    (cover : ∀ x, ∃ j, x∈U j) (F : J → ℝ → M → Ambient d)
    (hs : ∀ j, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (Function.uncurry (F j))
      (univ ×ˢ U j))
    (hi : ∀ j t x, x∈U j → Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (F j t) x))
    (agree : ∀ i j t x, x∈U i → x∈U j → F i t x=F j t x) :
    ∃ q : ℝ → ImmersedRegion d M N, (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      ∀ j t x, x∈U j → (q t).map x=F j t x := by
  classical
  let G (t : ℝ) (x : M) := F (cover x).choose t x
  have heq (j t x) (hx : x∈U j) : G t x=F j t x := agree _ _ _ _ (cover x).choose_spec hx
  have hG : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (Function.uncurry G) := by
    rintro ⟨t,x⟩
    obtain ⟨j,hx⟩ := cover x
    have hN : univ ×ˢ U j ∈ 𝓝 (t,x) := (isOpen_univ.prod (hU j)).mem_nhds ⟨mem_univ _,hx⟩
    apply ((hs j _ ⟨mem_univ _,hx⟩).contMDiffAt hN).congr_of_eventuallyEq
    filter_upwards [hN] with z hz
    exact heq j _ _ hz.2
  have hreg (t : ℝ) (x : M) : Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (G t) x) := by
    obtain ⟨j,hx⟩ := cover x
    have h : G t=ᶠ[𝓝 x] F j t := by
      filter_upwards [(hU j).mem_nhds hx] with z hz using heq j t z hz
    rw [h.mfderiv_eq]
    exact hi j t x hx
  let q (t : ℝ) : ImmersedRegion d M N := {
    boundary := f.boundary
    map := ⟨G t, hG.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)⟩
    differential_injective := hreg t }
  exact ⟨q,fun _ => rfl,hG,heq⟩

/-- Simultaneous cap and tube transport also works when the closures of the
two end balls touch. Only the two compact attachment tracks must be disjoint.
The smooth clock extends the homotopy constantly beyond its endpoints. -/
theorem carry_two_caps (U V T : Set M) (hU : IsOpen U) (hV : IsOpen V) (hT : IsOpen T)
    (hdUV : Disjoint U V) (hc : ∀ x, x∈U ∨ x∈V ∨ x∈T)
    (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (hH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2))
    (hJ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2))
    (hH₀ : ∀ x, H 0 x=x) (hJ₀ : ∀ x, J 0 x=x)
    {K L : Set (Ambient d)} (hK : IsCompact K) (hL : IsCompact L)
    (hk : MapsTo f.map (U ∩ T) K) (hl : MapsTo f.map (V ∩ T) L)
    (hd : ∀ t∈Icc (0:ℝ) 1, Disjoint (H t '' K) (J t '' L)) :
    ∃ (A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (q : ℝ → ImmersedRegion d M N),
      (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ t x, x∈U → (q t).map x=H (Real.smoothTransition t) (f.map x)) ∧
      (∀ t x, x∈V → (q t).map x=J (Real.smoothTransition t) (f.map x)) ∧
      (∀ t x, x∈T → (q t).map x=A (Real.smoothTransition t) (f.map x)) ∧
      ∀ x, (q 0).map x=f.map x := by
  obtain ⟨A,hA,hA₀,ha⟩ := simultaneous_tracking H J hK hL hH hJ hd
  let D : Fin 3 → Set M := ![U,V,T]
  let P : Fin 3 → ℝ → Ambient d ≃ₘ[ℝ] Ambient d := ![H,J,A]
  let F (j : Fin 3) (t : ℝ) (x : M) := P j (Real.smoothTransition t) (f.map x)
  have hP (j : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P j z.1 z.2) := by
    fin_cases j <;> first | exact hH | exact hJ | exact hA
  have hFT (j : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P j (Real.smoothTransition z.1) z.2) :=
    (hP j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hUT (t : ℝ) (x : M) (h : x∈U∩T) :
      A (Real.smoothTransition t) (f.map x)=H (Real.smoothTransition t) (f.map x) := by
    simpa only [hH₀] using (ha _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩).1 _ (hk h)
  have hVT (t : ℝ) (x : M) (h : x∈V∩T) :
      A (Real.smoothTransition t) (f.map x)=J (Real.smoothTransition t) (f.map x) := by
    simpa only [hJ₀] using (ha _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩).2 _ (hl h)
  obtain ⟨q,hb,hs,hq⟩ := glue_material_maps f D (fun j => by fin_cases j <;> assumption)
    (fun x => by rcases hc x with h|h|h
                 · exact ⟨0,h⟩
                 · exact ⟨1,h⟩
                 · exact ⟨2,h⟩) F
    (fun j => (f.contMDiff_postcompose_family (fun t => P j (Real.smoothTransition t)) (hFT j)).contMDiffOn)
    (fun j t x _ => (f.postcompose (P j (Real.smoothTransition t))).differential_injective x)
    (by
      intro i j t x hi hj
      fin_cases i <;> fin_cases j
      · rfl
      · exact (disjoint_left.mp hdUV hi hj).elim
      · exact (hUT _ _ ⟨hi,hj⟩).symm
      · exact (disjoint_left.mp hdUV hj hi).elim
      · rfl
      · exact (hVT _ _ ⟨hi,hj⟩).symm
      · exact hUT _ _ ⟨hj,hi⟩
      · exact hVT _ _ ⟨hj,hi⟩
      · rfl)
  refine ⟨A,q,hb,hs,hq 0,hq 1,hq 2,?_⟩
  intro x
  rcases hc x with h|h|h
  · exact (hq 0 0 x h).trans (by simpa [F,P] using hH₀ (f.map x))
  · exact (hq 1 0 x h).trans (by simpa [F,P] using hJ₀ (f.map x))
  · exact (hq 2 0 x h).trans (by simpa [F,P] using hA₀ (f.map x))

end ExtendibilityPaper.SectionNine.BridgeFrame
