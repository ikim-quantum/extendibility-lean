import ExtendibilityPaper.SectionNine.BridgeSpineCover

/-! Lift two independent end motions once their small port neighborhoods travel disjointly. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- The common time change first compresses the material bridge, then
translates the entire left collar along a ray, keeping the right one fixed. -/
def slideTime (t : ℝ) := Real.smoothTransition (lastJoinClock t)

theorem lift_port_motions (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) (avoid : Ambient d → Ambient d) :
    ∃ p q : Ambient d, p≠q ∧ avoid p≠q ∧ ∀ ε>0, ∀ H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) →
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2) →
      (∀ x, H 0 x=x) → (∀ x, J 0 x=x) →
      (∀ t∈Icc (0:ℝ) 1, Disjoint (H t '' closedBall p ε) (J t '' closedBall q ε)) →
      ∃ F : ℝ → ImmersedRegion d M N,
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (F z.1).map z.2) ∧
        (∀ x, (F 0).map x=f.map x) ∧ (∀ t, (F t).boundary=f.boundary) ∧
        (∀ t, EqOn (F t).map (H (slideTime t) ∘ f.map) (j.map ⁻¹' closedBall u a)) ∧
        ∀ t, EqOn (F t).map (J (slideTime t) ∘ f.map) (j.map ⁻¹' closedBall v a) := by
  obtain ⟨p,q,diff,diff₁,cover⟩ := compress_to_port_cover j f ij u v hu hv sep hr hra ha model avoid
  refine ⟨p,q,diff,diff₁,?_⟩
  intro ε he H J sH sJ H₀ J₀ separated
  obtain ⟨G,L,R,T,sG,start,bG,still,oL,oR,oT,lr,all,lc,rc,lp,rp⟩ :=
    cover ε he
  obtain ⟨_,Q,bQ,sQ,left,right,_,same⟩ := carry_two_caps (G 1) L R T oL oR oT lr all H J
    sH sJ H₀ J₀ (isCompact_closedBall p ε) (isCompact_closedBall q ε) lp rp separated
  let F := joinedMaterialPath G Q
  refine ⟨F,smooth_joinedMaterialPath G Q sG sQ (fun x => (same x).symm),?_,?_,?_,?_⟩
  · simpa [F,joinedMaterialPath,firstJoinClock] using start
  · intro t; dsimp [F,joinedMaterialPath]; split_ifs
    · exact bG _
    · exact (bQ _).trans (bG 1)
  · intro t x hx
    dsimp only [F,joinedMaterialPath]; split_ifs with ht
    · have z : lastJoinClock t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simpa [slideTime,z,H₀] using still (firstJoinClock t) (Or.inl hx)
    · exact (left _ _ (lc hx)).trans (congrArg _ (still 1 (Or.inl hx)))
  · intro t x hx
    dsimp only [F,joinedMaterialPath]; split_ifs with ht
    · have z : lastJoinClock t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simpa [slideTime,z,J₀] using still (firstJoinClock t) (Or.inr hx)
    · exact (right _ _ (rc hx)).trans (congrArg _ (still 1 (Or.inr hx)))

end ExtendibilityPaper.SectionNine.BridgeSpine
