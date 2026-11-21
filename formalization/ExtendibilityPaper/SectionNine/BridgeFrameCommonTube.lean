import ExtendibilityPaper.SectionNine.BridgeFrameSafeTube

/-! Two physically matched affine port germs admit the same terminal tube,
the same final cap map, and a single lead which protects both deformations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem core_end {g : ℝ × V → E} :
    integratedCore (materialFrame g) (g (0,0)) 1 1=g (0,0)+materialFrame g 0 (1,0) := by
  rw [←straightTube_core (materialFrame g) (g (0,0)) 1 1,straightTube_end]

/-- With both physical affine port germs matched, core paths and intervening
frame loops are unrestricted. The same near translation and terminal distal
map work for both. Each phase retains the full filled-ball clearance. -/
theorem common_tube_endpoint {g h : ℝ × V → E}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgi : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (hhi : ∀ s∈Icc (0:ℝ) 1, (materialFrame h s).IsInvertible)
    (P : AffinePorts g) (Q : AffinePorts h)
    (hp : g (0,0)=h (0,0)) (hz : g (1,0)=h (1,0))
    (hA : P.first=Q.first) (hB : P.last=Q.last) (hw : P.width=Q.width)
    (q c : E) {R S δ : ℝ} (hR : 0<R) (hS : 0<S) (hd : 0≤δ)
    (hdis : Disjoint (ball q R) (ball c S))
    (hsep : ∀ x∈closedBall q R, ∀ y∈closedBall c S, δ≤dist x y) :
    ∃ (v : V) (T : ℝ) (J K : ℝ → E ≃ₘ[ℝ] E),
      ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2) ∧ ContDiff ℝ ∞ (fun z : ℝ × E => K z.1 z.2) ∧
      (∀ x, J 0 x=x ∧ K 0 x=x) ∧ (∀ x, J 1 x=K 1 x) ∧
      (∀ x, neckMotion P v T 1 x=neckMotion Q v T 1 x) ∧
      (∀ t x, J t x=integratedCore (materialFrame g) (g (0,0)) t 1+
        materialFrame g (endTime t) (P.last.symm (x-g (1,0)))) ∧
      (∀ t x, K t x=integratedCore (materialFrame h) (h (0,0)) t 1+
        materialFrame h (endTime t) (Q.last.symm (x-h (1,0)))) ∧
      ∀ t, ∀ x∈closedBall q R, ∀ y∈closedBall c S,
        δ≤dist (x+(leadClock t*T) • P.first (0,v)) (J (frameClock t) y) ∧
        δ≤dist (x+(leadClock t*T) • Q.first (0,v)) (K (frameClock t) y) := by
  obtain ⟨G,J,hJ,hJ₀,hj,hjg⟩ := cap_motion_threshold hg hgi P.first P.last
    (P.last_frame 1 ⟨by linarith [P.width_pos],le_rfl⟩) q c hR hS hd hdis hsep
  obtain ⟨D,K,hK,hK₀,hk,hkh⟩ := cap_motion_threshold hh hhi Q.first Q.last
    (Q.last_frame 1 ⟨by linarith [Q.width_pos],le_rfl⟩) q c hR hS hd hdis hsep
  obtain ⟨v,T,hT,hm,hfar⟩ := exists_transverse_lead P.first.toContinuousLinearMap P.first.injective
    q c (g (0,0)) (max G D)
  have htr : ∀ a : ℝ, 0≤a → dist q c≤dist (q+a • Q.first (0,v)) c := hA ▸ hm
  have hfar' : D≤dist (q+T • Q.first (0,v)) (h (0,0)) := by
    rw [←hA,←hp]
    exact (le_max_right G D).trans hfar
  have he : endTime 1=0 := by norm_num [endTime]
  have hf : materialFrame g 0=materialFrame h 0 := by
    rw [P.first_frame 0 ⟨le_rfl,P.width_pos.le⟩,Q.first_frame 0 ⟨le_rfl,Q.width_pos.le⟩,hA]
  refine ⟨v,T,J,K,hJ,hK,fun x => ⟨hJ₀ x,hK₀ x⟩,?_,?_,hj,hk,?_⟩
  · intro x
    rw [hj,hk,core_end,core_end,he,hf,hp,hz,hB]
  · intro x
    rw [neckMotion_end,neckMotion_end,hA,hw]
    exact congrArg (fun p : E => p+Q.first x+(weight (Q.width/3) (2*Q.width/3) x.1*T) • Q.first (0,v)) hp
  · intro t x hx y hy
    exact ⟨hjg _ _ hT hm ((le_max_left G D).trans hfar) _ _ hx _ hy,
      hkh _ _ hT htr hfar' _ _ hx _ hy⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
