import ExtendibilityPaper.SectionNine.BridgeFrameMaterialStraight
import ExtendibilityPaper.SectionNine.BridgeFrameJoin
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialRoundify

/-! Tame straightening from the actual unshrunk marked material cylinder
to a protected affine tube on the original smooth bridge source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- Start at arbitrary positive material width, choose the thin width
constructively, and preserve the two entire marked end pieces and clearance
through one uniformly tame deformation. -/
theorem tame_full_width_straightening (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g) (P : AffinePorts g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (hmaterial : ∀ x∈C.neck, f.map x=g (C.chart x))
    (hrg : ∀ k∈Icc (0:ℝ) 1, 0<k → ∀ x∈C.neck, Injective (fderiv ℝ g (compress k (C.chart x))))
    (R₀ : ℝ) (hchart : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖(C.chart x).2‖≤R₀)
    (hleft : ∀ x∈C.left∩C.neck, (C.chart x).1≤P.width/3)
    (hright : ∀ x∈C.right∩C.neck, 1-P.width≤(C.chart x).1)
    (q c : Ambient d) {R S δ : ℝ} (hR : 0<R) (hS : 0<S) (hδ : 0≤δ)
    (hdis : Disjoint (ball q R) (ball c S))
    (hsep : ∀ x∈closedBall q R, ∀ y∈closedBall c S, δ≤dist x y)
    (L : PortSheet g (closedBall q R)) (D : PortSheet g (closedBall c S))
    (hL : MapsTo C.chart (C.left∩C.neck) L.sheet) (hD : MapsTo C.chart (C.right∩C.neck) D.sheet)
    {n : f.UnitNormal} {a : ℝ} (collar : f.InnerNormalCollar n a) (ha : 0<a) :
    ∃ (ε : ℝ) (_ : 0<ε) (p : I → TameParameterSpace.Point f.boundary ε)
      (k : ℝ) (_ : 0<k) (v : V) (T : ℝ), Continuous p ∧
      (∀ x, (p 0).f.map x=f.map x) ∧
      (∀ t, ∃ H J : Ambient d ≃ₘ[ℝ] Ambient d,
        (∀ x∈C.left, (p t).f.map x=H (f.map x)) ∧ (∀ x∈C.right, (p t).f.map x=J (f.map x)) ∧
        ∀ x∈H '' closedBall q R, ∀ y∈J '' closedBall c S, δ≤dist x y) ∧
      ∀ x∈C.neck, (p 1).f.map x=g 0+P.first (compress k (C.chart x))+
        (weight (P.width/3) (2*P.width/3) (C.chart x).1*T) • P.first (0,v) := by
  obtain ⟨r,hr,hstraight⟩ := straighten_thin_handle (M:=M) (N:=N) hg hreg P
  let b := max R₀ 1
  have hb : 0<b := zero_lt_one.trans_le (le_max_right _ _)
  let k := min 1 (r/b)
  have hk : 0<k := lt_min one_pos (div_pos hr hb)
  have hk' : k≤1 := min_le_left _ _
  have hb' : k*b≤r := (le_div_iff₀ hb).mp (min_le_right _ _)
  obtain ⟨p,H,J,hpb,hps,hp₀,hpL,hpR,hpfix,hp₁⟩ :=
    thin_material_handle f C g hg hmaterial hrg L D hL hD k hk hk'
  obtain ⟨m⟩ := hstraight (p 1) C k hk hp₁ (fun x hx => ⟨(hchart x hx).1,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left ((hchart _ hx).2.trans (le_max_left _ _)) hk.le).trans hb'⟩)
    hleft hright q c R S δ hR hS hδ hdis hsep
  obtain ⟨Q,hQ,hQ₀,hQ₁,hphase⟩ := join_material_paths p m.path hps m.smooth (fun x => (m.start x).symm)
  have hbound (t : ℝ) : f.boundary=(Q t).boundary := by
    obtain ⟨s,_,h|h⟩ := hphase t
    · rw [h,hpb]
    · rw [h,m.boundary,hpb]
  obtain ⟨ε,hε,path,hpath,hmap⟩ := collar.exists_uniform_tame_unitInterval ha Q hbound hQ
  refine ⟨ε,hε,path,k,hk,m.vector,m.length,hpath,?_,?_,?_⟩
  · intro x
    rw [hmap]
    change (Q 0).map x=_
    rw [hQ₀,hp₀]
  · intro t
    obtain ⟨s,_,h|h⟩ := hphase t
    · refine ⟨H s,J s,fun x hx => ?_,fun x hx => ?_,?_⟩
      · rw [hmap,h,hpL _ _ hx]
      · rw [hmap,h,hpR _ _ hx]
      · rw [(hpfix _).1,(hpfix _).2]
        exact hsep
    · refine ⟨(H 1).trans (m.left s),(J 1).trans (m.right s),fun x hx => ?_,fun x hx => ?_,?_⟩
      · rw [hmap,h,m.left_track _ _ hx,hpL _ _ hx]
        rfl
      · rw [hmap,h,m.right_track _ _ hx,hpR _ _ hx]
        rfl
      · change ∀ x∈(m.left s ∘ H 1) '' _, ∀ y∈(m.right s ∘ J 1) '' _, δ≤dist x y
        rw [image_comp,image_comp,(hpfix 1).1,(hpfix 1).2]
        exact m.clearance _
  · intro x hx
    rw [hmap]
    change (Q 1).map x=_
    rw [hQ₁,m.endpoint _ hx]

end ExtendibilityPaper.SectionNine.BridgeFrame
