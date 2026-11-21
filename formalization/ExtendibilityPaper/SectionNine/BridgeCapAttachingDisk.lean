import ExtendibilityPaper.SectionNine.BridgeCapAttachingChart
import ExtendibilityPaper.SectionNine.BridgeCapHemisphereChart
import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath

/-! Place an arbitrary smooth boundary attaching disk in standard position
by a diffeomorphism of the filled end that is a product on its collar. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "Chart" => OpenPartialHomeomorph S E

private def liftedAction (e : Chart) (H : E → E) (n : S) : S := by
  classical
  exact if n ∈ e.source then e.symm (H (e n)) else n

omit [NeZero m] in
private theorem lift_on (e : Chart) (H : E → E) {n : S} (h : n∈e.source) :
    liftedAction e H n=e.symm (H (e n)) := by classical simp [liftedAction,h]

omit [NeZero m] in
private theorem lift_fixed (e : Chart) (H : E → E) {K : Set E} (fix : ∀ x ∉ K, H x=x)
    {n : S} (h : n ∉ e.symm '' K) : liftedAction e H n=n := by
  by_cases hn : n∈e.source
  · have hnK : e n ∉ K := fun hk => h ⟨_,hk,e.left_inv hn⟩
    rw [lift_on e H hn,fix _ hnK,e.left_inv hn]
  · classical simp [liftedAction,hn]

private theorem smooth_lift (e : Chart) (all : e.target=univ) (se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source)
    (si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target) (H : ℝ → E → E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2)) {K : Set E} (hc : IsCompact K)
    (fix : ∀ t x, x ∉ K → H t x=x) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 m)) (𝓡 m) ∞ (fun z : ℝ × S => liftedAction e (H z.1) z.2) := by
  intro z
  by_cases hn : z.2 ∈ e.source
  · have a := (se.contMDiffAt (e.open_source.mem_nhds hn)).comp z
      (show ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡 m)) (𝓡 m) ∞ Prod.snd z from contMDiffAt_snd)
    have b := contMDiffAt_fst.prodMk_space a
    have sm := (si.contMDiffAt (e.open_target.mem_nhds (all ▸ mem_univ (H z.1 (e z.2))))).comp z
      (hs.contMDiff.contMDiffAt.comp z b)
    apply sm.congr_of_eventuallyEq
    filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hn] with y hy
    exact lift_on _ _ hy
  · have comp := hc.image_of_continuousOn (e.symm.continuousOn.mono (show K⊆e.target from all ▸ subset_univ _))
    have outside : z.2 ∉ e.symm '' K := by
      rintro ⟨x,_,eq⟩; exact hn (eq ▸ e.map_target (all ▸ mem_univ x))
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [(comp.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds outside] with y hy
    exact lift_fixed e _ (fix y.1) hy

omit [NeZero m] in
private theorem lift_cancel (e : Chart) (all : e.target=univ) (D : E ≃ₘ[ℝ] E) (n : S) :
    liftedAction e D.symm (liftedAction e D n)=n := by
  by_cases hn : n∈e.source
  · rw [lift_on e D hn,lift_on _ _ (e.map_target (all ▸ mem_univ _)),e.right_inv (all ▸ mem_univ _),
      D.symm_apply_apply,e.left_inv hn]
  · classical simp [liftedAction,hn]

/-- Lift a compactly supported motion in stereographic coordinates over the whole
filled end, retaining the action on every chart point throughout the outer collar. -/
theorem lift_cap_chart_motion_supported (e : Chart) (all : e.target = univ)
    (se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source)
    (si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target)
    (H : ℝ → E ≃ₘ[ℝ] E) (hs : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2))
    (h₀ : ∀ x, H 0 x = x) {K : Set E} (hc : IsCompact K)
    (fix : ∀ t ∈ Icc (0:ℝ) 1, EqOn (H t) id Kᶜ) :
    ∃ (A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {r : ℝ}, 3/4 ≤ r → A (r • n.val) = r • (φ n : Ambient (m+1))) ∧
      (∀ n ∈ e.source, φ n = e.symm (H 1 (e n))) ∧ EqOn φ id e.sourceᶜ := by
  let H' (t : ℝ) := H (Real.smoothTransition t)
  have hi := SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hs
  have fixed (t : ℝ) (x : E) (hx : x∉K) : H' t x=x :=
    fix _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ hx
  have sf := smooth_lift e all se si (fun t => H' t)
    (hs.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)) hc fixed
  have sb := smooth_lift e all se si (fun t => (H' t).symm)
    (hi.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)) hc
    (fun t x hx => (H' t).injective (((H' t).apply_symm_apply x).trans (fixed t x hx).symm))
  let P (t : ℝ) : SphereMark (m+1) := {
    toFun := liftedAction e (H' t)
    invFun := liftedAction e (H' t).symm
    left_inv := lift_cancel e all (H' t)
    right_inv := lift_cancel e all (H' t).symm
    contMDiff_toFun := sf.comp (contMDiff_const.prodMk contMDiff_id)
    contMDiff_invFun := sb.comp (contMDiff_const.prodMk contMDiff_id) }
  have start (n : S) : P 0 n=n := by
    change liftedAction e _ n=n
    by_cases h : n∈e.source
    · simpa [H',h₀,e.left_inv h] using lift_on e (H' 0) h
    · classical simp [liftedAction,h]
  obtain ⟨A,normA,core,collar⟩ := extend_cap_boundary_motion P sf sb start
  refine ⟨A,P 1,normA,core,collar,?_,?_⟩
  · intro n hn
    change liftedAction e (H' 1) n = _
    rw [lift_on e _ hn]
    simp [H']
  · intro n hn
    change liftedAction e (H' 1) n = n
    simp [liftedAction, show n ∉ e.source from hn]

/-- Lift the chart motion to one ambient radial reparametrization of the ball. -/
theorem lift_cap_chart_motion (e : Chart) (all : e.target = univ)
    (se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source)
    (si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target)
    (H : ℝ → E ≃ₘ[ℝ] E) (hs : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2))
    (h₀ : ∀ x, H 0 x = x) {K : Set E} (hc : IsCompact K)
    (fix : ∀ t ∈ Icc (0:ℝ) 1, EqOn (H t) id Kᶜ) :
    ∃ (A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {r : ℝ}, 3/4 ≤ r → A (r • n.val) = r • (φ n : Ambient (m+1))) ∧
      ∀ n ∈ e.source, φ n = e.symm (H 1 (e n)) := by
  obtain ⟨A,φ,normA,core,collar,act,_⟩ :=
    lift_cap_chart_motion_supported e all se si H hs h₀ hc fix
  exact ⟨A,φ,normA,core,collar,act⟩

/-- An ambient diffeomorphism of the cap straightens an arbitrary smooth
embedded attaching disk on the unit sphere to a closed round hemisphere. The same angular motion is used on every radial
slice of an explicit collar, including across the boundary of the disk. -/
theorem straighten_attaching_disk (f : RoundBall.Source m → RoundBall.Boundary (m+1))
    (sm : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) :
    ∃ (pole : S) (A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : Ambient (m+1))) ∧
      φ '' range f={n | 0 ≤ ⟪pole.val,n.val⟫_ℝ} := by
  obtain ⟨e,D,⟨pole,chart⟩,all,inside,se,si,coord⟩ := attaching_disk_chart f sm inj regular
  obtain ⟨R,hR,_,H,hs,hi,h₀,fix,ends,_⟩ :=
    ((FilledDiskExterior.roundifiable D).change_center 0).exists_prescribed_radius (by norm_num : (0:ℝ)<2)
  obtain ⟨A,φ,normA,core,collar,action⟩ := lift_cap_chart_motion e all se si H hs h₀
    (isCompact_closedBall (0:E) R) (fun t ht x hx => fix t ht x (fun h => hx (ball_subset_closedBall h)))
  refine ⟨pole,A,φ,normA,core,collar,?_⟩
  have mov (x : RoundBall.Source m) : φ (f x)=e.symm (H 1 (D.map x)) := by
    rw [action _ (inside ⟨x,rfl⟩),coord]
  rw [← chart_hemisphere pole,← chart,← ends,image_image,SmoothDiskEmbedding.image,←range_comp,←range_comp,show (φ ∘ f)=(e.symm ∘ H 1) ∘ D.map from funext mov]
  rfl

end ExtendibilityPaper.SectionNine.BridgeSpine
