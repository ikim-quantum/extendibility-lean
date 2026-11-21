import Mathlib.Analysis.Normed.Module.Connected
import ExtendibilityPaper.SectionNine.BridgeFrameSmoothSource
import ExtendibilityPaper.SectionNine.BridgeSpineCompatibleMarks

/-! Relative orientation of two immersions of the same material source.
The quotient of their Jacobians is continuous, including on its boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

def materialJacobian (f : ImmersedRegion d M N) (x : M) : ℝ :=
  LinearMap.det (mfderiv (𝓡∂ d) (𝓡 d) f.map x).toLinearMap

theorem materialJacobian_ne (f : ImmersedRegion d M N) (x : M) : materialJacobian f x≠0 :=
  (LinearEquiv.ofInjectiveEndo _ (f.differential_injective x)).isUnit_det'.ne_zero

/-- Changing the material chart multiplies both Jacobians by the same nonzero determinant. -/
theorem continuous_relative_jacobian (f j : ImmersedRegion d M N) :
    Continuous (fun x => materialJacobian f x / materialJacobian j x) := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := extChartAt (𝓡∂ d) x
  let D (g : ImmersedRegion d M N) (z : Ambient d) :=
    fderivWithin ℝ (g.map ∘ b.symm) b.target z
  let J (g : ImmersedRegion d M N) (z : Ambient d) := LinearMap.det (D g z).toLinearMap
  have cJ (g) : ContinuousOn (J g) b.target := by
    have h : ContDiffOn ℝ ∞ (g.map ∘ b.symm) b.target :=
      (g.map.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=𝓡∂ d) (n:=∞) x)).contDiffOn
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (h.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target x) (by simp))
  have chart (z : Ambient d) (hz : z∈b.target) :
      ∃ c : ℝ, c≠0 ∧ ∀ g, J g z=materialJacobian g (b.symm z)*c := by
    obtain ⟨B,hB⟩ := isInvertible_mfderivWithin_extChartAt_symm (I:=𝓡∂ d) hz
    refine ⟨LinearMap.det B.toLinearMap,B.toLinearEquiv.isUnit_det'.ne_zero,?_⟩
    intro g
    have h := (mdifferentiableWithinAt_extChartAt_symm (I:=𝓡∂ d) hz).hasMFDerivWithinAt
    rw [←hB] at h
    let F : Ambient d → Ambient d := g.map ∘ b.symm
    let A : Ambient d →L[ℝ] Ambient d := mfderiv (𝓡∂ d) (𝓡 d) g.map (b.symm z)
    let B' : Ambient d →L[ℝ] Ambient d := B.toContinuousLinearMap
    have deriv : HasFDerivWithinAt F (A.comp B') b.target z :=
      ((g.map.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
      (h.mono (extChartAt_target_subset_range (I:=𝓡∂ d) x))).hasFDerivWithinAt
    have eq : fderivWithin ℝ F b.target z = A.comp B' :=
      deriv.fderivWithin (uniqueDiffOn_extChartAt_target (I:=𝓡∂ d) x z hz)
    change LinearMap.det (fderivWithin ℝ F b.target z).toLinearMap=_
    rw [eq]
    exact LinearMap.det_comp _ _
  have ratio : ContinuousOn (fun z => J f z / J j z) b.target := (cJ f).div (cJ j) (by
    intro z hz
    obtain ⟨c,hc,e⟩ := chart z hz
    rw [e]; exact mul_ne_zero (materialJacobian_ne _ _) hc)
  have hc := ratio.comp (continuousOn_extChartAt (I:=𝓡∂ d) x) (fun _ hy => b.map_source hy)
  have cr : ContinuousOn (fun y => materialJacobian f y / materialJacobian j y) b.source := by
    refine hc.congr (fun y hy => ?_)
    obtain ⟨c,nz,e⟩ := chart (b y) (b.map_source hy)
    change _=J f (b y)/J j (b y)
    rw [e,e,b.left_inv hy,mul_div_mul_right _ _ nz]
  exact (cr x (mem_extChartAt_source x)).continuousAt ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))

theorem relative_jacobian_sign (f j : ImmersedRegion d M N) {S : Set M} (connected : IsPreconnected S)
    {x y : M} (hx : x∈S) (hy : y∈S) :
    0 < (materialJacobian f x / materialJacobian j x) * (materialJacobian f y / materialJacobian j y) := by
  let a (p : M) := materialJacobian f p / materialJacobian j p
  have nz (p) : a p≠0 := div_ne_zero (materialJacobian_ne _ _) (materialJacobian_ne _ _)
  have no (p q : M) (hp : p∈S) (hq : q∈S) (neg : a p<0) (pos : 0<a q) : False := by
    obtain ⟨w,_,hw⟩ := connected.intermediate_value hp hq
      (continuous_relative_jacobian f j).continuousOn (show 0∈Icc (a p) (a q) from ⟨neg.le,pos.le⟩)
    exact nz w hw
  rcases lt_or_gt_of_ne (nz x) with h|h <;> rcases lt_or_gt_of_ne (nz y) with k|k
  · exact mul_pos_of_neg_of_neg h k
  · exact (no x y hx hy h k).elim
  · exact (no y x hy hx k h).elim
  · exact mul_pos h k

/-- Both labeled spheres lie in one connected part of the round source,
including their boundary points. -/
theorem connected_round_faces (hd : 2≤d) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2) :
    ∃ S ⊆ roundSource u v r, IsPreconnected S ∧ sphere u r ∪ sphere v r ⊆ S := by
  have nv := mark_center_distance u v hu hv sep
  have nu := mark_center_distance v u hv hu (by rwa [dist_comm])
  have pair := parallelogram_law_with_norm ℝ u v
  rw [nu,nv] at pair
  have gap : 2≤‖u-v‖ := sep
  have sum : u+v=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u+v),sq_nonneg (‖u-v‖-2)])
  have opp : v= -u := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact sum
  let axis (t : ℝ) := t • u
  let I := Icc (r-1) (1-r)
  let L := axis '' I
  have bounds : r-1≤1-r := by linarith
  have normAxis (t : ℝ) : ‖axis t‖=|t| := by simp [axis,norm_smul,Real.norm_eq_abs,nu]
  have du (t : ℝ) : dist (axis t) u=|t-1| := by
    rw [dist_eq_norm,show axis t-u=(t-1) • u by simp [axis,sub_smul],norm_smul,Real.norm_eq_abs,nu,mul_one]
  have dv (t : ℝ) : dist (axis t) v=|t+1| := by
    rw [opp,dist_eq_norm,show axis t- -u=(t+1) • u by simp [axis,add_smul],norm_smul,Real.norm_eq_abs,nu,mul_one]
  have path : L⊆roundSource u v r := by
    rintro _ ⟨t,ht,rfl⟩
    change r-1≤t ∧ t≤1-r at ht
    change dist (axis t) 0≤3 ∧ ¬(dist (axis t) u<r ∨ dist (axis t) v<r)
    rw [dist_zero_right,normAxis,du,dv,abs_of_nonpos (show t-1≤0 by linarith [ht.2]),
      abs_of_nonneg (show 0≤t+1 by linarith [ht.1])]
    exact ⟨abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,by push_neg; constructor <;> linarith [ht.1,ht.2]⟩
  have shell (a b : Ambient d) (ha : ‖a‖≤1) (hab : 2≤dist a b) {x} (hx : x∈sphere a r) :
      x∈closedBall 0 3 ∧ x∉ball a r ∧ x∉ball b r := by
    have e : dist x a=r := hx
    have h1 := dist_triangle x a 0
    have h2 := dist_triangle a x b
    rw [dist_zero_right] at h1
    rw [dist_comm a x,e] at h2
    exact ⟨by change dist x 0≤3; rw [dist_zero_right]; linarith [show dist a 0=‖a‖ from dist_zero_right a],
      fun h => (not_lt_of_ge e.ge) h,fun h => by linarith [show dist x b<r from h]⟩
  have rank : 1<Module.rank ℝ (Ambient d) := Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient] using (show 1<d by omega))
  have ca : Continuous axis := continuous_id.smul continuous_const
  have conn : IsPreconnected L := isPreconnected_Icc.image axis ca.continuousOn
  have endu : axis (1-r)∈sphere u r := by change dist _ _=_; rw [du,abs_of_nonpos (by linarith)]; ring
  have endv : axis (r-1)∈sphere v r := by change dist _ _=_; rw [dv,abs_of_nonneg (by linarith)]; ring
  have cu := IsPreconnected.union (axis (1-r)) (show axis (1-r)∈L from ⟨_,⟨bounds,le_rfl⟩,rfl⟩)
    endu (show IsPreconnected L from conn) (isPreconnected_sphere rank u r)
  refine ⟨(L ∪ sphere u r) ∪ sphere v r,?_,IsPreconnected.union (axis (r-1))
    (Or.inl (show axis (r-1)∈L from ⟨_,⟨le_rfl,bounds⟩,rfl⟩)) endv cu (isPreconnected_sphere rank v r),?_⟩
  · rintro x ((hx|hx)|hx)
    · exact path hx
    · obtain ⟨h,a,b⟩ := shell u v hu sep hx
      exact ⟨h,not_or.mpr ⟨a,b⟩⟩
    · obtain ⟨h,b,a⟩ := shell v u hv (by rwa [dist_comm]) hx
      exact ⟨h,not_or.mpr ⟨a,b⟩⟩
  · rintro x (h|h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- The actual material Jacobian ratio has the same sign at any two
labeled boundary points of an immersed, round-charted bridge. -/
theorem round_face_orientation [CompactSpace M] (hd : 2≤d) (f j : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    {x y : M} (hx : j.map x∈sphere u r ∪ sphere v r) (hy : j.map y∈sphere u r ∪ sphere v r) :
    0 < (materialJacobian f x / materialJacobian j x) * (materialJacobian f y / materialJacobian j y) := by
  letI : Nonempty M := ⟨x⟩
  obtain ⟨S,sub,connected,faces⟩ := connected_round_faces hd u v hu hv sep hr hl
  let e := invFun j.map
  have into {z} (hz : z∈S) : z∈range j.map := model.symm ▸ sub hz
  have ce : ContinuousOn e S := (j.map.contMDiff.continuous.isClosedEmbedding ij).isEmbedding.continuousOn_iff.mpr
    (continuousOn_id.congr (fun z hz => invFun_eq (into hz)))
  apply relative_jacobian_sign f j (connected.image e ce)
  · exact ⟨_,faces hx,leftInverse_invFun ij x⟩
  · exact ⟨_,faces hy,leftInverse_invFun ij y⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
