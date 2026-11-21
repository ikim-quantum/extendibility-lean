import ExtendibilityPaper.SectionNine.BridgeCapParametrizedFace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Open attaching coordinates from local smooth extensions at the rim.
No compatibility of the extensions away from the closed face is imposed. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m

/-- At a rim point, a local extension specifies only the values on the disk.
It need not be injective or come with a local inverse. -/
def ExtendsAtDiskRim (f : E → E) : Prop :=
  ∀ x ∈ sphere (0:E) 1, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ g : E → E, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ closedBall 0 1)

private theorem patch_rim_extensions (F : SmoothDiskEmbedding m) (rim : ExtendsAtDiskRim F.ambientMap) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ EqOn g F.ambientMap (closedBall 0 1) := by
  classical
  let B := closedBall (0:E) 1
  let t (x : E) : Set E := if x ∈ B then {F.ambientMap x} else univ
  have convex (x : E) : Convex ℝ (t x) := by
    by_cases h : x ∈ B <;> simp [t,h,convex_singleton,convex_univ]
  have loc (x : E) : ∃ U ∈ 𝓝 x, ∃ g : E → E,
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ B
    · obtain ⟨U,hU,hxU,g,sg,agree⟩ : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
          ∃ g : E → E, ContDiffOn ℝ ∞ g U ∧ EqOn g F.ambientMap (U ∩ B) := by
        by_cases hi : x ∈ ball (0:E) 1
        · exact ⟨_,isOpen_ball,hi,_,F.contDiffOn_ambientMap.mono ball_subset_closedBall,fun _ _ => rfl⟩
        · exact rim x (mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp hx) (le_of_not_gt (fun h => hi (mem_ball_zero_iff.mpr h)))))
      refine ⟨U,hU.mem_nhds hxU,g,sg.contMDiffOn,fun y hy => ?_⟩
      by_cases h : y ∈ B
      · simpa [t,h] using agree ⟨hy,h⟩
      · simp [t,h]
    · refine ⟨Bᶜ,isClosed_closedBall.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      simp [t,show y ∉ B from hy]
  obtain ⟨g,mem⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 m) convex loc
  exact ⟨g,g.contMDiff.contDiff,fun x hx => by simpa [t,show x ∈ B from hx] using mem x⟩

/-- A smooth map regular and injective on a compact set gives a single
smooth chart on an open neighborhood of that set. -/
theorem smooth_chart_around_compact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {B : Set X} (compact : IsCompact B)
    {g : X → X} (sg : ContDiff ℝ ∞ g) (inj : InjOn g B)
    (hreg : ∀ x ∈ B, (fderiv ℝ g x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph X X, B ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e g e.source := by
  let reg := {x : X | (fderiv ℝ g x).IsInvertible}
  have op : IsOpen reg := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (sg.continuous_fderiv (by simp))
  have regular : B ⊆ reg := fun x hx => hreg x hx
  have localDeriv {x : X} (hx : x ∈ reg) : ∃ L : X ≃L[ℝ] X, HasFDerivAt g L.toContinuousLinearMap x := by
    obtain ⟨L,hL⟩ := hx
    exact ⟨L,hL ▸ (sg.differentiable (by simp) x).hasFDerivAt⟩
  have loc : IsLocalHomeomorphOn g reg := by
    intro x hx
    obtain ⟨L,hL⟩ := localDeriv hx
    exact ⟨sg.contDiffAt.toOpenPartialHomeomorph _ hL (by simp),
      sg.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp),rfl⟩
  obtain ⟨U,hU,BU,injU⟩ := inj.exists_isOpen_superset compact
    (fun _ _ => sg.continuous.continuousAt) (fun x hx => by
      obtain ⟨e,he,eq⟩ := loc x (regular hx)
      exact ⟨e.source,e.open_source.mem_nhds he,eq ▸ e.injOn⟩)
  let V := U ∩ reg
  have openV : IsOpen V := hU.inter op
  have openMap : IsOpenMap (V.domRestrict g) := by
    apply IsLocalHomeomorph.isOpenMap
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact loc.comp openV.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.property.2)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injU.mono (inter_subset_left (t:=reg))).toPartialEquiv g V) sg.continuous.continuousOn openMap openV
  refine ⟨e,subset_inter BU regular,sg.contDiffOn,?_,fun _ _ => rfl⟩
  intro y hy
  have hx : e.symm y ∈ V := e.map_target hy
  obtain ⟨L,hL⟩ := localDeriv hx.2
  exact (e.contDiffAt_symm hy hL sg.contDiffAt).contDiffWithinAt

/-- The local extension condition at the rim produces a single chart on an
open neighborhood of the whole closed disk with the original parametrization. -/
theorem chart_of_disk_rim_extensions (F : SmoothDiskEmbedding m) (rim : ExtendsAtDiskRim F.ambientMap) :
    ∃ e : OpenPartialHomeomorph E E, closedBall 0 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e F.ambientMap (closedBall 0 1) := by
  obtain ⟨g,sg,agree⟩ := patch_rim_extensions F rim
  let B := closedBall (0:E) 1
  have uniq : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [show B = closedBall (0:E) 1 from rfl,interior_closedBall _ one_ne_zero]
    exact ⟨0,mem_ball_self zero_lt_one⟩)
  have regular : ∀ x ∈ B, (fderiv ℝ g x).IsInvertible := by
    intro x hx
    obtain ⟨L,hL⟩ := F.exists_ambientMap_derivative_equiv hx
    have hg : HasFDerivWithinAt g L.toContinuousLinearMap B x := hL.congr agree (agree hx)
    exact ⟨L,(hg.fderivWithin (uniq x hx)).symm.trans (sg.differentiable (by simp) x |>.fderivWithin (uniq x hx))⟩
  have inj : InjOn g B := fun x hx y hy h => F.ambientMap_injOn hx hy ((agree hx).symm.trans (h.trans (agree hy)))
  obtain ⟨e,inc,forward,back,eq⟩ := smooth_chart_around_compact (isCompact_closedBall _ _) sg inj regular
  exact ⟨e,inc,forward,back,(eq.mono inc).trans agree⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
