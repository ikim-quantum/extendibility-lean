import ExtendibilityPaper.SectionNine.MergingPhysicalSmoothAtlas
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface

/-! The normal selected by the material collar is the smooth unit normal of
the immersed quotient. The equality is on material occurrences. -/
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry ImmersedHalfSpaceAtlas

variable {d : ℕ} [NeZero d] {W : Type*} [TopologicalSpace W] [T2Space W]
    {phys : W → Ambient d} {r ε : ℝ}

theorem Material.normal_germ (M : Material phys r ε) (A : AtlasData phys) (boundary : A.boundarySet=M.bd)
    (p : A.Boundary) (g : Ambient d → ℝ) (sg : ContDiff ℝ ∞ g) (reg : ∀ x,fderiv ℝ g x≠0)
    (germ : ∀ᶠ z in 𝓝 (phys p.val),z∈(M.sheet p.val).model ↔ g z≤0) :
    ∀ᶠ q : A.Boundary in 𝓝 p, g (phys q.val)=0 ∧ M.ν q.val=SmoothLevel.normal g (phys q.val) := by
  have inside := (continuous_subtype_val (p:=A.boundarySet)).continuousAt (x:=p) |>.preimage_mem_nhds
    ((M.sheet p.val).isOpen_dom.mem_nhds (M.sheet p.val).mem_dom)
  filter_upwards [inside,((A.continuous_physical.comp continuous_subtype_val).tendsto p).eventually germ.eventually_nhds] with q hq gq
  have hbd : q.val∈M.bd := boundary ▸ q.property
  have agree := M.models_agree A.continuous_physical hq
  have eq : ∀ᶠ z in 𝓝 (phys q.val), z∈(M.sheet q.val).model ↔ g z≤0 :=
    agree.mp (gq.mono fun _ hg ha => ha.symm.trans hg)
  have fr : phys q.val∈frontier {z | g z≤0} := MaterialCollar.mem_frontier_congr eq hbd
  have hz : g (phys q.val)=0 := frontier_le_subset_eq sg.continuous continuous_const fr
  exact ⟨hz,(M.isOutwardNormal_ν hbd).unique (isOutwardNormal_of_level
    (sg.differentiable (by simp) _) (norm_pos_iff.mpr (reg _)) hz eq)⟩

/-- The very normals used in the intrinsic collision test form a smooth unit
normal field orthogonal to the actual immersed boundary. -/
theorem Material.smooth_unit_normal (M : Material phys r ε) (A : AtlasData phys)
    (boundary : A.boundarySet=M.bd)
    (level : ∀ p∈M.bd, ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ g (phys p)=0 ∧ ∀ᶠ z in 𝓝 (phys p), z∈(M.sheet p).model ↔ g z≤0) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ n : A.immersedRegion.UnitNormal, ∀ p : A.Boundary, n.map p=M.ν p.val := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  let h (p : A.Boundary) := phys p.val
  have hb (p : A.Boundary) : p.val∈M.bd := boundary ▸ p.property
  have sm : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ h := A.contMDiff_boundary_physical
  have near (p : A.Boundary) : ∃ g : Ambient d→ℝ, ContDiff ℝ ∞ g ∧ (∀ x,fderiv ℝ g x≠0) ∧
      ∀ᶠ q : A.Boundary in 𝓝 p, g (h q)=0 ∧ M.ν q.val=SmoothLevel.normal g (h q) := by
    obtain ⟨g,sg,reg,_,germ⟩ := level p.val (hb p)
    refine ⟨g,sg,reg,?_⟩
    exact M.normal_germ A boundary p g sg reg germ
  have sν : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun p : A.Boundary => M.ν p.val) := by
    intro p
    obtain ⟨g,sg,reg,hg⟩ := near p
    exact ((SmoothLevel.contDiffAt_normal sg (norm_pos_iff.mpr (reg _))).contMDiffAt.comp p (sm p)).congr_of_eventuallyEq
      (hg.mono fun _ hq => hq.2)
  refine ⟨⟨⟨_,sν⟩,fun p => M.norm_ν (hb p),?_⟩,fun _ => rfl⟩
  intro p v
  obtain ⟨g,sg,_,hg⟩ := near p
  change inner ℝ (show Ambient d from mfderiv (𝓡 (d-1)) (𝓡 d) h p v) (M.ν p.val)=0
  rw [hg.self_of_nhds.2,real_inner_comm]
  apply SmoothLevel.normal_orthogonal
  have eg : g ∘ h =ᶠ[𝓝 p] fun _ => (0:ℝ) := hg.mono fun _ hq => hq.1
  have dh := (sm.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  have dg := (sg.differentiable (by simp) (h p)).hasFDerivAt.hasMFDerivAt
  have dc := (dg.comp p dh).mfderiv
  rw [eg.mfderiv_eq,mfderiv_const] at dc
  exact (congrArg (fun D : TangentSpace (𝓡 (d-1)) p →L[ℝ] ℝ => D v) dc).symm

/-- A pointwise bound on the ambient derivative of each sheet's level
normal bounds the shape operator of the immersed quotient itself. -/
theorem Material.curvature_of_sheet_bounds (M : Material phys r ε) (A : AtlasData phys)
    (boundary : A.boundarySet=M.bd) {κ : ℝ} (hκ : 0≤κ)
    (level : ∀ p∈M.bd, ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ κ*‖fderiv ℝ (SmoothLevel.normal g) (phys p)‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 (phys p), z∈(M.sheet p).model ↔ g z≤0) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ n : A.immersedRegion.UnitNormal, (∀ p : A.Boundary,n.map p=M.ν p.val) → A.immersedRegion.CurvatureBound n κ := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  intro n hn p v
  let h (q : A.Boundary) := phys q.val
  obtain ⟨g,sg,reg,bound,germ⟩ := level p.val (boundary ▸ p.property)
  have eq : (fun q => n.map q) =ᶠ[𝓝 p] SmoothLevel.normal g ∘ h :=
    (M.normal_germ A boundary p g sg reg germ).mono (fun q hq => (hn q).trans hq.2)
  have dh := (A.contMDiff_boundary_physical.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  have dg := ((SmoothLevel.contDiffAt_normal sg (norm_pos_iff.mpr (reg (h p)))).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have derive := ((dg.comp p dh).congr_of_eventuallyEq_abuse eq).mfderiv
  let w : Ambient d := A.immersedRegion.boundaryDerivative p v
  have eval : n.derivative p v=fderiv ℝ (SmoothLevel.normal g) (h p) w := DFunLike.congr_fun derive v
  rw [eval]
  calc
    _ ≤ κ*(‖fderiv ℝ (SmoothLevel.normal g) (h p)‖*‖w‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hκ
    _ ≤ ‖w‖ := by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right bound (norm_nonneg w)).trans_eq (one_mul _)

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.smooth_unit_normal
