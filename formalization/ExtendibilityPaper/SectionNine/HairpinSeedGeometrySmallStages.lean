import ExtendibilityPaper.SectionNine.HairpinSeedGeometryPhysicalStage

/-! Choosing the actual distal channel and transported seed at a physical
weak link of each positive length, with conditional mutual information tending
to zero on the same sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin Retraction GeometricCircuitRecovery FiniteSystem
open MarkovTensor ExistenceSmallCMI ImmersedConstraints Metric Set Filter Topology
universe u
variable {d : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
local notation "bend" => bendSites H M.positive M.rad_gt
local notation "behind" => bendSites_behind (H:=H) M.positive M.rad_gt
local notation "phys" => physicalElongated (r:=M.rad) g M.positive.le bend behind

theorem PhysicalModel.small_stages {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0<micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ∃ (k : ℕ→ℕ) (hk : ∀ i,k i ≤ i+1), (∀ i,Nonempty (RealizedStage M H g (hk i))) ∧
      Tendsto (fun i=>conditionalMutualInfo (phys (i+1) (k i))) atTop (𝓝 0) := by
  classical
  let X := fun m j => Basis H.siteBasis (linkSites H M.W M.rad m j)
  let A := fun m j => Basis H.siteBasis (outputSites H M.W M.rad m j)
  let chain := fun m => physicalChain (H:=H.siteBasis) (bend m) (linkSites H M.W M.rad m)
    (linkPrefix_disjoint M.positive.le bend behind m) g
  have compat (m : ℕ) := physicalChain_compatible (H:=H.siteBasis) (bend m) (linkSites H M.W M.rad m)
    (linkPrefix_disjoint M.positive.le bend behind m) g
  choose T hT using physical_elongation_channels g hg M.positive M.depthBound M.strideBound M.rad_gt hμ hstep bend behind
  choose k hk hs using fun i : ℕ => exists_small_extended_link (X (i+1)) (chain (i+1)) (compat (i+1))
    (A (i+1)) (T (i+1)) (Nat.zero_lt_succ i)
  obtain ⟨L,hL⟩ := uniform_window_entropy H D dim (4*M.rad)
  refine ⟨k,fun i => (hk i).le,fun i=>M.stage H g hg hμ hseed hstep (Nat.succ_pos i) (hk i).le,?_⟩
  apply squeeze_zero (fun i => conditionalMutualInfo_nonneg (phys (i+1) (k i))) (g:=fun i : ℕ => 2*L*(1/((i:ℝ)+1)))
  · intro i
    rw [←hT (i+1) (k i)]
    apply (hs i).trans
    rw [Nat.cast_succ,←div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hb := hL (bendCenter d M.W (i+1)) (bend (i+1))
      (fun x hx => (movingBend_bounds d M.positive M.rad_gt (i+1) ((H.mem_regionSites _ _ _).mp hx)).2)
      (discardRightChannel.mapState (chain (i+1) (i+1)))
    linarith
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*L)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.small_stages do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
