import ExtendibilityPaper.SectionNine.BridgeCapPrescribedCollarChart

/-! Obtain the extended face chart directly from the given
full-dimensional material collar. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)
local notation "S" => RoundBall.Boundary (m+1)

theorem face_chart_of_material_collar (a : OpenPartialHomeomorph P V)
    (sa : ContDiffOn ℝ ∞ a a.source) (sia : ContDiffOn ℝ ∞ a.symm a.target)
    (side : ∀ p∈a.source, ‖a p‖<1 ↔ 0<p.1) :
    ∃ h : OpenPartialHomeomorph E S, h.source={x | (0,x)∈a.source} ∧
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ h h.source ∧ ContMDiffOn (𝓡 m) (𝓡 m) ∞ h.symm h.target ∧
      ∀ x∈h.source, (h x).val=a (0,x) := by
  let U : Set E := {x | (0,x)∈a.source}
  let W : Set S := {n | n.val∈a.target}
  have op : IsOpen U := a.open_source.preimage (continuous_const.prodMk continuous_id)
  have ow : IsOpen W := a.open_target.preimage continuous_subtype_val
  have positive : a.IsImage (Ioi (0:ℝ) ×ˢ (univ:Set E)) (ball 0 1) := by
    intro p hp; simpa only [mem_ball_zero_iff,mem_prod,mem_Ioi,mem_univ,and_true] using side p hp
  have closed := positive.closure
  rw [closure_prod_eq,closure_Ioi,closure_univ,closure_ball (0:V) one_ne_zero] at closed
  have boundary (p : P) (hp : p∈a.source) : ‖a p‖=1 ↔ p.1=0 := by
    have eq := closed hp
    simp only [mem_closedBall_zero_iff,mem_prod,mem_Ici,mem_univ,and_true] at eq
    have lt := side p hp
    constructor
    · intro h
      exact le_antisymm (le_of_not_gt (fun hpos => h.not_lt (lt.mpr hpos))) (eq.mp h.le)
    · intro h
      exact le_antisymm (eq.mpr h.ge) (le_of_not_gt (fun hlt => h.not_gt (lt.mp hlt)))
  let forward (x : E) := unitDirection (a (0,x))
  let back (n : S) := (a.symm n.val).2
  have fVal (x : E) (hx : x∈U) : (forward x).val=a (0,x) := by
    have n : ‖a (0,x)‖=1 := (boundary _ hx).mpr rfl
    change (unitDirection (a (0,x))).val=_
    rw [unitDirection_val (norm_ne_zero_iff.mp (n ▸ one_ne_zero)),n,inv_one,one_smul]
  have bVal (n : S) (hn : n∈W) : (0,back n)=a.symm n.val := by
    refine Prod.ext ?_ rfl
    have h := (boundary (a.symm n.val) (a.map_target hn)).mp
      (by rw [a.right_inv hn]; exact mem_sphere_zero_iff_norm.mp n.property)
    exact h.symm
  have sf : ContMDiffOn (𝓡 m) (𝓡 m) ∞ forward U := by
    intro x hx
    have n : ‖a (0,x)‖=1 := (boundary _ hx).mpr rfl
    have s := (sa.contDiffAt (a.open_source.mem_nhds hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact ((smooth_unitDirection (norm_ne_zero_iff.mp (n ▸ one_ne_zero))).comp x s.contMDiffAt).contMDiffWithinAt
  have sb : ContMDiffOn (𝓡 m) (𝓡 m) ∞ back W := by
    intro n hn
    exact ((sia.contDiffAt (a.open_target.mem_nhds hn)).snd.contMDiffAt.comp n
      (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt).contMDiffWithinAt
  let h : OpenPartialHomeomorph E S := {
    toFun := forward
    invFun := back
    source := U
    target := W
    map_source' := fun x hx => show (forward x).val∈a.target from (fVal x hx).symm ▸ a.map_source hx
    map_target' := fun n hn => show (0,back n)∈a.source from (bVal n hn).symm ▸ a.map_target hn
    left_inv' := fun x hx => by dsimp only [back]; rw [fVal x hx,a.left_inv hx]
    right_inv' := fun n hn => by
      apply Subtype.ext
      have inU : back n∈U := by change (0,back n)∈a.source; rw [bVal n hn]; exact a.map_target hn
      rw [fVal _ inU,bVal n hn,a.right_inv hn]
    open_source := op
    open_target := ow
    continuousOn_toFun := sf.continuousOn
    continuousOn_invFun := sb.continuousOn }
  exact ⟨h,rfl,sf,sb,fVal⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
