import ExtendibilityPaper.SectionNine.BridgeSpinePhysicalChart
import ExtendibilityPaper.SectionNine.BridgeSpineSphereSide

/-! Physical coordinates on a normalized outer sphere of a round-charted
bridge. The full material chart only needs to be embedded on its image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [Nonempty M]

def sphereLift (j : ImmersedRegion d M N) (u : Ambient d) (r : ℝ) (z : Ambient d) : M :=
  invFun j.map (u+r • z)

private theorem collar_into_round_source (u v : Ambient d) (hu : ‖u‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (n : RoundBall.Boundary d) :
    ∀ᶠ z in 𝓝[unitExterior d] n.val, u+r • z∈roundSource u v r := by
  have small : ∀ᶠ z in 𝓝 n.val, ‖z‖<2 := (isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖n.val‖<2 by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds small] with z outside hz
  have distu : dist (u+r • z) u=r*‖z‖ := by simp [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have dx := dist_triangle (u+r • z) u 0
  rw [distu,dist_zero_right u] at dx
  have reach : r*‖z‖<1 := (mul_lt_mul_of_pos_left hz hr).trans_le (by linarith)
  refine ⟨show dist (u+r • z) 0≤3 by linarith,not_or.mpr ⟨?_,?_⟩⟩
  · change ¬dist _ _<r; rw [distu]; exact not_lt_of_ge (le_mul_of_one_le_right hr.le outside)
  · intro hit
    have e := dist_triangle u (u+r • z) v
    rw [dist_comm u (u+r • z),distu] at e; linarith [show dist (u+r • z) v<r from hit]

theorem sphere_chart_point (j : ImmersedRegion d M N) (u v : Ambient d) (hu : ‖u‖≤1)
    (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) (n : RoundBall.Boundary d) :
    j.map (sphereLift j u r n.val)=u+r • n.val := by
  apply invFun_eq
  change u+r • n.val∈range j.map
  rw [model]
  exact (collar_into_round_source u v hu sep hr hl n).self_of_nhdsWithin
    (show n.val∈unitExterior d from (mem_sphere_zero_iff_norm.mp n.property).ge)

theorem sphere_lift_continuous (j : ImmersedRegion d M N) (ij : Injective j.map) (u v : Ambient d) (hu : ‖u‖≤1)
    (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (n : RoundBall.Boundary d) : ContinuousWithinAt (sphereLift j u r) (unitExterior d) n.val := by
  let a (z : Ambient d) := u+r • z
  have ca : Continuous a := continuous_const.add (continuous_id.const_smul r)
  have ea : ∀ᶠ z in 𝓝[unitExterior d] n.val, a z∈range j.map := model.symm ▸ collar_into_round_source u v hu sep hr hl n
  have em := (j.map.contMDiff.continuous.isClosedEmbedding ij).isEmbedding
  apply em.continuousWithinAt_iff.mpr
  have eq : j.map ∘ sphereLift j u r =ᶠ[𝓝[unitExterior d] n.val] a :=
    ea.mono (fun _ hz => invFun_eq hz)
  exact ca.continuousAt.continuousWithinAt.congr_of_eventuallyEq eq
    (sphere_chart_point j u v hu sep hr hl model n)

theorem sphere_readout_derivative (f j : ImmersedRegion d M N) (ij : Injective j.map) (u v : Ambient d)
    (hu : ‖u‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (n : RoundBall.Boundary d) :
    HasFDerivWithinAt (fun z => f.map (sphereLift j u r z))
      (r • (physicalFrame f j (sphereLift j u r n.val)).toContinuousLinearMap) (unitExterior d) n.val := by
  let a (z : Ambient d) := u+r • z
  let S := unitExterior d ∩ a ⁻¹' range j.map
  have memS : S∈𝓝[unitExterior d] n.val := inter_mem self_mem_nhdsWithin
    (model.symm ▸ collar_into_round_source u v hu sep hr hl n)
  have c := physical_chart_derivative f j ij (sphereLift j u r n.val)
  rw [sphere_chart_point j u v hu sep hr hl model n] at c
  have da : HasFDerivAt a (r • ContinuousLinearMap.id ℝ (Ambient d)) n.val :=
    ((hasFDerivAt_id _).const_smul r).const_add u
  have df := (c.comp n.val (da.hasFDerivWithinAt (s:=S)) (fun _ h => h.2)).mono_of_mem_nhdsWithin memS
  change HasFDerivWithinAt ((f.map ∘ invFun j.map) ∘ a) _ _ _
  convert df using 1
  apply ContinuousLinearMap.ext; intro h
  change r • physicalFrame f j (sphereLift j u r n.val) h=physicalFrame f j (sphereLift j u r n.val) (r • h)
  rw [map_smul]

end ExtendibilityPaper.SectionNine.BridgeSpine
