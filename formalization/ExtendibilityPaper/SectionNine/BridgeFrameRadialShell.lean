import ExtendibilityPaper.Geometry.RoundAnnulusRegions
import ExtendibilityPaper.SectionNine.BridgeFrameDiskDepth

/-! A sufficiently small physical boundary layer of a filled disk fits
in any prescribed positive-width annular strip in ambient disk coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

theorem capture_radial_shell (F : SmoothDiskEmbedding d) (e : Ambient d ≃ₘ[ℝ] Ambient d)
    (fill : e '' closedBall 0 1=F.image) {w : ℝ} (hw : 0<w) (hw₁ : w<1) :
    ∃ b : ℝ, 0<b ∧ ∀ y∈F.image, infDist y (frontier F.image)<b →
      ∃ z : RoundAnnulus.Source d, 1-z.2.val≤w ∧
        e ((1-(1-z.2.val)/2) • z.1.val)=y := by
  let K := e '' closedBall 0 (1-w/2)
  have kc : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have rim : e '' sphere 0 1=frontier F.image := by
    rw [←fill]
    change _=frontier (e.toHomeomorph '' closedBall 0 1)
    rw [←e.toHomeomorph.image_frontier,frontier_closedBall _ one_ne_zero]; rfl
  have sub : frontier F.image⊆Kᶜ := by
    rw [←rim]; rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := e.injective eq
    have h := mem_sphere_zero_iff_norm.mp hx
    change dist y 0≤_ at hy
    rw [dist_zero_right] at hy
    linarith
  have fc : IsCompact (frontier F.image) := by rw [←rim]; exact (isCompact_sphere _ _).image e.continuous
  have ne : (frontier F.image).Nonempty := by rw [←rim]; exact ⟨_,mem_image_of_mem _ (RoundBall.boundaryBasepoint d).property⟩
  obtain ⟨b,hb,near⟩ := fc.exists_cthickening_subset_open kc.isClosed.isOpen_compl sub
  refine ⟨b,hb,fun y hy dy => ?_⟩
  have avoid := near (thickening_subset_cthickening b _ ((mem_thickening_iff_infDist_lt ne).mpr dy))
  obtain ⟨x,hx,rfl⟩ := fill ▸ hy
  have small : ‖x‖≤1 := by simpa [mem_closedBall] using hx
  have large : 1-w/2<‖x‖ := lt_of_not_ge (fun h => avoid (mem_image_of_mem e (by simpa [mem_closedBall] using h)))
  have xpos : 0<‖x‖ := by linarith
  let n : RoundBall.Boundary d := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xpos),inv_mul_cancel₀ xpos.ne'])⟩
  let u : unitInterval := ⟨2*‖x‖-1,by constructor <;> linarith⟩
  refine ⟨(n,u),by change 1-(2*‖x‖-1)≤w; linarith,?_⟩
  apply congrArg e
  change (1-(1-(2*‖x‖-1))/2) • (‖x‖⁻¹ • x)=x
  rw [show 1-(1-(2*‖x‖-1))/2=‖x‖ by ring,smul_smul,mul_inv_cancel₀ xpos.ne',one_smul]
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.capture_radial_shell
