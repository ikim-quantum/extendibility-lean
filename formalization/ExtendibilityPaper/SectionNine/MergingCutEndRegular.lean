import ExtendibilityPaper.SectionNine.MergingCutEndProfile
import ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel

/-! Spatial regularity of the rounded-end deformation in physical
coordinates, including where a trench distance has several nearest points. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
theorem cutEndIndent_mem {ε L : ℝ} (he : 0<ε) (wide : 2*ε≤L) (w : ℝ) :
    cutEndIndent ε L w∈Icc 0 L := by
  let a := smoothMax ε 0 (-w)
  have pos : 0≤a := le_smoothMax_left he _ _
  refine ⟨?_,smoothMin_le_left he _ _⟩
  by_cases low : a+ε≤L
  · change 0≤smoothMin ε L a; rwa [smoothMin_of_ge he low]
  by_cases high : L+ε≤a
  · rw [cutEndIndent,smoothMin_of_le he high]; linarith
  have h := smoothMax_le_add (v:= -a) (u:= -L) he (by linarith)
  change 0≤ -smoothMax ε (-L) (-a)
  linarith

private theorem active_wall {ε L t u v : ℝ} (he : 0<ε) (wide : 2*ε≤L)
    (param : t∈Icc 0 1) (level : u+t*cutEndIndent ε L (u+v)=0)
    (active : u+v∈Icc (-L-ε) ε) : v∈Icc (-L-ε) (3*ε) := by
  have h := cutEndIndent_mem he wide (u+v)
  have nonneg := mul_nonneg param.1 h.1
  have shift := mul_le_mul_of_nonneg_right param.2 h.1
  rw [one_mul] at shift
  refine ⟨by linarith [active.1],?_⟩
  have cap := smoothMin_le_right he L (smoothMax ε 0 (-(u+v)))
  change cutEndIndent ε L (u+v)≤_ at cap
  by_cases below : u+v≤ -ε
  · rw [smoothMax_of_ge he (by linarith)] at cap
    linarith
  · have e := smoothMax_le_add (u:=0) (v:= -(u+v)) he (by linarith [active.2])
    linarith [active.2]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "U" => seamTop F outN outTube b
local notation "V" => fun j => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "P" => cutWallCoordinates F i ν hs tube

/-- The first coordinate after the shear. Its endpoint prescribes both
the old reentrant fillet and the new rounded cut of the end. -/
def cutEndLevel (j : Bool) (b c t : ℝ) (x : Ambient d) :=
  (cutEndShear (c*b) (b/16) t (P j b x)).1

include H in
/-- Joint smoothness on the whole working height strip. Away from the
rim's reach tube the displacement is locally the constant full depth. -/
theorem cutEndLevel_smooth (j : Bool) (hc : c≤1/128) (t : ℝ) {x : Ambient d}
    (hx : x∈thickening s (range F.boundaryMap)) (strip : |U x|≤b/10) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => cutEndLevel F i ν hs tube j b c z.1 z.2) (t,x) := by
  have hb := H.hb
  have bs := H.hbs
  have small : c*b≤b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  by_cases near : x∈thickening s (F.boundaryMap '' rim i j)
  · have cp := (cut_coords_smooth F i ν hs tube H j).contDiffAt (isOpen_thickening.mem_nhds near)
    have cq : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => P j b z.2) (t,x) :=
      ContDiffAt.comp (g:=P j b) (f:=Prod.snd) (t,x) cp contDiffAt_snd
    have cpair : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => (z.1,P j b z.2)) (t,x) := contDiffAt_fst.prodMk cq
    have cfull := (cutEndShear_smooth (c*b) (b/16)).contDiffAt.comp (t,x) cpair
    exact contDiffAt_fst.comp (t,x) cfull
  have far : s≤ infDist x (F.boundaryMap '' rim i j) := le_of_not_gt
    (fun h => near ((mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H.dim j)).mpr h))
  have sq := mul_self_le_mul_self (show 0≤b by positivity) (show b≤ infDist x (F.boundaryMap '' rim i j) by linarith)
  have wall : U x+V j x< -(b/16)-c*b := by
    obtain ⟨_,hi⟩ := abs_le.mp strip
    unfold seamTop at hi ⊢
    unfold seamWall trenchFunction
    rw [←lt_sub_iff_add_lt',div_lt_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right hi hb.le,mul_le_mul_of_nonneg_right small hb.le,sq_pos_of_pos hb]
  have con := continuousAt_seam F i ν hs tube H j hx
  have ev := ((con.1.add con.2).comp (continuous_snd.continuousAt (x:=(t,x)))).eventually (gt_mem_nhds wall)
  have base : ContDiffAt ℝ ∞ U x := (F.contDiffAt_signedNormalHeight outN outTube
    (F.outwardNormal_curvatureBound ν hs tube H.curv) hx).sub (g:=fun _ => b/2) contDiffAt_const
  have ref : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => U z.2+z.1*(b/16)) (t,x) :=
    (base.comp (t,x) contDiffAt_snd).add (contDiffAt_fst.mul contDiffAt_const)
  apply ref.congr_of_eventuallyEq
  filter_upwards [ev] with z hz
  exact congrArg (fun a => U z.2+z.1*a)
    ((cutEndIndent_plateaus (mul_pos H.hc0 hb) (by linarith) _).2 hz.le)

include H in
theorem cutEndLevel_regular (j : Bool) (hc : c≤1/128) {t : ℝ} (param : t∈Icc 0 1)
    {x : Ambient d} (hx : x∈thickening s (range F.boundaryMap))
    (level : cutEndLevel F i ν hs tube j b c t x=0) :
    fderiv ℝ (cutEndLevel F i ν hs tube j b c t) x≠0 := by
  let ε := c*b
  let L := b/16
  let w := fun y => U y+V j y
  have hb := H.hb
  have he : 0<ε := mul_pos H.hc0 hb
  have small : ε≤b/128 := by dsimp [ε]; linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have wide : 2*ε≤L := by dsimp [L]; linarith
  change U x+t*cutEndIndent ε L (w x)=0 at level
  have bounds := cutEndIndent_mem he wide (w x)
  have nz : U x≤0 := by linarith [mul_nonneg param.1 bounds.1]
  have low : -L≤U x := by linarith [mul_le_mul_of_nonneg_right param.2 bounds.1,bounds.2]
  have huv := continuousAt_seam F i ν hs tube H j hx
  have cw : ContinuousAt w x := huv.1.add huv.2
  have ht : HasFDerivAt U _ x := (F.hasFDerivAt_signedNormalHeight outN outTube
    (F.outwardNormal_curvatureBound ν hs tube H.curv) hx).sub_const (b/2)
  have simple {k : ℝ} (localH : ∀ᶠ y in 𝓝 x, cutEndIndent ε L (w y)=k) :
      fderiv ℝ (cutEndLevel F i ν hs tube j b c t) x≠0 := by
    have germ : cutEndLevel F i ν hs tube j b c t =ᶠ[𝓝 x] fun y => U y+t*k :=
      localH.mono fun y hy => congrArg (fun z => U y+t*z) hy
    rw [germ.fderiv_eq,(ht.add_const _).fderiv]
    intro zero
    have norm := congrArg (fun f : Ambient d →L[ℝ] ℝ => ‖f‖) zero
    simp only [innerSL_apply_norm,(outN).norm_one,norm_zero] at norm
    norm_num at norm
  by_cases lo : w x< -L-ε
  · apply simple
    exact (cw.eventually (gt_mem_nhds lo)).mono fun y hy => ((cutEndIndent_plateaus he (by linarith) _).2 hy.le)
  by_cases hi : ε<w x
  · apply simple
    exact (cw.eventually (lt_mem_nhds hi)).mono fun y hy => ((cutEndIndent_plateaus he (by linarith) _).1 hy.le)
  have wall := active_wall he wide param level (show w x∈Icc (-L-ε) ε from ⟨le_of_not_gt lo,le_of_not_gt hi⟩)
  have Uok : |U x|≤b/12 := abs_le.mpr ⟨by dsimp [L] at low; linarith,by linarith⟩
  have Vok : V j x∈Icc (-b/12) (b/32) := by
    obtain ⟨a,z⟩ := wall
    dsimp [L] at a
    exact ⟨by linarith,by linarith⟩
  obtain ⟨rim,surj⟩ := cut_wall_submersion_wide F i ν hs tube H j x Uok Vok
  let p := P j b
  let D := cutEndShearDiffeomorph ε L t
  have dp := ((cut_coords_smooth F i ν hs tube H j).contDiffAt
    (isOpen_thickening.mem_nhds rim)).differentiableAt (by simp)
  have dD := D.contDiff.differentiable (by simp) (p x)
  have formula : fderiv ℝ (cutEndLevel F i ν hs tube j b c t) x =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ D (p x)).comp (fderiv ℝ p x)) :=
    ((hasFDerivAt_fst).comp x (dD.hasFDerivAt.comp x dp.hasFDerivAt)).fderiv
  obtain ⟨a,ha⟩ := (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective D (p x)).surjective (1,0)
  obtain ⟨v,hv⟩ := surj a
  change fderiv ℝ p x v=a at hv
  intro bad
  have eval := congrArg (fun g : Ambient d →L[ℝ] ℝ => g v) (formula.symm.trans bad)
  simp [ContinuousLinearMap.comp_apply,hv,ha] at eval

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutEndLevel_regular
