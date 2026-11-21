import ExtendibilityPaper.SectionNine.HairpinHandlePorts
import ExtendibilityPaper.SectionNine.HairpinRoundedAttachment
import ExtendibilityPaper.Geometry.SmoothSublevelManifold

/-! Physical regular sublevels at the two junctions and one open material
buffer around each entire rounded attachment patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder MovingAnnuli Set Metric Real
variable {d : ℕ}

def portFunction (d : ℕ) (η w : ℝ) (x : Hairpin.Ambient d) : ℝ :=
  -roundedFace η w ((attachmentChart d).symm x)

theorem portFunction_smooth (d : ℕ) (η w : ℝ) : ContDiff ℝ ∞ (portFunction d η w) :=
  ((roundedFace_smooth η w).comp (attachmentChart d).symm.contDiff).neg

theorem portFunction_regular {η w : ℝ} (hη : 0<η) (hw : 0<w)
    (x : Hairpin.Ambient d) (hx : portFunction d η w x=0) :
    0<‖fderiv ℝ (portFunction d η w) x‖ := by
  let e := attachmentChart d
  let z := e.symm x
  have hz : e z=x := e.apply_symm_apply x
  have he : portFunction d η w ∘ e= -(roundedFace (E:=PortPlane d) η w) := by
    funext p
    simp [portFunction,e]
  apply norm_pos_iff.mpr
  intro h
  have hc := fderiv_comp z ((portFunction_smooth d η w).differentiable (by simp) (e z))
    (e.contDiff.differentiable (by simp) z)
  rw [he,hz,h] at hc
  have hrf : roundedFace η w z=0 := neg_eq_zero.mp hx
  apply roundedFace_regular hη hw z hrf
  simpa [fderiv_neg] using hc

/-- A single positive physical margin surrounds every point of the entire
attachment box. Every point in that margin has one common annulus and
arm occurrence, stationary along every admissible long-arm family. -/
theorem exists_buffered_port_box (d : ℕ) : ∃ b>0, ∃ κ>0,
    ∀ (z : PortPlane d × ℝ), ‖z‖≤b → ∀ {s : ℝ} (hs : 0<s) (K r : ℝ) (i : Bool),
      ∀ q∈closedBall (placedMap d s K r i (attachmentChart d z)) (s*κ),
        ∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
          ringOccurrence d x=coreOccurrence d y ∧
          ∀ {R ε ell : ℝ} {he : 0≤ell} (F : UniformFinger d R ε ell he),
            (F.pairRing hs K r).f.map (MaterialSum.tag i x)=q ∧
            ∀ t, (F.pairArm hs K r t).f.map (MaterialSum.tag i y)=q := by
  obtain ⟨U,hopen,hzero,hchart⟩ := attachment_neighborhood d
  let e := attachmentChart d
  have hV := e.toHomeomorph.isOpenMap _ hopen
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (mem_image_of_mem e hzero))
  obtain ⟨β,hβ,hb⟩ := (Metric.continuousAt_iff.mp (e.continuous.continuousAt (x:=0))) (δ/2) (half_pos hδ)
  refine ⟨β/2,half_pos hβ,δ/2,half_pos hδ,?_⟩
  intro z hz s hs K r i q hq
  have hzδ := hb (show dist z 0<β by rw [dist_zero_right]; linarith)
  let a := plane d (-s*(K+1)) (ordinate r i)
  let p := s⁻¹ • (q-a)
  have hp : placedMap d s K r i p=q := by simp [placedMap,p,a,smul_smul,hs.ne']
  have hd : dist p (e z) ≤ δ/2 := by
    rw [←hp] at hq
    apply (mul_le_mul_iff_right₀ hs).mp
    simpa [placedMap,dist_eq_norm,←smul_sub,norm_smul,abs_of_pos hs] using mem_closedBall.mp hq
  have hm : p∈e '' U := hU (by
    change dist p (e 0)<δ
    linarith [dist_triangle p (e z) (e 0)])
  obtain ⟨v,hv,hvp⟩ := hm
  obtain ⟨x,y,hxy,hx,hy⟩ := (hchart v hv).2
  refine ⟨x,y,hxy,fun F => ⟨?_,fun t => ?_⟩⟩
  · rw [UniformFinger.pairRing,pairPoint_map,F.ring_phys,hx,hvp,hp]
  · rw [UniformFinger.pairArm,pairPoint_map,F.arm_phys]
    exact (congrArg (placedMap d s K r i) ((hy _ _).trans hvp)).trans hp

end ExtendibilityPaper.SectionNine.HairpinJoin
