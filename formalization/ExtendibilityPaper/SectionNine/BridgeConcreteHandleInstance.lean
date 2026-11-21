import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationGlue
import ExtendibilityPaper.SectionNine.BridgeCapRigidCoordinates
import ExtendibilityPaper.SectionNine.MergingSmoothMin

/-! A concrete physical handle: one round shell and a chord tube.

The outer and inner disks of both ends are the round balls of radii four
and two about the origin. The tube is the explicit global diffeomorphism
`(u,x) ↦ (u * h(x), x)` of the cylinder coordinates followed by one linear
isometry, where `h(x) = √(4 - ‖x‖²)` on the closed unit disk. Its two end
faces are caps of the inner sphere and the tube runs through the inner
ball. The collar chart of each face is the tube map itself in the collar
coordinate, so the collar relation of the physical tube holds by
definition. From these data the standard attachment in round normal form
and its physical tube exist. Nothing is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.StandardMerging
variable {m : ℕ}

/-- A smooth bounded profile equal to the identity up to one. -/
def capProfile (s : ℝ) : ℝ := s*(1-softStep (2*s-3))+2*softStep (2*s-3)

theorem capProfile_of_le {s : ℝ} (hs : s≤1) : capProfile s=s := by
  rw [capProfile,softStep_of_le (by linarith)]
  ring

theorem capProfile_le (s : ℝ) : capProfile s≤2 := by
  rw [capProfile]
  by_cases hs : s≤2
  · nlinarith [softStep_nonneg (2*s-3),softStep_le_one (2*s-3)]
  · rw [softStep_of_ge (by linarith)]
    norm_num

theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile := by
  have step : ContDiff ℝ ∞ fun s : ℝ => softStep (2*s-3) :=
    contDiff_softStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_id.mul (contDiff_const.sub step)).add (contDiff_const.mul step)

/-- The half-length of the chord over a transverse point. -/
def heightAt (x : Ambient m) : ℝ := Real.sqrt (4-capProfile (‖x‖^2))

theorem heightAt_pos (x : Ambient m) : 0<heightAt x :=
  Real.sqrt_pos.mpr (by linarith [capProfile_le (‖x‖^2)])

theorem heightAt_sq (x : Ambient m) : heightAt x^2=4-capProfile (‖x‖^2) :=
  Real.sq_sqrt (by linarith [capProfile_le (‖x‖^2)])

theorem heightAt_sq_of_le {x : Ambient m} (hx : ‖x‖≤1) : heightAt x^2+‖x‖^2=4 := by
  rw [heightAt_sq,capProfile_of_le (by nlinarith [norm_nonneg x])]
  ring

theorem contDiff_heightAt : ContDiff ℝ ∞ (heightAt (m:=m)) :=
  (contDiff_const.sub (contDiff_capProfile.comp (contDiff_norm_sq ℝ))).sqrt
    (fun x => by
      intro h
      change 4-capProfile (‖x‖^2)=0 at h
      linarith [capProfile_le (‖x‖^2)])

/-- The chord tube in cylinder coordinates. -/
def tubeDiffeo : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m) where
  toFun p := (p.1*heightAt p.2,p.2)
  invFun p := (p.1/heightAt p.2,p.2)
  left_inv p := by
    apply Prod.ext
    · exact mul_div_cancel_right₀ _ (heightAt_pos p.2).ne'
    · rfl
  right_inv p := by
    apply Prod.ext
    · exact div_mul_cancel₀ _ (heightAt_pos p.2).ne'
    · rfl
  contMDiff_toFun :=
    ((contDiff_fst.mul (contDiff_heightAt.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun :=
    ((contDiff_fst.div (contDiff_heightAt.comp contDiff_snd)
      (fun p => (heightAt_pos p.2).ne')).prodMk contDiff_snd).contMDiff

theorem tubeDiffeo_apply (p : ℝ × Ambient m) : tubeDiffeo p=(p.1*heightAt p.2,p.2) := rfl

/-- The collar coordinate of the end `i` in the cylinder coordinate. -/
def portAffine (i : Bool) : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m) where
  toFun p := (portSign i*(1+p.1),p.2)
  invFun q := (portSign i*q.1-1,q.2)
  left_inv p := by
    apply Prod.ext
    · change portSign i*(portSign i*(1+p.1))-1=p.1
      rw [←mul_assoc,portSign_mul_self]
      ring
    · rfl
  right_inv q := by
    apply Prod.ext
    · change portSign i*(1+(portSign i*q.1-1))=q.1
      rw [show portSign i*(1+(portSign i*q.1-1))=portSign i*portSign i*q.1 by ring,
        portSign_mul_self,one_mul]
    · rfl
  contMDiff_toFun :=
    ((contDiff_const.mul (contDiff_const.add contDiff_fst)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun :=
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd).contMDiff

/-- One linear isometry between the product coordinates and the ambient
space. -/
def frame : WithLp 2 (ℝ × Ambient m) ≃ₗᵢ[ℝ] Ambient (m+1) :=
  (reference_cap_frame (m:=m) (RoundBall.boundaryBasepoint (m+1))).choose

/-- The ambient coordinates of the physical space. -/
def ambient : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1) :=
  ((frame (m:=m)).symm.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient m))).toDiffeomorph.symm

theorem norm_ambient_sq (q : ℝ × Ambient m) : ‖ambient q‖^2=q.1^2+‖q.2‖^2 := by
  change ‖frame (WithLp.toLp 2 q)‖^2=_
  rw [LinearIsometryEquiv.norm_map]
  have hn := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 q)
  change ‖WithLp.toLp 2 q‖^2=‖q.1‖^2+‖q.2‖^2 at hn
  rw [hn,Real.norm_eq_abs,sq_abs]

/-- The physical tube map. -/
def tubeMap : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1) := tubeDiffeo.trans ambient

theorem norm_tubeMap_sq (q : ℝ × Ambient m) :
    ‖tubeMap q‖^2=q.1^2*heightAt q.2^2+‖q.2‖^2 := by
  change ‖ambient (tubeDiffeo q)‖^2=_
  rw [norm_ambient_sq,tubeDiffeo_apply]
  ring

variable [NeZero m]

/-- The outer disk of both ends. -/
def outer (_ : Bool) : SmoothDiskEmbedding (m+1) := SmoothDiskEmbedding.round 0 4 (by norm_num)

/-- The inner disk of both ends. -/
def inner (_ : Bool) : SmoothDiskEmbedding (m+1) := SmoothDiskEmbedding.round 0 2 (by norm_num)

/-- The collar chart of the end `i`: the tube map in the collar coordinate. -/
def collarChart (i : Bool) : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)) :=
  ((portAffine i).trans tubeMap).toHomeomorph.toOpenPartialHomeomorph

theorem collarChart_apply (i : Bool) (p : ℝ × Ambient m) :
    collarChart i p=tubeMap (portSign i*(1+p.1),p.2) := rfl

theorem norm_collarChart_sq (i : Bool) (p : ℝ × Ambient m) :
    ‖collarChart i p‖^2=(1+p.1)^2*heightAt p.2^2+‖p.2‖^2 := by
  rw [collarChart_apply,norm_tubeMap_sq]
  change (portSign i*(1+p.1))^2*heightAt p.2^2+‖p.2‖^2=_
  rw [mul_pow]
  rw [show portSign i^2=1 by rw [pow_two,portSign_mul_self],one_mul]

theorem nested (i : Bool) : (inner (m:=m) i).image ⊆ interior (outer (m:=m) i).image := by
  rw [inner,outer,SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image,
    interior_closedBall _ (by norm_num : (4:ℝ)≠0)]
  exact closedBall_subset_ball (by norm_num)

theorem face (i : Bool) (x : Ambient m) (hx : x∈closedBall (0:Ambient m) 1) :
    collarChart i (0,x)∈frontier (inner (m:=m) i).image := by
  rw [inner,SmoothDiskEmbedding.round_image,frontier_closedBall _ (by norm_num : (2:ℝ)≠0),
    mem_sphere_zero_iff_norm]
  have sq := norm_collarChart_sq i ((0:ℝ),x)
  have four := heightAt_sq_of_le (mem_closedBall_zero_iff.mp hx)
  have eq : ‖collarChart i ((0:ℝ),x)‖^2=2^2 := by
    rw [sq]
    change (1+0)^2*heightAt x^2+‖x‖^2=2^2
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp eq

theorem side (i : Bool) (x : Ambient m) (hx : x∈closedBall (0:Ambient m) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), collarChart i (t,x)∉interior (inner (m:=m) i).image := by
  apply eventually_nhdsWithin_of_forall
  intro t ht
  rw [inner,SmoothDiskEmbedding.round_image,interior_closedBall _ (by norm_num : (2:ℝ)≠0),
    mem_ball_zero_iff,not_lt]
  have sq := norm_collarChart_sq i (t,x)
  have four := heightAt_sq_of_le (mem_closedBall_zero_iff.mp hx)
  have hpos := heightAt_pos x
  have tpos : (0:ℝ)<t := ht
  have big : (2:ℝ)^2≤‖collarChart i (t,x)‖^2 := by
    rw [sq]
    change (2:ℝ)^2≤(1+t)^2*heightAt x^2+‖x‖^2
    nlinarith [sq_nonneg (heightAt x),mul_pos tpos (pow_pos hpos 2)]
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp big

/-- The standard attachment of the concrete handle, in round normal form,
with its physical tube. -/
theorem exists_attachment :
    ∃ S : StandardAttachment (outer (m:=m)) inner collarChart, S.Round ∧ Nonempty (PhysicalTube S) := by
  obtain ⟨S,round⟩ := standard_attachment_exists_round (outer (m:=m)) inner nested collarChart
    (fun i => by
      change _ ⊆ ((portAffine i).trans tubeMap).toHomeomorph.toOpenPartialHomeomorph.source
      rw [Homeomorph.toOpenPartialHomeomorph_source]
      exact subset_univ _)
    (fun i => ((portAffine i).trans tubeMap).contDiff.contDiffOn)
    (fun i => ((portAffine i).trans tubeMap).symm.contDiff.contDiffOn) face side
  refine ⟨S,round,⟨{ map := tubeMap
                     smooth := tubeMap.contDiff
                     regular := fun q _ =>
                       chart_fderiv_injective tubeMap.toHomeomorph.toOpenPartialHomeomorph
                         tubeMap.contDiff.contDiffOn tubeMap.symm.contDiff.contDiffOn (mem_univ _)
                     collar := fun i p _ _ => rfl }⟩⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_attachment] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_attachment
