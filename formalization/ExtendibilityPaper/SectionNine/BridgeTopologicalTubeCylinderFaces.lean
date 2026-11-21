import ExtendibilityPaper.SectionNine.BridgeTopologicalTubeCylinder
import ExtendibilityPaper.SectionNine.BridgeCalibratedFarReference

/-! The topological handle in the round ball of `Ambient (m+1)`, with its two
end faces as open face charts of the unit sphere.

A linear isometric frame `frameE m` identifies `ℝ × Ambient m`, with its
Euclidean gauge, with `Ambient (m+1)`. Through it the radial normalization
of `BridgeTopologicalTubeCylinder` is a homeomorphism `tubeBody m` of the
handle `I × D^m` onto the closed unit ball.

The face of label `i` is `tubeFace m i x = frameE ((±1,x) / √(1 + ‖x‖²))`, a
point of the unit sphere for every parameter `x`. It is an open face chart
on the whole parameter space: smooth, injective and with injective
differential, also past the rim. Its restriction to the closed unit disk is
a closed attaching disk.

The end of the handle at level `0` is the face `false` and the end at level
`1` is the face `true`, with the parameter of the handle. A point of the
handle is in a face only if it is on the end of that label. The two faces
are disjoint. No smoothness of `tubeBody` is used or claimed on the wall or
at the rims. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.TopologicalTube
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar
variable {m : ℕ}

/-- The frame as a continuous linear equivalence of the product. -/
def frameE (m : ℕ) : (ℝ × Ambient m) ≃L[ℝ] Ambient (m+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient m)).symm.trans
    (refFrame m).toContinuousLinearEquiv

theorem frameE_apply (z : ℝ × Ambient m) : frameE m z = frameL m z := rfl

theorem norm_frameE_sq (z : ℝ × Ambient m) : ‖frameE m z‖^2 = z.1^2 + ‖z.2‖^2 :=
  norm_frameL_sq z

theorem norm_frameE_le_one (z : ℝ × Ambient m) :
    z.1^2 + ‖z.2‖^2 ≤ 1 ↔ frameE m z ∈ closedBall (0 : Ambient (m+1)) 1 := by
  rw [mem_closedBall_zero_iff,←norm_frameE_sq]
  constructor
  · intro h
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [one_pow]; exact h)
  · intro h
    nlinarith [norm_nonneg (frameE m z)]

/-- The topological handle is homeomorphic to the closed unit ball. -/
def tubeBody (m : ℕ) : (I × RoundBall.Source m) ≃ₜ RoundBall.Source (m+1) :=
  (tubeBall (E:=Ambient m)).trans ((frameE m).toHomeomorph.subtype norm_frameE_le_one)

theorem tubeBody_val (p : I × RoundBall.Source m) :
    (tubeBody m p).val = frameE m (roundMap (tubePoint p)) := rfl

/-- The face of label `i` in the ambient space. -/
def tubeFaceAmbient (m : ℕ) (i : Bool) (x : Ambient m) : Ambient (m+1) :=
  frameE m (faceMap (endSign i) x)

theorem norm_tubeFaceAmbient (i : Bool) (x : Ambient m) : ‖tubeFaceAmbient m i x‖ = 1 := by
  have sq : ‖tubeFaceAmbient m i x‖^2 = 1^2 := by
    rw [tubeFaceAmbient,norm_frameE_sq,faceMap_sphere (endSign_sq i)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp sq

theorem contDiff_tubeFaceAmbient (i : Bool) : ContDiff ℝ ∞ (tubeFaceAmbient m i) :=
  (frameE m).contDiff.comp (contDiff_faceMap (endSign i))

theorem tubeFaceAmbient_injective (i : Bool) : Injective (tubeFaceAmbient m i) :=
  (frameE m).injective.comp (faceMap_injective (endSign_sq i))

set_option synthInstance.maxHeartbeats 400000 in
theorem fderiv_tubeFaceAmbient_injective (i : Bool) (x : Ambient m) :
    Injective (fderiv ℝ (tubeFaceAmbient m i) x) := by
  have dF := ((contDiff_faceMap (E:=Ambient m) (endSign i)).contDiffAt (x:=x)).differentiableAt
    (by simp)
  have comp : HasFDerivAt (tubeFaceAmbient m i)
      ((frameE m : (ℝ × Ambient m) →L[ℝ] Ambient (m+1)).comp
        (fderiv ℝ (faceMap (endSign i)) x)) x :=
    (frameE m : (ℝ × Ambient m) →L[ℝ] Ambient (m+1)).hasFDerivAt.comp x dF.hasFDerivAt
  rw [comp.fderiv]
  exact (frameE m).injective.comp (fderiv_faceMap_injective (endSign_sq i) x)

/-- A smooth injective map of the parameter space into the unit sphere with
injective differential is an open face chart on the whole space. -/
theorem openFaceChartOn_of_ambient {G : Ambient m → Ambient (m+1)} (sG : ContDiff ℝ ∞ G)
    (unit : ∀ x, ‖G x‖ = 1) (inj : Injective G) (reg : ∀ x, Injective (fderiv ℝ G x)) :
    OpenFaceChartOn (fun x => unitDirection (G x)) univ := by
  have ne (x : Ambient m) : G x ≠ 0 := by
    intro h
    have := unit x
    rw [h,norm_zero] at this
    norm_num at this
  have val (x : Ambient m) : (unitDirection (G x) : Ambient (m+1)) = G x := by
    rw [unitDirection_val (ne x),unit x,inv_one,one_smul]
  have sN (x : Ambient m) :
      ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun y => unitDirection (G y)) x :=
    (smooth_unitDirection (ne x)).comp x sG.contMDiff.contMDiffAt
  refine ⟨isOpen_univ,subset_univ _,fun x _ => (sN x).contMDiffWithinAt,?_,?_⟩
  · intro x _ y _ eq
    apply inj
    rw [←val x,←val y]
    exact congrArg Subtype.val eq
  · intro x _
    rw [injective_iff_map_eq_zero]
    intro v hv
    have dι : MDifferentiableAt (𝓡 m) (𝓡 (m+1))
        (fun n : RoundBall.Boundary (m+1) => (n : Ambient (m+1))) (unitDirection (G x)) :=
      (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.mdifferentiableAt (by simp)
    have dN : MDifferentiableAt (𝓡 m) (𝓡 m) (fun y => unitDirection (G y)) x :=
      (sN x).mdifferentiableAt (by simp)
    have left := mfderiv_comp x dι dN
    have same : (fun n : RoundBall.Boundary (m+1) => (n : Ambient (m+1))) ∘
        (fun y => unitDirection (G y)) = G := funext val
    rw [same] at left
    have zero : mfderiv (𝓡 m) (𝓡 (m+1)) G x v = 0 := by
      rw [left]
      change mfderiv (𝓡 m) (𝓡 (m+1)) (fun n : RoundBall.Boundary (m+1) => (n : Ambient (m+1)))
        (unitDirection (G x)) (mfderiv (𝓡 m) (𝓡 m) (fun y => unitDirection (G y)) x v) = 0
      rw [hv,map_zero]
    rw [mfderiv_eq_fderiv] at zero
    exact (injective_iff_map_eq_zero _).mp (reg x) _ zero

/-- The face of label `i` of the handle, as a map into the unit sphere. -/
def tubeFace (m : ℕ) (i : Bool) (x : Ambient m) : RoundBall.Boundary (m+1) :=
  unitDirection (tubeFaceAmbient m i x)

theorem tubeFace_val (i : Bool) (x : Ambient m) :
    (tubeFace m i x : Ambient (m+1)) = frameE m (faceMap (endSign i) x) := by
  have ne : tubeFaceAmbient m i x ≠ 0 := by
    intro h
    have := norm_tubeFaceAmbient i x
    rw [h,norm_zero] at this
    norm_num at this
  rw [tubeFace,unitDirection_val ne,norm_tubeFaceAmbient,inv_one,one_smul]
  rfl

/-- Each face is an open face chart on the whole parameter space: smooth,
injective and immersive past its rim. -/
theorem tubeFace_openFaceChart (i : Bool) : OpenFaceChartOn (tubeFace m i) univ :=
  openFaceChartOn_of_ambient (contDiff_tubeFaceAmbient i) (norm_tubeFaceAmbient i)
    (tubeFaceAmbient_injective i) (fderiv_tubeFaceAmbient_injective i)

/-- The product coordinates of a face point: the signed side of the end. -/
theorem frameE_symm_tubeFace (i : Bool) (x : Ambient m) :
    (frameE m).symm (tubeFace m i x : Ambient (m+1)) = faceMap (endSign i) x := by
  rw [tubeFace_val,ContinuousLinearEquiv.symm_apply_apply]

theorem sign_tubeFace_pos (i : Bool) (x : Ambient m) :
    0 < endSign i * ((frameE m).symm (tubeFace m i x : Ambient (m+1))).1 := by
  rw [frameE_symm_tubeFace]
  exact sign_faceMap_pos (endSign_sq i) x

/-- The closed face of label `i`: the cap on the side of its sign. -/
theorem tubeFace_image (i : Bool) :
    (fun x => (tubeFace m i x : Ambient (m+1))) '' closedBall 0 1 =
      frameE m '' {w | w.1^2 + ‖w.2‖^2 = 1 ∧ 0 < endSign i * w.1 ∧ 1/2 ≤ w.1^2} := by
  rw [←faceMap_image (endSign_sq i),image_image]
  exact image_congr fun x _ => tubeFace_val i x

/-- The two faces are disjoint, on the whole parameter space. -/
theorem tubeFace_ne (x y : Ambient m) : tubeFace m true x ≠ tubeFace m false y := by
  intro h
  have eq := congrArg Subtype.val h
  rw [tubeFace_val,tubeFace_val] at eq
  exact faceMap_disjoint x y ((frameE m).injective eq)

theorem tubeFace_disjoint :
    Disjoint (range (tubeFace m false)) (range (tubeFace m true)) := by
  rw [disjoint_left]
  rintro _ ⟨y,rfl⟩ ⟨x,eq⟩
  exact tubeFace_ne x y eq

/-- The center of the face `true` is the axis of the reference. -/
theorem tubeFace_true_zero : (tubeFace m true 0 : Ambient (m+1)) = (refPole m : Ambient (m+1)) := by
  rw [tubeFace_val,frameE_apply,←frameL_axis]
  congr 1
  simp [faceMap,endSign]

/-- Each end of the handle is the face of its label, with the parameter of
the handle. -/
theorem tubeBody_end (i : Bool) (x : RoundBall.Source m) :
    (tubeBody m (endLevel i,x)).val = (tubeFace m i x.val : Ambient (m+1)) := by
  rw [tubeFace_val,tubeBody_val]
  exact congrArg (frameE m) (tubeBall_end i x)

/-- A point of the handle is in the closed face of label `i` exactly when
it is on the end of that label. The interior levels are mapped off both
faces. -/
theorem tubeBody_mem_face_iff (i : Bool) (p : I × RoundBall.Source m) :
    (tubeBody m p).val ∈ (fun x => (tubeFace m i x : Ambient (m+1))) '' closedBall 0 1 ↔
      p.1 = endLevel i := by
  rw [←tubeBall_mem_face_iff i p]
  constructor
  · rintro ⟨x,hx,eq⟩
    refine ⟨x,hx,(frameE m).injective ?_⟩
    rw [←tubeFace_val]
    exact eq
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,(tubeFace_val i x).trans (congrArg (frameE m) eq)⟩

theorem tubeBody_not_mem_face {p : I × RoundBall.Source m} (lo : p.1 ≠ 0) (hi : p.1 ≠ 1)
    (i : Bool) :
    (tubeBody m p).val ∉ (fun x => (tubeFace m i x : Ambient (m+1))) '' closedBall 0 1 := by
  rw [tubeBody_mem_face_iff]
  cases i
  · exact lo
  · exact hi

/-- The closed attaching disks of the handle: the faces on the closed unit
disk. -/
def tubeEnd (m : ℕ) (i : Bool) (x : RoundBall.Source m) : RoundBall.Boundary (m+1) :=
  tubeFace m i x.val

theorem tubeBody_end_tubeEnd (i : Bool) (x : RoundBall.Source m) :
    tubeBody m (endLevel i,x) = RoundBall.boundaryInclusion (m+1) (tubeEnd m i x) :=
  Subtype.ext (tubeBody_end i x)

theorem tubeEnd_disjoint : Disjoint (range (tubeEnd m false)) (range (tubeEnd m true)) :=
  (tubeFace_disjoint (m:=m)).mono (by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩)
    (by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩)

/-- The closed attaching disks of the handle are smooth injective
immersions of the closed unit disk, rim included. -/
theorem tubeEnd_data [NeZero m] (i : Bool) :
    ContMDiff (𝓡∂ m) (𝓡 m) ∞ (tubeEnd m i) ∧ Injective (tubeEnd m i) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (tubeEnd m i) x) :=
  (tubeFace_openFaceChart (m:=m) i).closed_data

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TopologicalTube.tubeBall,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TopologicalTube.tubeBall_mem_face_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.tubeBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.tubeFace_openFaceChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.tubeBody_mem_face_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.tubeEnd_data] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
