import ExtendibilityPaper.Geometry.SmoothDiskEmbedding
import ExtendibilityPaper.Geometry.EmbeddedBoundaryInterior

/-!
# Ambient coordinates and the actual boundary of a smooth embedded disk

The canonical total representative agrees with the manifold map on the
closed ball. Its smoothness within that ball and its invertible derivative
are derived from the actual ball atlas and the raw embedding data. The
compact convex boundary theorem then identifies the physical interior and
frontier, with no image-boundary identification assumed.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundBall

variable (d : ℕ) [NeZero d]

/-- A total source representative, equal to the literal subtype on the
closed unit ball and to its center outside. Only within-ball smoothness is used. -/
def sourceRetraction (z : Ambient d) : Source d := by
  classical
  exact if hz : z ∈ closedBall 0 1 then ⟨z,hz⟩ else ⟨0,by simp⟩

omit [NeZero d] in
@[simp] theorem sourceRetraction_of_mem {z : Ambient d} (hz : z ∈ closedBall 0 1) :
    sourceRetraction d z = ⟨z,hz⟩ := by simp only [sourceRetraction, dite_eq_left hz]

omit [NeZero d] in
@[simp] theorem sourceRetraction_coe (x : Source d) : sourceRetraction d x.val = x :=
  sourceRetraction_of_mem d x.property

/-- The source representative is genuinely smooth within the closed ball:
its ambient inclusion agrees there with the identity. -/
theorem contMDiffOn_sourceRetraction :
    ContMDiffOn (𝓡 d) (𝓡∂ d) ∞ (sourceRetraction d) (closedBall 0 1) := by
  apply (contMDiffOn_iff_coe d).mpr
  apply contMDiffOn_id.congr
  intro z hz
  simp only [sourceRetraction_of_mem d hz, id_eq]

/-- The actual within derivative of the representative is injective, even
at boundary points. Differentiating its ambient inclusion gives the identity. -/
theorem mfderivWithin_sourceRetraction_injective {z : Ambient d}
    (hz : z ∈ closedBall 0 1) :
    Function.Injective (mfderivWithin (𝓡 d) (𝓡∂ d) (sourceRetraction d) (closedBall 0 1) z) := by
  let A := mfderivWithin (𝓡 d) (𝓡∂ d) (sourceRetraction d) (closedBall 0 1) z
  let B := mfderiv (𝓡∂ d) (𝓡 d) (fun x : Source d => x.val) (sourceRetraction d z)
  have hA := ((contMDiffOn_sourceRetraction d z hz).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hB := ((contMDiff_coe d).mdifferentiableAt
    (x := sourceRetraction d z) (by simp)).hasMFDerivAt
  have hBA : HasFDerivWithinAt
      ((fun x : Source d => x.val) ∘ sourceRetraction d) (B.comp A) (closedBall 0 1) z :=
    (hB.comp_hasMFDerivWithinAt z hA).hasFDerivWithinAt
  have hBAid : HasFDerivWithinAt (id : Ambient d → Ambient d) (B.comp A) (closedBall 0 1) z :=
    hBA.congr' (fun v hv => by simp only [Function.comp_apply, sourceRetraction_of_mem d hv, id_eq]) hz
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : Ambient d) 1) z :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self (by norm_num)⟩) z hz
  have heq : B.comp A = ContinuousLinearMap.id ℝ (Ambient d) :=
    hu.eq hBAid (hasFDerivWithinAt_id z (closedBall 0 1))
  have hleft : Function.LeftInverse B A := by
    intro v
    exact congrArg (fun T : Ambient d →L[ℝ] Ambient d => T v) heq
  exact hleft.injective

end ExtendibilityPaper.Geometry.RoundBall

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The ambient representative of the actual disk map. Its values outside
the closed unit ball play no role in the derivative or boundary arguments. -/
def ambientMap (z : Ambient d) : Ambient d := F.map (RoundBall.sourceRetraction d z)

@[simp] theorem ambientMap_of_mem {z : Ambient d} (hz : z ∈ closedBall 0 1) :
    F.ambientMap z = F.map ⟨z,hz⟩ := by
  simp only [ambientMap, RoundBall.sourceRetraction_of_mem d hz]

@[simp] theorem ambientMap_coe (x : RoundBall.Source d) : F.ambientMap x.val = F.map x := by
  simp only [ambientMap, RoundBall.sourceRetraction_coe]

theorem contDiffOn_ambientMap : ContDiffOn ℝ ∞ F.ambientMap (closedBall 0 1) :=
  (F.map.contMDiff.comp_contMDiffOn (RoundBall.contMDiffOn_sourceRetraction d)).contDiffOn

theorem ambientMap_injOn : InjOn F.ambientMap (closedBall 0 1) := by
  intro z hz w hw heq
  rw [F.ambientMap_of_mem hz, F.ambientMap_of_mem hw] at heq
  exact congrArg Subtype.val (F.injective heq)

/-- Every point of the closed ball, including the sphere, has an actual
invertible within derivative of the ambient representative. -/
theorem exists_ambientMap_derivative_equiv {z : Ambient d} (hz : z ∈ closedBall 0 1) :
    ∃ e : Ambient d ≃L[ℝ] Ambient d,
      HasFDerivWithinAt F.ambientMap (e : Ambient d →L[ℝ] Ambient d) (closedBall 0 1) z := by
  let A := mfderivWithin (𝓡 d) (𝓡∂ d) (RoundBall.sourceRetraction d) (closedBall 0 1) z
  let B := mfderiv (𝓡∂ d) (𝓡 d) F.map (RoundBall.sourceRetraction d z)
  let D : Ambient d →L[ℝ] Ambient d := B.comp A
  have hA := ((RoundBall.contMDiffOn_sourceRetraction d z hz).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hB := (F.map.contMDiff.mdifferentiableAt
    (x := RoundBall.sourceRetraction d z) (by simp)).hasMFDerivAt
  have hD : HasFDerivWithinAt F.ambientMap D (closedBall 0 1) z :=
    (hB.comp_hasMFDerivWithinAt z hA).hasFDerivWithinAt
  have hDi : Function.Injective D :=
    (F.differential_injective (RoundBall.sourceRetraction d z)).comp
      (RoundBall.mfderivWithin_sourceRetraction_injective d hz)
  let e := (D.toLinearMap.linearEquivOfInjective hDi rfl).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  convert hD using 1
  ext v
  rfl

theorem ambientMap_image_closedBall : F.ambientMap '' closedBall 0 1 = F.image := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨RoundBall.sourceRetraction d z,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,F.ambientMap_coe x⟩

/-- The ambient sphere representative is the literal smooth boundary map. -/
theorem ambientMap_image_sphere : F.ambientMap '' sphere 0 1 = range F.boundaryMap := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    let n : RoundBall.Boundary d := ⟨z,hz⟩
    refine ⟨n, ?_⟩
    exact (F.ambientMap_coe (RoundBall.boundaryInclusion d n)).symm
  · rintro ⟨n,rfl⟩
    exact ⟨n.val,n.property,F.ambientMap_coe (RoundBall.boundaryInclusion d n)⟩

/-- The open-ball source points map exactly onto the physical interior. -/
theorem ambientMap_image_ball : F.ambientMap '' ball 0 1 = interior F.image := by
  have h := EmbeddedBoundary.image_interior_eq (isCompact_closedBall (0 : Ambient d) 1)
    (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0,mem_ball_self (by norm_num)⟩)
    (F.contDiffOn_ambientMap.of_le (by simp)) F.ambientMap_injOn
    (fun z hz => F.exists_ambientMap_derivative_equiv hz)
  simpa only [interior_closedBall _ one_ne_zero, F.ambientMap_image_closedBall] using h

/-- The actual source sphere maps exactly onto the physical disk frontier.
This is derived from raw smooth embedding data, not assumed as a field. -/
theorem boundaryMap_range_eq_frontier : range F.boundaryMap = frontier F.image := by
  have h := EmbeddedBoundary.image_frontier_eq (isCompact_closedBall (0 : Ambient d) 1)
    (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0,mem_ball_self (by norm_num)⟩)
    (F.contDiffOn_ambientMap.of_le (by simp)) F.ambientMap_injOn
    (fun z hz => F.exists_ambientMap_derivative_equiv hz)
  simpa only [frontier_closedBall _ one_ne_zero, F.ambientMap_image_closedBall,
    F.ambientMap_image_sphere] using h

/-- The exact interior statement in the original manifold source coordinates. -/
theorem image_source_interior_eq :
    F.map '' {x : RoundBall.Source d | ‖x.val‖ < 1} = interior F.image := by
  rw [← F.ambientMap_image_ball]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,by simpa only [mem_ofPred_eq,mem_ball,dist_zero_right] using hx,F.ambientMap_coe x⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z,ball_subset_closedBall hz⟩, ?_, ?_⟩
    · simpa only [mem_ofPred_eq,mem_ball,dist_zero_right] using hz
    · exact (F.ambientMap_of_mem (ball_subset_closedBall hz)).symm

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.sourceRetraction,
      ``ExtendibilityPaper.Geometry.RoundBall.sourceRetraction_of_mem,
      ``ExtendibilityPaper.Geometry.RoundBall.sourceRetraction_coe,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiffOn_sourceRetraction,
      ``ExtendibilityPaper.Geometry.RoundBall.mfderivWithin_sourceRetraction_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_of_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_coe,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_ambientMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_ambientMap_derivative_equiv,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_image_closedBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_image_sphere,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_image_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.boundaryMap_range_eq_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_source_interior_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
