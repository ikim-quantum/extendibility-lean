import ExtendibilityPaper.SectionNine.ReverseArmTubeCoordinateCollar
import ExtendibilityPaper.SectionNine.ReverseArmSourceCutSource
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognition

/-! # The standard handle presentation of the cut doubled source

The doubled source of two holed sheets joined on a round core is cut into
two full shells and a tube, with the two cut balls about a pole `e` and
about `-e` as material sets in the round coordinates `Θ` of the core.

The cylinder coordinate of a source point is the model tube coordinate of
its position, read in the orthogonal frame of `e`, with the transverse part
carried to the Euclidean base by a linear isometry `co` of the hyperplane.
The collar of the lower face is the collar in normal form in the frame of
`e`, and the collar of the upper face is the same model collar in the frame
of `e` after the reflection of the height. Both use `co`.

All fields of `StandardHandlePresentation` are derived for the immersion of
the doubled source. The annular pieces are the full shells. The coordinate
is smooth, regular and injective on the tube, with values in the open
cylinder. At a point of an annular piece in the closure of the tube the
axial coordinate tends to the port value, and near it the immersion is the
collar chart at the parameter `portSign i * u - 1`. The capped body of the
presentation is the union of the two round caps with the image of the
model tube region under the cylinder coordinate and the physical handle.
The image of the tube is contained in the open cylinder. It is not claimed
to fill it: near the rims the tube is a cusp. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmTube
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

section General
variable {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem injective_fderiv_comp {f : X → Z} {g : Z → W} {x : X} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (ig : Injective (fderiv ℝ g (f x)))
    (jf : Injective (fderiv ℝ f x)) : Injective (fderiv ℝ (g ∘ f) x) := by
  rw [fderiv_comp x hg hf]
  exact ig.comp jf

end General

section Coordinate
variable {m : ℕ} (e : Ambient (m+1)) (he : ‖e‖ = 1) {c η : ℝ} (pf : TubeProfile c η) (r : ℝ)
  (a : normalHyperplane e → ℝ) (co : normalHyperplane e ≃ₗᵢ[ℝ] Ambient m)
  (Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))

/-- The model point of a position in the round coordinates of the core. -/
def modelPoint (z : Ambient (m+1)) : normalHyperplane e × ℝ :=
  (normalFrame e he).symm (Θ.symm z)

/-- The cylinder coordinate of a position. -/
def tubeCoord (z : Ambient (m+1)) : ℝ × Ambient m :=
  ((tubeMap pf r a (modelPoint e he Θ z)).1,co (tubeMap pf r a (modelPoint e he Θ z)).2)

/-- The positions on which the cylinder coordinate is used. -/
def coordDomain : Set (Ambient (m+1)) := {z | modelPoint e he Θ z ∈ tubeDomain pf}

theorem continuous_modelPoint : Continuous (modelPoint e he Θ) :=
  (normalFrame e he).symm.continuous.comp Θ.symm.continuous

theorem contDiff_modelPoint : ContDiff ℝ ∞ (modelPoint e he Θ) :=
  (normalFrame e he).symm.contDiff.comp Θ.symm.contDiff

theorem frame_modelPoint (z : Ambient (m+1)) : Θ (normalFrame e he (modelPoint e he Θ z)) = z := by
  change Θ (normalFrame e he ((normalFrame e he).symm (Θ.symm z))) = z
  rw [ContinuousLinearEquiv.apply_symm_apply, Θ.apply_symm_apply]

theorem modelPoint_frame (q : normalHyperplane e × ℝ) :
    modelPoint e he Θ (Θ (normalFrame e he q)) = q := by
  change (normalFrame e he).symm (Θ.symm (Θ (normalFrame e he q))) = q
  rw [Θ.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem isOpen_coordDomain : IsOpen (coordDomain e he pf Θ) :=
  (isOpen_tubeDomain pf).preimage (continuous_modelPoint e he Θ)

/-- The linear part of the cylinder coordinate. -/
def baseMap : (ℝ × normalHyperplane e) →L[ℝ] (ℝ × Ambient m) :=
  (ContinuousLinearMap.fst ℝ ℝ (normalHyperplane e)).prod
    (co.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ ℝ (normalHyperplane e)))

theorem baseMap_apply (p : ℝ × normalHyperplane e) : baseMap e co p = (p.1,co p.2) := rfl

theorem baseMap_injective : Injective (baseMap e co) := by
  intro p p' h
  have h1 : (baseMap e co p).1 = (baseMap e co p').1 := congrArg Prod.fst h
  have h2 : (baseMap e co p).2 = (baseMap e co p').2 := congrArg Prod.snd h
  exact Prod.ext h1 (co.injective h2)

theorem tubeCoord_eq : tubeCoord e he pf r a co Θ =
    baseMap e co ∘ (tubeMap pf r a ∘ modelPoint e he Θ) := rfl

variable {a}

theorem contDiffAt_tubeCoord (E : CutExit c η a) {z : Ambient (m+1)}
    (hz : z ∈ coordDomain e he pf Θ) : ContDiffAt ℝ ∞ (tubeCoord e he pf r a co Θ) z := by
  rw [tubeCoord_eq]
  have h1 : ContDiffAt ℝ ∞ (tubeMap pf r a ∘ modelPoint e he Θ) z :=
    ContDiffAt.comp (f := modelPoint e he Θ) z (contDiffAt_tubeMap pf r a E.smooth hz)
      (contDiff_modelPoint e he Θ).contDiffAt
  exact ContDiffAt.comp (f := tubeMap pf r a ∘ modelPoint e he Θ) z
    (baseMap e co).contDiff.contDiffAt h1

theorem injective_fderiv_tubeCoord (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hr : 0 < r)
    (E : CutExit c η a) {z : Ambient (m+1)} (hz : z ∈ coordDomain e he pf Θ) :
    Injective (fderiv ℝ (tubeCoord e he pf r a co Θ) z) := by
  rw [tubeCoord_eq]
  have dM : DifferentiableAt ℝ (modelPoint e he Θ) z :=
    (contDiff_modelPoint e he Θ).differentiable (by simp) z
  have dT : DifferentiableAt ℝ (tubeMap pf r a) (modelPoint e he Θ z) :=
    (contDiffAt_tubeMap pf r a E.smooth hz).differentiableAt (by simp)
  have injM : Injective (fderiv ℝ (modelPoint e he Θ) z) := by
    apply injective_fderiv_of_leftInverse (k := fun q => Θ (normalFrame e he q)) dM
    · exact ((Θ.contDiff.comp (normalFrame e he).contDiff).differentiable (by simp) _)
    · exact Eventually.of_forall fun w => frame_modelPoint e he Θ w
  have inner := injective_fderiv_comp dT dM
    (injective_fderiv_tubeMap pf r a hc hη hθ hr E hz) injM
  apply injective_fderiv_comp (baseMap e co).differentiableAt (dT.comp z dM) _ inner
  rw [ContinuousLinearMap.fderiv]
  exact baseMap_injective e co

theorem injOn_tubeCoord (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hr : 0 < r)
    (E : CutExit c η a) : InjOn (tubeCoord e he pf r a co Θ) (coordDomain e he pf Θ) := by
  intro z hz z' hz' eq
  have eq' : baseMap e co (tubeMap pf r a (modelPoint e he Θ z)) =
      baseMap e co (tubeMap pf r a (modelPoint e he Θ z')) := eq
  have h1 := baseMap_injective e co eq'
  have h2 := injOn_tubeMap pf r a hc hη hθ hr E hz hz' h1
  have := congrArg (fun q => Θ (normalFrame e he q)) h2
  simpa only [frame_modelPoint] using this

end Coordinate

section Material
variable {m : ℕ} (e : Ambient (m+1)) (he : ‖e‖ = 1) (hne : ‖-e‖ = 1) {c η : ℝ}
  (Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))

/-- The frame of the face `k`: the orthogonal frame of the pole for the
lower face and its mirror image for the upper face. -/
def faceFrame (k : Bool) : (normalHyperplane e × ℝ) ≃L[ℝ] Ambient (m+1) :=
  cond k (upperFrame e he) (normalFrame e he)

/-- The material set of the sheet `k` in the round coordinates. -/
def faceMaterial (c η : ℝ) (k : Bool) : Set (Ambient (m+1)) :=
  cond k (cutBall (-e) hne c η) (cutBall e he c η)

theorem faceFrame_norm_sq (k : Bool) (q : normalHyperplane e × ℝ) :
    ‖faceFrame e he k q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
  cases k
  · exact normalFrame_norm_sq e he q
  · exact upperFrame_norm_sq e he q

theorem faceFrame_mem (k : Bool) (q : normalHyperplane e × ℝ) :
    faceFrame e he k q ∈ faceMaterial e he hne c η k ↔ q ∈ cutBody c η := by
  cases k
  · exact lowerFrame_mem_cutBall e he q
  · exact upperFrame_mem_cutBall e he hne q

/-- A position lies in the upper cut ball exactly when the mirror image of
its model point lies in the cut body. -/
theorem mem_upper_cutBall_iff (b : Ambient (m+1)) :
    b ∈ cutBall (-e) hne c η ↔
      ((((normalFrame e he).symm b).1,-((normalFrame e he).symm b).2) :
        normalHyperplane e × ℝ) ∈ cutBody c η := by
  rw [← upperFrame_mem_cutBall e he hne]
  have eq : upperFrame e he ((((normalFrame e he).symm b).1,-((normalFrame e he).symm b).2) :
      normalHyperplane e × ℝ) = b := by
    rw [upperFrame_apply]
    change normalFrame e he ((((normalFrame e he).symm b).1,- -((normalFrame e he).symm b).2) :
      normalHyperplane e × ℝ) = b
    rw [neg_neg]
    exact (normalFrame e he).apply_symm_apply b
  rw [eq]

theorem mem_unitBody_symm_iff (b : Ambient (m+1)) :
    (normalFrame e he).symm b ∈ unitBody ↔ b ∈ closedBall (0 : Ambient (m+1)) 1 := by
  change ‖((normalFrame e he).symm b).1‖ ^ 2 + ((normalFrame e he).symm b).2 ^ 2 ≤ 1 ↔ _
  rw [normalFrame_symm_norm_sq, mem_closedBall_zero_iff]
  constructor <;> intro h <;> nlinarith [norm_nonneg b]

end Material

section Handle
variable {m : ℕ} {P : SheetPair (m+1)} {G I : Bool → SmoothDiskEmbedding (m+1)}
  {Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {e : Ambient (m+1)} {he : ‖e‖ = 1} {hne : ‖-e‖ = 1}
  {c η r : ℝ} {a : normalHyperplane e → ℝ}
variable (S : SourceCut P G I Θ (faceMaterial e he hne c η)) (pf : TubeProfile c η)
  (co : normalHyperplane e ≃ₗᵢ[ℝ] Ambient m)

include S in
/-- The model point of a tube point lies in the model tube region. -/
theorem modelPoint_mem_tubeRegion {p : P.Source} (hp : p ∈ tube P I) :
    modelPoint e he Θ (P.physical p) ∈ tubeRegion c η := by
  obtain ⟨b,hb,hf,ht,eq⟩ := (S.mem_tube_iff p).mp hp
  have val : modelPoint e he Θ (P.physical p) = (normalFrame e he).symm b := by
    rw [eq]
    change (normalFrame e he).symm (Θ.symm (Θ b)) = _
    rw [Θ.symm_apply_apply]
  rw [val]
  refine ⟨(mem_unitBody_symm_iff e he b).mpr hb,?_,?_⟩
  · exact hf
  · intro h
    exact ht ((mem_upper_cutBall_iff e he hne b).mpr h)

include S in
/-- The model point of a point in the closure of the tube lies in the unit
body between the heights of the two rims. -/
theorem modelPoint_closure {x : P.Source} (hx : x ∈ closure (tube P I)) :
    modelPoint e he Θ (P.physical x) ∈ unitBody ∧ |(modelPoint e he Θ (P.physical x)).2| ≤ c + η := by
  have closed : IsClosed {q : normalHyperplane e × ℝ | q ∈ unitBody ∧ |q.2| ≤ c + η} :=
    isClosed_unitBody.inter (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  have cont : Continuous fun p : P.Source => modelPoint e he Θ (P.physical p) :=
    (continuous_modelPoint e he Θ).comp P.continuous_physical
  have maps : MapsTo (fun p : P.Source => modelPoint e he Θ (P.physical p)) (tube P I)
      {q : normalHyperplane e × ℝ | q ∈ unitBody ∧ |q.2| ≤ c + η} := fun p hp =>
    ⟨(modelPoint_mem_tubeRegion S hp).1,(tubeRegion_height (modelPoint_mem_tubeRegion S hp)).le⟩
  have h := map_mem_closure cont hx maps
  rwa [closed.closure_eq] at h

include S in
/-- A point of the annular piece `k` in the closure of the tube lies over
the material set of that piece. -/
theorem material_of_annulus_closure {k : Bool} {x : P.Source}
    (hx : x ∈ annulus P I k ∩ closure (tube P I)) :
    Θ.symm (P.physical x) ∈ faceMaterial e he hne c η k := by
  obtain ⟨⟨y,hy,rfl⟩,hcl⟩ := hx
  have ball := (modelPoint_closure S hcl).1
  have hb : Θ.symm (P.physical (P.embed k y)) ∈ closedBall (0 : Ambient (m+1)) 1 :=
    (mem_unitBody_symm_iff e he _).mp ball
  by_contra notM
  apply hy
  have mem := (S.hole k).removed ⟨_,⟨hb,notM⟩,rfl⟩
  rw [Θ.apply_symm_apply] at mem
  exact mem

/-- The standard handle presentation of the cut doubled source. -/
def handlePresentation (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η))) (E : CutExit c η a) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    StandardHandlePresentation P.region := by
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  have hθ0 : 0 ≤ c + η := by linarith
  have domain : ∀ x : P.Source, x ∈ closure (tube P I) →
      P.physical x ∈ coordDomain e he pf Θ := fun x hx =>
    mem_tubeDomain pf hθ (modelPoint_closure S hx).1 (modelPoint_closure S hx).2
  have contCoord : ∀ x : P.Source, x ∈ closure (tube P I) →
      ContinuousAt (fun p : P.Source => tubeCoord e he pf r a co Θ (P.physical p)) x :=
    fun x hx => ContinuousAt.comp (f := P.physical)
      (contDiffAt_tubeCoord e he pf r co Θ E (domain x hx)).continuousAt
      P.continuous_physical.continuousAt
  have inCylinder : ∀ p : P.Source, p ∈ tube P I →
      tubeCoord e he pf r a co Θ (P.physical p) ∈ Ioo (-1 : ℝ) 1 ×ˢ closedBall (0 : Ambient m) 1 := by
    intro p hp
    have reg := modelPoint_mem_tubeRegion S hp
    refine ⟨tubeMap_fst_mem pf r a hc hη hθ E reg,?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖co (tubeMap pf r a (modelPoint e he Θ (P.physical p))).2‖ ≤ 1
    rw [co.norm_map]
    exact tubeMap_snd_norm_le pf r a hθ hr hr2 reg.1 (tubeRegion_height reg).le
  have fullShell : ∀ k : Bool, closedBall P.center P.radius \ interior (I k).image ⊆
      P.physical '' annulus P I k := fun k => (S.physical_image_annulus k).superset
  -- the axial coordinate at a contact point is the port value
  have portValue : ∀ (k : Bool) (x : P.Source), x ∈ annulus P I k ∩ closure (tube P I) →
      (tubeCoord e he pf r a co Θ (P.physical x)).1 = portSign k := by
    intro k x hx
    have mat := material_of_annulus_closure S hx
    obtain ⟨ball,height⟩ := modelPoint_closure S hx.2
    have neBot : NeBot (𝓝[tube P I] x) := mem_closure_iff_nhdsWithin_neBot.mp hx.2
    have lim : Tendsto (fun p : P.Source => (tubeCoord e he pf r a co Θ (P.physical p)).1)
        (𝓝[tube P I] x) (𝓝 (tubeCoord e he pf r a co Θ (P.physical x)).1) :=
      ((continuous_fst.continuousAt.comp (contCoord x hx.2)).tendsto).mono_left
        nhdsWithin_le_nhds
    have inside : ∀ᶠ p in 𝓝[tube P I] x,
        (tubeCoord e he pf r a co Θ (P.physical p)).1 ∈ Ioo (-1 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (inCylinder p hp).1
    cases k
    · have le : (tubeCoord e he pf r a co Θ (P.physical x)).1 ≤ -1 :=
        tubeMap_fst_le_of_cut pf r a hη hθ hc E mat height
      have ge : (-1 : ℝ) ≤ (tubeCoord e he pf r a co Θ (P.physical x)).1 :=
        ge_of_tendsto lim (inside.mono fun p hp => hp.1.le)
      change _ = (if false then (1 : ℝ) else -1)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_antisymm le ge
    · have mem := (mem_upper_cutBall_iff e he hne _).mp mat
      have ge : 1 ≤ (tubeCoord e he pf r a co Θ (P.physical x)).1 :=
        one_le_tubeMap_fst_of_cut pf r a hη hθ hc E mem height
      have le : (tubeCoord e he pf r a co Θ (P.physical x)).1 ≤ 1 :=
        le_of_tendsto lim (inside.mono fun p hp => hp.2.le)
      change _ = (if true then (1 : ℝ) else -1)
      simp only [↓reduceIte]
      exact le_antisymm le ge
  exact {
    outer := fun _ => SmoothDiskEmbedding.round P.center P.radius P.radius_pos
    inner := I
    nested := fun k => by
      rw [SmoothDiskEmbedding.round_image]
      exact S.nested k
    collar := fun k => faceCollar (faceFrame e he k) co Θ hr E
    cover := fun k => faceCollar_cover (faceFrame e he k) co hr hr2 hθ0 hθ E
    smooth := fun k => contDiffOn_faceCollar (faceFrame e he k) co hr E
    smooth_symm := fun k => contDiffOn_faceCollar_symm (faceFrame e he k) co hr E
    face := fun k x hx => faceCollar_face (faceFrame e he k) co (faceFrame_norm_sq e he k)
      (faceFrame_mem e he hne k) (S.hole k) hr hr2 hθ0 hθ E hx
    side := fun k x hx => faceCollar_side (faceFrame e he k) co (faceFrame_mem e he hne k)
      (S.hole k) hr hr2 hθ0 hθ E hx
    attachment := {
      ann := annulus P I
      compact_ann := isCompact_annulus P I
      ann_disjoint := S.annulus_disjoint
      ann_injective := injOn_annulus P I
      ann_shell := fun k p hp => by
        rw [SmoothDiskEmbedding.round_image]
        exact (S.physical_image_annulus k).subset ⟨p,hp,rfl⟩
      tube := tube P I
      open_tube := isOpen_tube P I
      cover := annulus_or_tube P I
      coord := fun p => tubeCoord e he pf r a co Θ (P.physical p)
      smooth_coord := by
        have hg : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ (tubeCoord e he pf r a co Θ)
            (coordDomain e he pf Θ) :=
          ContDiffOn.contMDiffOn fun z hz =>
            (contDiffAt_tubeCoord e he pf r co Θ E hz).contDiffWithinAt
        exact hg.comp P.region.map.contMDiff.contMDiffOn
          (fun p hp => domain p (subset_closure hp))
      regular_coord := fun x hx => by
        have hz := domain x (subset_closure hx)
        have dg : DifferentiableAt ℝ (tubeCoord e he pf r a co Θ) (P.physical x) :=
          (contDiffAt_tubeCoord e he pf r co Θ E hz).differentiableAt (by simp)
        have hgd : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ × Ambient m) (tubeCoord e he pf r a co Θ)
            (P.region.map x) := dg.mdifferentiableAt
        have hfd : MDifferentiableAt (𝓡∂ (m+1)) (𝓡 (m+1)) P.region.map x :=
          P.region.map.contMDiff.mdifferentiableAt (by simp)
        have injG : Injective (mfderiv (𝓡 (m+1)) 𝓘(ℝ,ℝ × Ambient m) (tubeCoord e he pf r a co Θ)
            (P.region.map x)) := by
          rw [mfderiv_eq_fderiv]
          exact injective_fderiv_tubeCoord e he pf r co Θ hc hη hθ hr E hz
        have comp := mfderiv_comp x hgd hfd
        intro v w hvw
        have eq : mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m)
            (tubeCoord e he pf r a co Θ ∘ P.region.map) x v =
            mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m)
              (tubeCoord e he pf r a co Θ ∘ P.region.map) x w := hvw
        rw [comp] at eq
        exact P.region.differential_injective x (injG eq)
      coord_injective := fun p hp p' hp' eq =>
        S.injOn_tube hp hp' (injOn_tubeCoord e he pf r co Θ hc hη hθ hr E
          (domain p (subset_closure hp)) (domain p' (subset_closure hp')) eq)
      cylinder := inCylinder
      ends := fun k x hx => by
        have lim : Tendsto (fun p : P.Source => (tubeCoord e he pf r a co Θ (P.physical p)).1)
            (𝓝[tube P I] x) (𝓝 (tubeCoord e he pf r a co Θ (P.physical x)).1) :=
          ((continuous_fst.continuousAt.comp (contCoord x hx.2)).tendsto).mono_left
            nhdsWithin_le_nhds
        rw [portValue k x hx] at lim
        exact lim
      attach := fun k x hx => by
        have mat := material_of_annulus_closure S hx
        obtain ⟨ball,height⟩ := modelPoint_closure S hx.2
        have contH : Continuous fun p : P.Source => (modelPoint e he Θ (P.physical p)).2 :=
          continuous_snd.comp ((continuous_modelPoint e he Θ).comp P.continuous_physical)
        cases k
        · have low : (modelPoint e he Θ (P.physical x)).2 < -pf.κ := by
            have h := cutBody_height hη (show c ≤ 1 by linarith) mat
            have h' : (modelPoint e he Θ (P.physical x)).2 ≤ -c := h
            linarith [pf.κ_lt]
          have ev : ∀ᶠ p in 𝓝[tube P I] x, (modelPoint e he Θ (P.physical p)).2 < -pf.κ :=
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt contH continuous_const).mem_nhds low)
          filter_upwards [ev, self_mem_nhdsWithin] with p hp hpt
          have reg := modelPoint_mem_tubeRegion S hpt
          have hgt : -1 < (modelPoint e he Θ (P.physical p)).2 := by
            linarith [(abs_lt.mp (tubeRegion_height reg)).1]
          have key := modelCollar_tubeMap_south pf r hr a E.smooth hp.le hgt
          change P.physical p = faceCollar (normalFrame e he) co Θ hr E
            ((if false then (1 : ℝ) else -1) *
              (tubeMap pf r a (modelPoint e he Θ (P.physical p))).1 - 1,
              co (tubeMap pf r a (modelPoint e he Θ (P.physical p))).2)
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [faceCollar_apply]
          change P.physical p = Θ (normalFrame e he (modelCollar r hr a E.smooth
            (-1 * (tubeMap pf r a (modelPoint e he Θ (P.physical p))).1 - 1,
              co.symm (co (tubeMap pf r a (modelPoint e he Θ (P.physical p))).2))))
          rw [co.symm_apply_apply, neg_one_mul, key]
          exact (frame_modelPoint e he Θ (P.physical p)).symm
        · have mem := (mem_upper_cutBall_iff e he hne _).mp mat
          have high : pf.κ < (modelPoint e he Θ (P.physical x)).2 := by
            have h := cutBody_height hη (show c ≤ 1 by linarith) mem
            have h' : -(modelPoint e he Θ (P.physical x)).2 ≤ -c := h
            linarith [pf.κ_lt]
          have ev : ∀ᶠ p in 𝓝[tube P I] x, pf.κ < (modelPoint e he Θ (P.physical p)).2 :=
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const contH).mem_nhds high)
          filter_upwards [ev, self_mem_nhdsWithin] with p hp hpt
          have reg := modelPoint_mem_tubeRegion S hpt
          have hlt : (modelPoint e he Θ (P.physical p)).2 < 1 := by
            linarith [(abs_lt.mp (tubeRegion_height reg)).2]
          have key := modelCollar_tubeMap_north pf r hr a E.smooth hp.le hlt
          change P.physical p = faceCollar (upperFrame e he) co Θ hr E
            ((if true then (1 : ℝ) else -1) *
              (tubeMap pf r a (modelPoint e he Θ (P.physical p))).1 - 1,
              co (tubeMap pf r a (modelPoint e he Θ (P.physical p))).2)
          simp only [↓reduceIte]
          rw [faceCollar_apply]
          change P.physical p = Θ (upperFrame e he (modelCollar r hr a E.smooth
            (1 * (tubeMap pf r a (modelPoint e he Θ (P.physical p))).1 - 1,
              co.symm (co (tubeMap pf r a (modelPoint e he Θ (P.physical p))).2))))
          rw [co.symm_apply_apply, one_mul, key, upperFrame_apply]
          change P.physical p = Θ (normalFrame e he
            (((modelPoint e he Θ (P.physical p)).1,- -(modelPoint e he Θ (P.physical p)).2) :
              normalHyperplane e × ℝ))
          rw [neg_neg]
          exact (frame_modelPoint e he Θ (P.physical p)).symm }
    full := fun k z hz =>
      fullShell k ⟨(SmoothDiskEmbedding.round_image P.center P.radius P.radius_pos).subset hz.1,
        hz.2⟩ }

include S in
/-- The image of the tube under the cylinder coordinate is the image of the
model tube region. It does not depend on the sheets. -/
theorem tubeCoord_image_tube :
    (fun p : P.Source => tubeCoord e he pf r a co Θ (P.physical p)) '' tube P I =
      baseMap e co '' (tubeMap pf r a '' tubeRegion c η) := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,⟨_,modelPoint_mem_tubeRegion S hp,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    have mem : Θ (normalFrame e he q) ∈ P.physical '' tube P I := by
      rw [S.physical_image_tube]
      refine ⟨normalFrame e he q,⟨?_,?_⟩,rfl⟩
      · apply (mem_unitBody_symm_iff e he _).mp
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hq.1
      · rintro (h | h)
        · exact hq.2.1 ((lowerFrame_mem_cutBall e he q).mp h)
        · have h' := (mem_upper_cutBall_iff e he hne _).mp h
          rw [ContinuousLinearEquiv.symm_apply_apply] at h'
          exact hq.2.2 h'
    obtain ⟨p,hp,eq⟩ := mem
    refine ⟨p,hp,?_⟩
    change tubeCoord e he pf r a co Θ (P.physical p) = _
    rw [eq]
    change baseMap e co (tubeMap pf r a (modelPoint e he Θ (Θ (normalFrame e he q)))) = _
    rw [modelPoint_frame]

/-- The capped body of the presentation: the two round caps and the image
of the model tube region under the cylinder coordinate and the physical
handle. It is one explicit subset of the handle chart, independent of the
sheets, of the holes and of the round coordinates of the core. -/
theorem handlePresentation_cappedBody (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8)
    (hr : 0 < r) (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η))) (E : CutExit c η a) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    (handlePresentation S pf co hc hη hθ hr hr2 E).cappedBody =
      roundCaps m ∪ physicalHandle '' (baseMap e co '' (tubeMap pf r a '' tubeRegion c η)) := by
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  rw [← tubeCoord_image_tube S pf co]
  rfl

include S in
/-- The unmarked two-holed disk presentation of the cut doubled source from
a disk realization of the explicit capped set of the model. -/
theorem puncturedPresentation_of_model_disk [NeZero m] (hc : 0 < c) (hη : 0 < η)
    (hθ : c + η ≤ 1 / 8) (hr : 0 < r) (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η)))
    (E : CutExit c η a)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1 =
      roundCaps m ∪ physicalHandle '' (baseMap e co '' (tubeMap pf r a '' tubeRegion c η))) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    Nonempty (BridgeSpine.PuncturedPresentation (m+1) P.Source P.atlas.Boundary) := by
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  apply (handlePresentation S pf co hc hη hθ hr hr2 E).puncturedPresentation_of_disk
  rw [handlePresentation_cappedBody S pf co hc hη hθ hr hr2 E]
  exact disk

include S in
/-- The cut doubled source has a standard handle presentation. -/
theorem exists_handlePresentation (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    Nonempty (StandardHandlePresentation P.region) := by
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  obtain ⟨a,E⟩ := exists_cutExit (Y := normalHyperplane e) hc hη hθ
  have ratioPos : 0 < (1 + (c + η)) / (1 - (c + η)) := div_pos (by linarith) (by linarith)
  have rank : Module.finrank ℝ (normalHyperplane e) = m := finrank_normalHyperplane e he
  let co : normalHyperplane e ≃ₗᵢ[ℝ] Ambient m :=
    ((stdOrthonormalBasis ℝ (normalHyperplane e)).reindex (finCongr rank)).repr
  exact ⟨handlePresentation S (simpleProfile hc hη hθ) co hc hη hθ (Real.sqrt_pos.mpr ratioPos)
    (Real.sq_sqrt ratioPos.le) E⟩

end Handle

end ExtendibilityPaper.SectionNine.ReverseArmTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmTube.contDiffAt_tubeCoord,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.injective_fderiv_tubeCoord,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.injOn_tubeCoord,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.modelPoint_mem_tubeRegion,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.handlePresentation,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.handlePresentation_cappedBody,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.puncturedPresentation_of_model_disk,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.exists_handlePresentation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmTube.handlePresentation
