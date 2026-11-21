import ExtendibilityPaper.SectionNine.BridgeFaceTransitionPhysical
import ExtendibilityPaper.SectionNine.BridgeGentleGroove

/-! Gentle grooves in face charts of the capped handle.

For two functions `U`, `V` and a profile `P`, the groove function is
`grooveFun P U V = V - P (V - U)`. For a groove profile it lies between
`min U V` and `V`, equals `V` where `V ≤ U` and equals `U` where
`V - U` is at least the band. Its nonpositive set is therefore contained
in the union of the nonpositive sets of `U` and `V`, contains the
nonpositive set of `V`, and differs from the union only where
`U ≤ 0 < V < U + b`. The groove removes material along the face `U` and
keeps the face `V`.

The differential of the groove function is `(1 - t) dV + t dU` with
`t = P' (V - U)`. For `t` in `[-ε, 1 + ε]` it is within
`ε (‖dU‖ + ‖dV‖)` of a convex combination of `dU` and `dV`.

For a finite family of face charts of the capped handle the differentials
are bounded on a compact neighborhood of each rim piece. With the radius
and the tilt of `disk_of_face_atlas` this gives a radius `δ` and a tilt `ε`
of the family such that every closed body which is the capped handle off a
smaller neighborhood of the rims, and at each frontier point there is
grooved in one of the charts with tilt `ε`, is the image of the closed unit
ball under a global diffeomorphism. The test is stated in the functions of
the chart itself. Either face of the chart may be the one that is kept,
and the chart, the kept face and the profile may change from point to
point.

For one face chart on an open set `O` containing both rims, the grooved
body `grooveBody n O (grooveFun P U V)` is the capped handle off `O` and
the nonpositive set of the groove function on `O`. It is contained in the
capped handle. If the points of `O` with `U ≤ 0 < V < U + b` lie within
`η < δ` of the rims, it is closed, agrees with the capped handle off the
neighborhood of radius `η`, and is a disk.

These statements concern bodies made by this construction. They do not
identify a prescribed rounded body with a grooved one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry DiagonalCorner
namespace GentleGroove

/-! ### The groove function -/

section Abstract
variable {E : Type*}

/-- The defining function of the groove cut along the face `U`, keeping
the face `V`. -/
def grooveFun (P : ℝ → ℝ) (U V : E → ℝ) (q : E) : ℝ := V q - P (V q - U q)

variable {P : ℝ → ℝ} {b ε : ℝ} {U V : E → ℝ} {q : E}

theorem grooveFun_le (H : GrooveProfile P b ε) (U V : E → ℝ) (q : E) :
    grooveFun P U V q ≤ V q := by
  have := H.nonneg (V q - U q)
  unfold grooveFun
  linarith

theorem min_le_grooveFun (H : GrooveProfile P b ε) (U V : E → ℝ) (q : E) :
    min (U q) (V q) ≤ grooveFun P U V q := by
  unfold grooveFun
  rcases le_total (U q) (V q) with h|h
  · have := H.le_self (V q - U q) (by linarith)
    rw [min_eq_left h]
    linarith
  · rw [min_eq_right h,H.eq_zero _ (by linarith),sub_zero]

theorem grooveFun_of_band_le (H : GrooveProfile P b ε) (h : b ≤ V q - U q) :
    grooveFun P U V q = U q := by
  unfold grooveFun
  rw [H.eq_self _ h]
  ring

theorem grooveFun_of_le (H : GrooveProfile P b ε) (h : V q ≤ U q) :
    grooveFun P U V q = V q := by
  unfold grooveFun
  rw [H.eq_zero _ (by linarith),sub_zero]

/-- The groove removes material only. -/
theorem face_of_grooveFun_nonpos (H : GrooveProfile P b ε) (h : grooveFun P U V q ≤ 0) :
    U q ≤ 0 ∨ V q ≤ 0 :=
  min_le_iff.mp ((min_le_grooveFun H U V q).trans h)

/-- The kept face is untouched. -/
theorem grooveFun_nonpos_of_face (H : GrooveProfile P b ε) (h : V q ≤ 0) :
    grooveFun P U V q ≤ 0 :=
  (grooveFun_le H U V q).trans h

/-- Off the set `U ≤ 0 < V < U + b` the grooved body is the union of the
two faces. -/
theorem grooveFun_nonpos_iff (H : GrooveProfile P b ε)
    (off : ¬(U q ≤ 0 ∧ 0 < V q ∧ V q - U q < b)) :
    grooveFun P U V q ≤ 0 ↔ U q ≤ 0 ∨ V q ≤ 0 := by
  refine ⟨face_of_grooveFun_nonpos H,?_⟩
  rintro (hU|hV)
  · by_cases hV : V q ≤ 0
    · exact grooveFun_nonpos_of_face H hV
    · have band : b ≤ V q - U q := by
        by_contra lt
        exact off ⟨hU,not_le.mp hV,not_le.mp lt⟩
      rw [grooveFun_of_band_le H band]
      exact hU
  · exact grooveFun_nonpos_of_face H hV

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_grooveFun (dP : DifferentiableAt ℝ P (V q - U q))
    (dU : DifferentiableAt ℝ U q) (dV : DifferentiableAt ℝ V q) :
    HasFDerivAt (grooveFun P U V)
      ((1 - deriv P (V q - U q)) • fderiv ℝ V q + deriv P (V q - U q) • fderiv ℝ U q) q := by
  have inner : HasFDerivAt (fun p : E => V p - U p) (fderiv ℝ V q - fderiv ℝ U q) q :=
    dV.hasFDerivAt.sub dU.hasFDerivAt
  have outer : HasFDerivAt (P ∘ fun p : E => V p - U p)
      (deriv P (V q - U q) • (fderiv ℝ V q - fderiv ℝ U q)) q :=
    dP.hasDerivAt.comp_hasFDerivAt q inner
  have all : HasFDerivAt (grooveFun P U V)
      (fderiv ℝ V q - deriv P (V q - U q) • (fderiv ℝ V q - fderiv ℝ U q)) q :=
    dV.hasFDerivAt.sub outer
  refine all.congr_fderiv ?_
  ext v
  simp only [sub_apply,add_apply,
    smul_apply,smul_eq_mul]
  ring

/-- A combination `(1 - t) B + t A` with `t` in `[-ε, 1 + ε]` is within
`ε (‖A‖ + ‖B‖)` of a convex combination of `A` and `B`. -/
theorem cone_of_tilt {A B : E →L[ℝ] ℝ} {t ε : ℝ} (hε : 0 ≤ ε) (lo : -ε ≤ t) (hi : t ≤ 1 + ε) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      ‖((1 - t) • B + t • A) - (α • A + β • B)‖ ≤ ε * (‖A‖ + ‖B‖) := by
  have a0 : 0 ≤ max 0 (min t 1) := le_max_left _ _
  have a1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have near : |t - max 0 (min t 1)| ≤ ε := by
    rw [abs_le]
    rcases le_total t 0 with t0|t0
    · rw [min_eq_left (t0.trans zero_le_one),max_eq_left t0]
      constructor <;> linarith
    · rcases le_total t 1 with t1|t1
      · rw [min_eq_left t1,max_eq_right t0]
        constructor <;> linarith
      · rw [min_eq_right t1,max_eq_right zero_le_one]
        constructor <;> linarith
  refine ⟨max 0 (min t 1),1 - max 0 (min t 1),a0,by linarith,by ring,?_⟩
  have eq : ((1 - t) • B + t • A) - (max 0 (min t 1) • A + (1 - max 0 (min t 1)) • B) =
      (t - max 0 (min t 1)) • (A - B) := by
    ext v
    simp only [sub_apply,add_apply,
      smul_apply,smul_eq_mul]
    ring
  rw [eq,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul near (norm_sub_le A B) (norm_nonneg _) hε

/-- The differential of the groove function is within the tilt, times the
size of the two differentials, of a convex combination of them. -/
theorem grooveFun_tilt (dP : DifferentiableAt ℝ P (V q - U q)) (dU : DifferentiableAt ℝ U q)
    (dV : DifferentiableAt ℝ V q) {ε : ℝ} (hε : 0 ≤ ε) (lo : -ε ≤ deriv P (V q - U q))
    (hi : deriv P (V q - U q) ≤ 1 + ε) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      ‖fderiv ℝ (grooveFun P U V) q - (α • fderiv ℝ U q + β • fderiv ℝ V q)‖ ≤
        ε * (‖fderiv ℝ U q‖ + ‖fderiv ℝ V q‖) := by
  rw [(hasFDerivAt_grooveFun dP dU dV).fderiv]
  exact cone_of_tilt hε lo hi

/-- The body `Ω` is grooved at `q` along the face `U`, keeping the face
`V`, with tilt `ε`: near `q` it is the nonpositive set of the groove
function of a smooth profile whose derivative at `V q - U q` lies in
`[-ε, 1 + ε]`. -/
def GrooveGerm (ε : ℝ) (Ω : Set E) (U V : E → ℝ) (q : E) : Prop :=
  ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ -ε ≤ deriv P (V q - U q) ∧ deriv P (V q - U q) ≤ 1 + ε ∧
    ∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ grooveFun P U V p ≤ 0)

omit [NormedSpace ℝ E] in
theorem GrooveProfile.grooveGerm (H : GrooveProfile P b ε) {Ω : Set E}
    (loc : ∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ grooveFun P U V p ≤ 0)) : GrooveGerm ε Ω U V q :=
  ⟨P,H.smooth,H.deriv_lower _,H.deriv_upper _,loc⟩

omit [NormedSpace ℝ E] in
theorem GrooveGerm.mono {ε ε' : ℝ} {Ω : Set E} (h : GrooveGerm ε Ω U V q) (le : ε ≤ ε') :
    GrooveGerm ε' Ω U V q := by
  obtain ⟨P,sP,lo,hi,loc⟩ := h
  exact ⟨P,sP,by linarith,by linarith,loc⟩

/-- A groove germ passes the face test of the chart `(U, V)` at every tilt
`θ` with `ε (‖dU‖ + ‖dV‖) ≤ θ`. -/
theorem GrooveGerm.face_germ {ε : ℝ} {Ω : Set E} (h : GrooveGerm ε Ω U V q) (hε : 0 ≤ ε)
    (cU : ContDiffAt ℝ ∞ U q) (cV : ContDiffAt ℝ ∞ V q) {G θ : ℝ}
    (bound : ‖fderiv ℝ U q‖ + ‖fderiv ℝ V q‖ ≤ G) (small : ε * G ≤ θ) :
    ∃ (φ : E → ℝ) (α β : ℝ), ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧
      0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      ‖fderiv ℝ φ q - (α • fderiv ℝ U q + β • fderiv ℝ V q)‖ ≤ θ * (α + β) := by
  obtain ⟨P,sP,lo,hi,loc⟩ := h
  have smoothφ : ContDiffAt ℝ ∞ (grooveFun P U V) q :=
    cV.sub (sP.contDiffAt.comp q (cV.sub cU))
  obtain ⟨α,β,a0,b0,sum,tilt⟩ := grooveFun_tilt
    ((sP.differentiable (by simp)) _) (cU.differentiableAt (by simp))
    (cV.differentiableAt (by simp)) hε lo hi
  refine ⟨grooveFun P U V,α,β,smoothφ,loc,a0,b0,by rw [sum]; exact one_pos,?_⟩
  rw [sum,mul_one]
  exact tilt.trans ((mul_le_mul_of_nonneg_left bound hε).trans small)

end Abstract

variable {n : ℕ}
local notation "X" => ℝ × Ambient (n+1)

/-! ### Bodies grooved in a finite family of face charts -/

/-- Disk recognition for a body grooved in a finite family of face charts
of the capped handle. There are a radius `δ` and a tilt `ε` of the family
such that the following holds for every closed body `Ω`. Suppose `Ω` is
the capped handle off the closed metric neighborhood of the rims of some
radius `η < δ`, and at each frontier point of `Ω` in that neighborhood
there is a chart whose rim piece is within `δ` of the point in which `Ω`
is grooved with tilt `ε` along one face, keeping the other. Then `Ω` is the
image of the closed unit ball under a global diffeomorphism.

The tilt is measured in the functions of the chart: the bound on the
differentials of each chart on a compact neighborhood of its rim piece
converts it into the tilt of `disk_of_face_atlas`. -/
theorem disk_of_face_atlas_grooves {ι : Type*} [Finite ι] {O C : ι → Set X} {U' V' : ι → X → ℝ}
    (openO : ∀ i, IsOpen (O i)) (compactC : ∀ i, IsCompact (C i)) (CO : ∀ i, C i ⊆ O i)
    (CK : ∀ i, C i ⊆ attachingRims (n+1))
    (sU : ∀ i, ContDiffOn ℝ ∞ (U' i) (O i)) (sV : ∀ i, ContDiffOn ℝ ∞ (V' i) (O i))
    (same : ∀ i, ∀ q ∈ O i, (q ∈ handleBody (n+1) ↔ U' i q ≤ 0 ∨ V' i q ≤ 0))
    (zero : ∀ i, ∀ p ∈ C i, U' i p = 0 ∧ V' i p = 0)
    (regular : ∀ i, ∀ p ∈ C i, fderiv ℝ (U' i) p ≠ 0 ∧ fderiv ℝ (V' i) p ≠ 0) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ (∀ i, thickening δ (C i) ⊆ O i) ∧
      ∀ Ω : Set X, IsClosed Ω → ∀ η : ℝ, η < δ →
      (∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) →
      (∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
        ∃ i, q ∈ thickening δ (C i) ∧
          (GrooveGerm ε Ω (U' i) (V' i) q ∨ GrooveGerm ε Ω (V' i) (U' i) q)) →
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω := by
  obtain ⟨δ₀,θ,hδ₀,hθ,inO,main⟩ := FaceTransition.disk_of_face_atlas openO compactC CO CK
    (fun i => (sU i).of_le (by simp)) (fun i => (sV i).of_le (by simp)) same zero regular
  have sub : ∀ i, cthickening (δ₀ / 2) (C i) ⊆ O i := fun i =>
    (cthickening_subset_thickening' hδ₀ (half_lt_self hδ₀) _).trans (inO i)
  have bound : ∀ i, ∃ G : ℝ, ∀ q ∈ cthickening (δ₀ / 2) (C i),
      ‖fderiv ℝ (U' i) q‖ + ‖fderiv ℝ (V' i) q‖ ≤ G := by
    intro i
    have cont : ContinuousOn (fun q : X => ‖fderiv ℝ (U' i) q‖ + ‖fderiv ℝ (V' i) q‖)
        (cthickening (δ₀ / 2) (C i)) :=
      ((((sU i).continuousOn_fderiv_of_isOpen (openO i) (by simp)).norm).add
        (((sV i).continuousOn_fderiv_of_isOpen (openO i) (by simp)).norm)).mono (sub i)
    obtain ⟨G,hG⟩ := (compactC i).cthickening.exists_bound_of_continuousOn cont
    exact ⟨G,fun q hq => (Real.le_norm_self _).trans (hG q hq)⟩
  choose G hG using bound
  obtain ⟨g,hg⟩ := (Set.finite_range G).bddAbove
  have gle : ∀ i, G i ≤ |g| + 1 := fun i =>
    (hg (mem_range_self i)).trans ((le_abs_self g).trans (by linarith))
  have gpos : 0 < |g| + 1 := by positivity
  have εpos : 0 < θ / (|g| + 1) := div_pos hθ gpos
  refine ⟨δ₀ / 2,θ / (|g| + 1),half_pos hδ₀,εpos,
    fun i => (thickening_mono (half_le_self hδ₀.le) _).trans (inO i),?_⟩
  intro Ω closed η hη agree germ
  refine main Ω closed η (hη.trans (half_lt_self hδ₀)) agree ?_
  intro q fr near
  obtain ⟨i,hi,gr⟩ := germ q fr near
  have hK : q ∈ cthickening (δ₀ / 2) (C i) := thickening_subset_cthickening _ _ hi
  have hO := sub i hK
  have cU : ContDiffAt ℝ ∞ (U' i) q := (sU i).contDiffAt ((openO i).mem_nhds hO)
  have cV : ContDiffAt ℝ ∞ (V' i) q := (sV i).contDiffAt ((openO i).mem_nhds hO)
  have small : θ / (|g| + 1) * G i ≤ θ := by
    have := mul_le_mul_of_nonneg_left (gle i) εpos.le
    rwa [div_mul_cancel₀ θ gpos.ne'] at this
  refine ⟨i,thickening_mono (half_le_self hδ₀.le) _ hi,?_⟩
  rcases gr with gr|gr
  · exact gr.face_germ εpos.le cU cV (hG i q hK) small
  · obtain ⟨φ,α,β,sφ,loc,a0,b0,ab,tilt⟩ :=
      gr.face_germ εpos.le cV cU (by rw [add_comm]; exact hG i q hK) small
    refine ⟨φ,β,α,sφ,loc,b0,a0,by rwa [add_comm],?_⟩
    rw [add_comm (β • fderiv ℝ (U' i) q),add_comm β α]
    exact tilt

/-! ### The body grooved in one chart at both rims -/

/-- The body grooved in a chart on `O`: the capped handle off `O`, and the
nonpositive set of `φ` on `O`, for a function `φ` whose nonpositive set on
`O` lies in the capped handle. -/
def grooveBody (n : ℕ) (O : Set (ℝ × Ambient (n+1))) (φ : ℝ × Ambient (n+1) → ℝ) :
    Set (ℝ × Ambient (n+1)) :=
  {q | q ∈ handleBody (n+1) ∧ (q ∈ O → φ q ≤ 0)}

/-- The grooved body removes material only. -/
theorem grooveBody_subset (O : Set X) (φ : X → ℝ) : grooveBody n O φ ⊆ handleBody (n+1) :=
  fun _ h => h.1

section OneChart
variable {O : Set (ℝ × Ambient (n+1))} {U V : ℝ × Ambient (n+1) → ℝ} {P : ℝ → ℝ} {b ε : ℝ}

/-- On the domain of the chart the grooved body is the nonpositive set of
the groove function. -/
theorem mem_grooveBody_iff (H : GrooveProfile P b ε)
    (same : ∀ q ∈ O, (q ∈ handleBody (n+1) ↔ U q ≤ 0 ∨ V q ≤ 0)) {q : X} (hq : q ∈ O) :
    q ∈ grooveBody n O (grooveFun P U V) ↔ grooveFun P U V q ≤ 0 :=
  ⟨fun h => h.2 hq,fun h => ⟨(same q hq).mpr (face_of_grooveFun_nonpos H h),fun _ => h⟩⟩

/-- The kept face is untouched. -/
theorem mem_grooveBody_of_face (H : GrooveProfile P b ε) {q : X} (body : q ∈ handleBody (n+1))
    (face : q ∈ O → V q ≤ 0) : q ∈ grooveBody n O (grooveFun P U V) :=
  ⟨body,fun hq => grooveFun_nonpos_of_face H (face hq)⟩

/-- The grooved body is the capped handle off the set `U ≤ 0 < V < U + b`
of the chart. -/
theorem grooveBody_agree (H : GrooveProfile P b ε)
    (same : ∀ q ∈ O, (q ∈ handleBody (n+1) ↔ U q ≤ 0 ∨ V q ≤ 0)) {S : Set X}
    (proper : ∀ q ∈ O, U q ≤ 0 → 0 < V q → V q - U q < b → q ∈ S) {p : X} (hp : p ∉ S) :
    p ∈ grooveBody n O (grooveFun P U V) ↔ p ∈ handleBody (n+1) := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun hO => ?_⟩⟩
  exact (grooveFun_nonpos_iff H (fun g => hp (proper p hO g.1 g.2.1 g.2.2))).mpr
    ((same p hO).mp h)

theorem isClosed_grooveBody (H : GrooveProfile P b ε) (cU : ContinuousOn U O)
    (cV : ContinuousOn V O)
    (same : ∀ q ∈ O, (q ∈ handleBody (n+1) ↔ U q ≤ 0 ∨ V q ≤ 0)) {η : ℝ}
    (inO : cthickening η (attachingRims (n+1)) ⊆ O)
    (proper : ∀ q ∈ O, U q ≤ 0 → 0 < V q → V q - U q < b →
      q ∈ thickening η (attachingRims (n+1))) :
    IsClosed (grooveBody n O (grooveFun P U V)) := by
  have cφ : ContinuousOn (grooveFun P U V) O :=
    cV.sub (H.smooth.continuous.comp_continuousOn (cV.sub cU))
  have eq : grooveBody n O (grooveFun P U V) = handleBody (n+1) ∩
      ((thickening η (attachingRims (n+1)))ᶜ ∪
        (cthickening η (attachingRims (n+1)) ∩ grooveFun P U V ⁻¹' Iic 0)) := by
    ext q
    constructor
    · rintro ⟨body,h⟩
      refine ⟨body,?_⟩
      by_cases hT : q ∈ thickening η (attachingRims (n+1))
      · have hc := thickening_subset_cthickening _ _ hT
        exact Or.inr ⟨hc,h (inO hc)⟩
      · exact Or.inl hT
    · rintro ⟨body,h|h⟩
      · exact (grooveBody_agree H same proper h).mpr body
      · exact ⟨body,fun _ => h.2⟩
  rw [eq]
  exact ReferenceFillet.isCompact_handleBody.isClosed.inter
    (isOpen_thickening.isClosed_compl.union
      ((cφ.mono inO).preimage_isClosed_of_isClosed isClosed_cthickening isClosed_Iic))

/-- Disk recognition for the body grooved in one face chart at both rims.
The chart is defined on an open set `O` containing the rims. There are a
radius `δ` and a tilt `ε` of the chart such that for every groove profile
`P` with tilt at most `ε` and band `b`, and every `η < δ`: if the points of
`O` with `U ≤ 0 < V < U + b` lie within `η` of the rims, the body grooved
along `U` is closed, agrees with the capped handle off the neighborhood of
radius `η` of the rims, and is the image of the closed unit ball under a
global diffeomorphism. Exchanging `U` and `V` gives the groove along the
other face. -/
theorem disk_of_rim_chart_groove (openO : IsOpen O) (rims : attachingRims (n+1) ⊆ O)
    (sU : ContDiffOn ℝ ∞ U O) (sV : ContDiffOn ℝ ∞ V O)
    (same : ∀ q ∈ O, (q ∈ handleBody (n+1) ↔ U q ≤ 0 ∨ V q ≤ 0))
    (zero : ∀ p ∈ attachingRims (n+1), U p = 0 ∧ V p = 0)
    (regular : ∀ p ∈ attachingRims (n+1), fderiv ℝ U p ≠ 0 ∧ fderiv ℝ V p ≠ 0) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ thickening δ (attachingRims (n+1)) ⊆ O ∧
      ∀ (P : ℝ → ℝ) (b ε' η : ℝ), GrooveProfile P b ε' → ε' ≤ ε → η < δ →
      (∀ q ∈ O, U q ≤ 0 → 0 < V q → V q - U q < b → q ∈ thickening η (attachingRims (n+1))) →
      IsClosed (grooveBody n O (grooveFun P U V)) ∧
      (∀ p, p ∉ thickening η (attachingRims (n+1)) →
        (p ∈ grooveBody n O (grooveFun P U V) ↔ p ∈ handleBody (n+1))) ∧
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = grooveBody n O (grooveFun P U V) := by
  obtain ⟨δ,ε,hδ,hε,inO,main⟩ := disk_of_face_atlas_grooves (n:=n) (ι:=Unit)
    (O:=fun _ => O) (C:=fun _ => attachingRims (n+1)) (U':=fun _ => U) (V':=fun _ => V)
    (fun _ => openO) (fun _ => ReferenceFillet.isCompact_attachingRims) (fun _ => rims)
    (fun _ => subset_rfl) (fun _ => sU) (fun _ => sV) (fun _ => same) (fun _ => zero)
    (fun _ => regular)
  refine ⟨δ,ε,hδ,hε,inO (),?_⟩
  intro P b ε' η H le hη proper
  have near : cthickening η (attachingRims (n+1)) ⊆ thickening δ (attachingRims (n+1)) :=
    cthickening_subset_thickening' hδ hη _
  have closed := isClosed_grooveBody H sU.continuousOn sV.continuousOn same
    (near.trans (inO ())) proper
  have agree : ∀ p, p ∉ thickening η (attachingRims (n+1)) →
      (p ∈ grooveBody n O (grooveFun P U V) ↔ p ∈ handleBody (n+1)) :=
    fun p hp => grooveBody_agree H same proper hp
  refine ⟨closed,agree,main _ closed η hη
    (fun p hp => agree p (fun h => hp (thickening_subset_cthickening _ _ h))) ?_⟩
  intro q _ hq
  have hO : q ∈ O := inO () (near hq)
  refine ⟨(),near hq,Or.inl ((H.grooveGerm ?_).mono le)⟩
  filter_upwards [openO.mem_nhds hO] with p hp using mem_grooveBody_iff H same hp

end OneChart
end GentleGroove
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.grooveFun_tilt,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.disk_of_face_atlas_grooves,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.isClosed_grooveBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.disk_of_rim_chart_groove] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
