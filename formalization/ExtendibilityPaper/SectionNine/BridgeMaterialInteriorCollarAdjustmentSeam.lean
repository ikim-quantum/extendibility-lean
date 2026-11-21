import ExtendibilityPaper.SectionNine.BridgeMaterialInteriorCollarAdjustment
import ExtendibilityPaper.SectionNine.BridgeReferenceAtlasIndependenceTurn

/-! The common extension at a point in the interior of a face, from a
shared physical collar of the cut.

**The criterion on the reference.** `commonExtension_of_seam_readings`
holds for every ball matching `A` and every point `q` which `A` sends to the
face point with parameter `y₀`, `‖y₀‖ < 1`. In the calibrated seam
coordinates `c` of `BridgeCalibratedInteriorReference` the middle disk
occupies the levels `0 ≤ c.1` and the end `i` the levels `c.1 ≤ 0`. If one
map `κ`, smooth at `(0,y₀)` with injective derivative there, gives

* `raw none v = κ c` whenever `A.A v` is the point of the middle collar at
  depth `c.1` over `c.2`, and
* `raw (some i) v = κ c` whenever `A.C i v` is the point of the end collar
  at depth `c.1 / (c.1 - 1)` over `c.2`,

then `κ ∘ g⁻¹` is a common extension at `q` for the corrected matching,
where `g` is the calibrated seam chart. All other representatives are
excluded: an interior point of an end is no point of the middle disk or of
the other end, and the two ends are placed disjointly.

**The material statement.** `commonExtension_of_shared_collar` starts from a
collar-normalized matching `M` of the diagram with attaching charts `F`,
`H`, and from a shared product collar of the cut: a map `Γ` on a
neighborhood of `(0,x₀)`, smooth with injective derivative, such that

* the middle parametrization at affine depth `t ≥ 0` over `x` is `Γ (t,x)`;
* the end parametrization at affine depth `t ≥ 0` over `x` is `Γ (-t,x)`.

The matching is adjusted by `radialAdjust`, which puts the collars of all
three disks in the exponential gauge, and then by the near correction. The
middle disk at depth `t` then has calibrated level `1 - exp (-t)` and the
end at depth `t` has calibrated level `1 - exp t`. So both readings are
`Γ (-log (1 - c.1), O⁻¹ c.2)`, the map `Γ ∘ seamDepth O`.

`commonExtension_of_piece_collar` states the same for a material piece
presentation, with the two collar conditions tested on the handle and on
the annulus through the given immersion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open MaterialReference CalibratedInterior

namespace InteriorCollar

/-! ### Two general facts -/

/-- A map with a differentiable local left inverse has injective
derivative. -/
theorem injective_fderiv_of_leftInverse {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {φ : E₁ → E₂} {θ : E₂ → E₁}
    {p : E₁} (hφ : DifferentiableAt ℝ φ p) (hθ : DifferentiableAt ℝ θ (φ p))
    (inv : ∀ᶠ z in 𝓝 p, θ (φ z) = z) : Injective (fderiv ℝ φ p) := by
  have comp : HasFDerivAt (θ ∘ φ) ((fderiv ℝ θ (φ p)).comp (fderiv ℝ φ p)) p :=
    hθ.hasFDerivAt.comp p hφ.hasFDerivAt
  have idd : HasFDerivAt (θ ∘ φ) (ContinuousLinearMap.id ℝ E₁) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq inv
  have eq := comp.unique idd
  have key : ∀ u, fderiv ℝ θ (φ p) (fderiv ℝ φ p u) = u := fun u => by
    have := DFunLike.congr_fun eq u
    simpa using this
  intro u w e
  rw [← key u,← key w,e]

variable {m : ℕ}
local notation "V" => Ambient (m+1)

/-- An interior point of the middle disk is no point of an end. -/
theorem middle_ne_tip_of_norm_lt {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    {j : Bool} {v w : V} (hw : ‖w‖ < 1) :
    Attachment.middle f h w ≠ Attachment.tip f h j v := by
  intro eq
  have hw' : w ∈ closedBall (0:V) 1 := mem_closedBall_zero_iff.mpr hw.le
  unfold Attachment.tip Attachment.middle at eq
  rw [RoundBall.sourceRetraction_of_mem (m+1) hw'] at eq
  exact Sum.inl_ne_inr (Attachment.eq_of_radius_lt eq
    (show Disks.radius (Sum.inl (⟨w,hw'⟩ : RoundBall.Source (m+1))) < 1 from hw))

/-! ### The signed depth of a calibrated level -/

/-- The signed affine depth in the exponential gauge of a calibrated level,
with the turn of the face parameter undone. -/
def seamDepth (L : Ambient m ≃ₗᵢ[ℝ] Ambient m) (c : ℝ × Ambient m) : ℝ × Ambient m :=
  (-Real.log (1-c.1),L.symm c.2)

/-- The calibrated level of a signed depth. -/
def seamLevel (L : Ambient m ≃ₗᵢ[ℝ] Ambient m) (p : ℝ × Ambient m) : ℝ × Ambient m :=
  (1-Real.exp (-p.1),L p.2)

theorem seamLevel_seamDepth (L : Ambient m ≃ₗᵢ[ℝ] Ambient m) {c : ℝ × Ambient m}
    (hc : c.1 < 1) : seamLevel L (seamDepth L c) = c := by
  unfold seamLevel seamDepth
  refine Prod.ext ?_ (L.apply_symm_apply c.2)
  change 1-Real.exp (- -Real.log (1-c.1)) = c.1
  rw [neg_neg,Real.exp_log (by linarith)]
  ring

theorem seamDepth_face (L : Ambient m ≃ₗᵢ[ℝ] Ambient m) (x : Ambient m) :
    seamDepth L (0,L x) = (0,x) := by
  simp [seamDepth]

theorem contDiffAt_seamDepth (L : Ambient m ≃ₗᵢ[ℝ] Ambient m) {c : ℝ × Ambient m}
    (hc : c.1 < 1) : ContDiffAt ℝ ∞ (seamDepth L) c :=
  (((contDiffAt_const.sub contDiffAt_fst).log (by
    change (1:ℝ)-c.1 ≠ 0
    linarith)).neg).prodMk (L.symm.contDiff.contDiffAt.comp c contDiffAt_snd)

theorem contDiff_seamLevel (L : Ambient m ≃ₗᵢ[ℝ] Ambient m) : ContDiff ℝ ∞ (seamLevel L) :=
  (contDiff_const.sub (Real.contDiff_exp.comp contDiff_fst.neg)).prodMk
    (L.contDiff.comp contDiff_snd)

/-! ### The criterion on the reference -/

section Criterion

/-- The criterion in calibrated seam coordinates: a single smooth regular
expression for the readings of the middle disk and of the end gives the
common extension for the corrected matching. -/
theorem commonExtension_of_seam_readings (K : NearCorrection m)
    {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    (A : BallMatch f (refMiddle m) h (refEnd m)) (X : Bool → SmoothDiskEmbedding (m+1))
    (raw : Option Bool → V → V) (i : Bool) {y₀ : Ambient m} (hy : ‖y₀‖ < 1)
    {q : Attachment f h} (hq : A.homeomorph q = calSeam m i (0,y₀))
    (κ : ℝ × Ambient m → V) (smooth : ContDiffAt ℝ ∞ κ (0,y₀))
    (regular : Injective (fderiv ℝ κ (0,y₀)))
    (readings : ∀ᶠ c in 𝓝 ((0,y₀) : ℝ × Ambient m), ∀ v ∈ closedBall (0:V) 1,
      (0 ≤ c.1 → A.A v = outerCollar (refMiddleChart m i) c → raw none v = κ c) ∧
      (c.1 ≤ 0 → A.C i v = outerCollar (backChart m) (c.1/(c.1-1),c.2) →
        Attachment.tip f h i v ∈ Attachment.punctured f h X → raw (some i) v = κ c)) :
    CommonExtension (K.correctMatch A) X raw q := by
  obtain ⟨g,src,sg,sginv,agree,-⟩ := exists_calibrated_seam_coordinates K i hy
  have gp : K.point (calSeam m i (0,y₀)) = g (0,y₀) := agree.self_of_nhds
  have base : (K.correctMatch A).ballPoint q = g (0,y₀) := by
    rw [K.correctMatch_point,hq,gp]
  have back : g.symm (g (0,y₀)) = (0,y₀) := g.left_inv src
  have tgt : g (0,y₀) ∈ g.target := g.map_source src
  have small : ∀ᶠ c in 𝓝 ((0,y₀) : ℝ × Ambient m), c.1 < 1 ∧ ‖c.2‖ < 1 :=
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds ⟨show (0:ℝ) < 1 from zero_lt_one,hy⟩
  have good : ∀ᶠ c in 𝓝 (g.symm (g (0,y₀))), K.point (calSeam m i c) = g c ∧
      (∀ v ∈ closedBall (0:V) 1,
        (0 ≤ c.1 → A.A v = outerCollar (refMiddleChart m i) c → raw none v = κ c) ∧
        (c.1 ≤ 0 → A.C i v = outerCollar (backChart m) (c.1/(c.1-1),c.2) →
          Attachment.tip f h i v ∈ Attachment.punctured f h X → raw (some i) v = κ c)) ∧
      (c.1 < 1 ∧ ‖c.2‖ < 1) := by
    rw [back]
    exact agree.and (readings.and small)
  have pull := (g.open_target.eventually_mem tgt).and
    ((g.continuousAt_symm tgt).eventually good)
  have key : ∀ (p : V) (c : ℝ × Ambient m), g.symm p = c →
      (p ∈ g.target ∧ K.point (calSeam m i (g.symm p)) = g (g.symm p) ∧
        (∀ v ∈ closedBall (0:V) 1,
          (0 ≤ (g.symm p).1 → A.A v = outerCollar (refMiddleChart m i) (g.symm p) →
            raw none v = κ (g.symm p)) ∧
          ((g.symm p).1 ≤ 0 →
            A.C i v = outerCollar (backChart m) ((g.symm p).1/((g.symm p).1-1),(g.symm p).2) →
            Attachment.tip f h i v ∈ Attachment.punctured f h X →
            raw (some i) v = κ (g.symm p))) ∧
        ((g.symm p).1 < 1 ∧ ‖(g.symm p).2‖ < 1)) →
      ∀ (i' : Option Bool) (v : V), v ∈ closedBall (0:V) 1 →
        includeDisk f h i' v ∈ Attachment.punctured f h X →
        p = placeDisk (refPole m).val i' (diskMatch (K.correctMatch A) i' v) →
        κ c = raw i' v := by
    intro p c hc hP i' v hv occ eqP
    obtain ⟨hT,hag,hread,c1,cy⟩ := hP
    rw [hc] at hag hread c1 cy
    have Pc : p = K.point (calSeam m i c) := by
      rw [hag,← hc]
      exact (g.right_inv hT).symm
    have rep : p = K.point (A.homeomorph (includeDisk f h i' v)) := by
      rw [eqP,← place_representative (K.correctMatch A) i' hv,K.correctMatch_point]
    have Q : calSeam m i c = A.homeomorph (includeDisk f h i' v) :=
      K.toBallMatch.ballPoint_injective (Pc.symm.trans rep)
    obtain ⟨rm,re⟩ := hread v hv
    by_cases c0 : 0 ≤ c.1
    · have cs : calSeam m i c = Attachment.middle (refMiddle m) (refEnd m)
          (outerCollar (refMiddleChart m i) c) := by
        simp only [calSeam,c0,↓reduceIte]
      have wmem : outerCollar (refMiddleChart m i) c ∈ closedBall (0:V) 1 :=
        outerCollar_mem_closedBall _ c0 c1.le
      cases i' with
      | none =>
        change calSeam m i c = A.homeomorph (Attachment.middle f h v) at Q
        rw [cs,A.homeomorph_middle hv] at Q
        have pt := congrArg K.point Q
        rw [K.point_middle wmem,K.point_middle (A.mapsA v hv)] at pt
        have inj := (packMid_bijOn norm_refPole).injOn (K.toBallMatch.mapsA _ wmem)
          (K.toBallMatch.mapsA _ (A.mapsA v hv)) pt
        exact (rm c0 (K.J.injective inj).symm).symm
      | some j =>
        change calSeam m i c = A.homeomorph (Attachment.tip f h j v) at Q
        change Attachment.tip f h j v ∈ Attachment.punctured f h X at occ
        rw [cs,A.homeomorph_tip j hv] at Q
        have cz : c.1 = 0 := by
          by_contra ne
          have lt : ‖outerCollar (refMiddleChart m i) c‖ < 1 := by
            rw [norm_outerCollar _ c1.le]
            have : 0 < c.1 := lt_of_le_of_ne c0 (Ne.symm ne)
            linarith
          exact middle_ne_tip_of_norm_lt lt Q
        have w : outerCollar (refMiddleChart m i) c = (refMiddleChart m i c.2 : V) := by
          have ce : c = (0,c.2) := Prod.ext cz rfl
          rw [ce,outerCollar_zero]
        have pt := congrArg K.point Q
        rw [K.point_middle wmem,K.point_tip j (A.mapsC j v hv),w,
          K.sphere _ (mem_sphere_zero_iff_norm.mp (refMiddleChart m i c.2).property),
          packMid_face_eq i (mem_closedBall_zero_iff.mpr cy.le)] at pt
        have umem : (refEndChart m i c.2 : V) ∈ closedBall (0:V) 1 :=
          sphere_subset_closedBall (refEndChart m i c.2).property
        have ji : j = i := by
          by_contra ne
          have flip : j = !i := by
            revert ne
            cases i <;> cases j <;> simp
          rw [flip] at pt
          exact refEndPack_ne_not i umem (A.mapsC _ v hv) pt
        rw [ji] at pt occ ⊢
        have val := refEndPack_injOn i umem (A.mapsC i v hv) pt
        refine (re cz.le ?_ occ).symm
        rw [cz,zero_div,outerCollar_zero]
        exact val.symm
    · have neg : c.1 < 0 := not_le.mp c0
      have τ1 : c.1/(c.1-1) < 1 := by
        rw [div_lt_one_of_neg (by linarith)]
        linarith
      have τ0 : 0 < c.1/(c.1-1) := div_pos_of_neg_of_neg neg (by linarith)
      have cs : calSeam m i c = Attachment.tip (refMiddle m) (refEnd m) i
          (outerCollar (backChart m) (c.1/(c.1-1),c.2)) := by
        simp only [calSeam,c0,↓reduceIte]
      have lt : ‖outerCollar (backChart m) (c.1/(c.1-1),c.2)‖ < 1 := by
        have n := norm_outerCollar (backChart m) (p:=(c.1/(c.1-1),c.2)) τ1.le
        rw [n]
        change 1-c.1/(c.1-1) < 1
        linarith
      cases i' with
      | none =>
        change calSeam m i c = A.homeomorph (Attachment.middle f h v) at Q
        rw [cs,A.homeomorph_middle hv] at Q
        exact absurd Q (Attachment.tip_ne_middle_of_norm_lt lt)
      | some j =>
        change calSeam m i c = A.homeomorph (Attachment.tip f h j v) at Q
        change Attachment.tip f h j v ∈ Attachment.punctured f h X at occ
        rw [cs,A.homeomorph_tip j hv] at Q
        obtain ⟨ij,val⟩ := Attachment.tip_eq_of_norm_lt (A.mapsC j v hv) lt Q
        rw [← ij] at occ val ⊢
        exact (re neg.le val.symm occ).symm
  unfold CommonExtension
  rw [base]
  refine ⟨κ ∘ g.symm,_,pull,?_,?_,fun i' v hv occ hP => key _ _ rfl hP i' v hv occ rfl⟩
  · exact ContDiffAt.comp (g (0,y₀)) (by rw [back]; exact smooth) sginv
  · have dκ : HasFDerivAt κ (fderiv ℝ κ (0,y₀)) (g.symm (g (0,y₀))) := by
      rw [back]
      exact (smooth.differentiableAt (by simp)).hasFDerivAt
    have dg := (sginv.differentiableAt (by simp)).hasFDerivAt
    refine ⟨_,dκ.comp _ dg,?_⟩
    rw [ContinuousLinearMap.coe_comp]
    refine regular.comp (injective_fderiv_of_leftInverse (θ:=g) (sginv.differentiableAt (by simp))
      (by rw [back]; exact sg.differentiableAt (by simp)) ?_)
    filter_upwards [g.open_target.mem_nhds tgt] with p hp using g.right_inv hp

end Criterion

/-! ### Material points from the adjusted matching -/

variable {F H : Bool → Ambient m → RoundBall.Boundary (m+1)}
  (M : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
    (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m))

/-- A point which the adjusted middle map sends to radius `exp (s - 1)` over
the reference parameter `y` is the point of the middle disk at radius `s`
over the material parameter of `y`. -/
theorem middle_of_adjusted {ε δ : ℝ} (N : M.Normalized ε δ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (i : Bool) {y : Ambient m} (hy : ‖y‖ ≤ 1+ε) {s : ℝ} (s0 : 0 ≤ s)
    (sδ : 1-δ ≤ s) (large : b ≤ s^2) {v : V}
    (eq : expCollar a b (M.A v) = Real.exp (s-1) • (refMiddleChart m i y : V)) :
    v = s • (F i ((M.O i).symm y) : V) := by
  have x : (M.O i).symm y ∈ closedBall (0:Ambient m) (1+ε) := by
    rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
    exact hy
  have r := (N.radial i _ x s sδ).1
  rw [LinearIsometryEquiv.apply_symm_apply] at r
  have unit : ‖(refMiddleChart m i y : V)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (refMiddleChart m i y).property
  have e2 := expCollar_collar ha hab unit s0 large
  rw [← r,← eq] at e2
  exact (M.A.injective (expCollar_injective ha hab e2)).symm

/-- The same for an end. -/
theorem end_of_adjusted {ε δ : ℝ} (N : M.Normalized ε δ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (i : Bool) {y : Ambient m} (hy : ‖y‖ ≤ 1+ε) {s : ℝ} (s0 : 0 ≤ s)
    (sδ : 1-δ ≤ s) (large : b ≤ s^2) {v : V}
    (eq : expCollar a b (M.C i v) = Real.exp (s-1) • (refEndChart m i y : V)) :
    v = s • (H i ((M.O i).symm y) : V) := by
  have x : (M.O i).symm y ∈ closedBall (0:Ambient m) (1+ε) := by
    rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
    exact hy
  have r := (N.radial i _ x s sδ).2
  rw [LinearIsometryEquiv.apply_symm_apply] at r
  have unit : ‖(refEndChart m i y : V)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (refEndChart m i y).property
  have e2 := expCollar_collar ha hab unit s0 large
  rw [← r,← eq] at e2
  exact ((M.C i).injective (expCollar_injective ha hab e2)).symm

/-! ### The common extension from a shared collar -/

section Shared

/-- **The common extension at a face-interior point.** The matching is
collar-normalized, and the middle and end parametrizations in their affine
collars are the two halves `0 ≤ t` and `t ≤ 0` of one smooth map `Γ` with
injective derivative at `(0,x₀)`. Then the matching adjusted by the
exponential gauge and by the near correction admits a common extension at
the face point over `x₀`. The end condition is needed only on the occupied
part of the end. -/
theorem commonExtension_of_shared_collar (K : NearCorrection m) {ε δ : ℝ}
    (N : M.Normalized ε δ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (X : Bool → SmoothDiskEmbedding (m+1)) (raw : Option Bool → V → V) (i : Bool)
    {x₀ : Ambient m} (hx : ‖x₀‖ < 1) (Γ : ℝ × Ambient m → V)
    (smooth : ContDiffAt ℝ ∞ Γ (0,x₀)) (regular : Injective (fderiv ℝ Γ (0,x₀)))
    (collar : ∀ᶠ p in 𝓝 ((0,x₀) : ℝ × Ambient m),
      (0 ≤ p.1 → raw none (outerCollar (F i) p) = Γ p) ∧
      (p.1 ≤ 0 →
        Attachment.tip (fun i (x : RoundBall.Source m) => F i x.val)
          (fun i (x : RoundBall.Source m) => H i x.val) i (outerCollar (H i) (-p.1,p.2)) ∈
            Attachment.punctured (fun i (x : RoundBall.Source m) => F i x.val)
              (fun i (x : RoundBall.Source m) => H i x.val) X →
        raw (some i) (outerCollar (H i) (-p.1,p.2)) = Γ p)) :
    CommonExtension (K.correctMatch (radialAdjust a b ha hab hb.le M)) X raw
      (Attachment.middle (fun i (x : RoundBall.Source m) => F i x.val)
        (fun i (x : RoundBall.Source m) => H i x.val) (F i x₀ : V)) := by
  have hy : ‖M.O i x₀‖ < 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hx
  have hv : (F i x₀ : V) ∈ closedBall (0:V) 1 := sphere_subset_closedBall (F i x₀).property
  have x₀ε : x₀ ∈ closedBall (0:Ambient m) (1+ε) :=
    mem_closedBall_zero_iff.mpr (by linarith [N.ε_pos])
  have Aval : expCollar a b (M.A (F i x₀ : V)) = (refMiddleChart m i (M.O i x₀) : V) := by
    have r := (N.radial i x₀ x₀ε 1 (by linarith [N.δ_pos])).1
    rw [one_smul,one_smul] at r
    rw [r]
    exact expCollar_of_unit ha hab hb.le
      (mem_sphere_zero_iff_norm.mp (refMiddleChart m i _).property)
  have hq : (radialAdjust a b ha hab hb.le M).homeomorph
      (Attachment.middle (fun i (x : RoundBall.Source m) => F i x.val)
        (fun i (x : RoundBall.Source m) => H i x.val) (F i x₀ : V)) =
      calSeam m i (0,M.O i x₀) := by
    rw [BallMatch.homeomorph_middle _ hv,calSeam_middle i le_rfl,outerCollar_zero]
    exact congrArg _ Aval
  have sd := seamDepth_face (M.O i) x₀
  have one : ((0:ℝ),M.O i x₀).1 < 1 := zero_lt_one
  have sψ := contDiffAt_seamDepth (M.O i) one
  refine commonExtension_of_seam_readings K _ X raw i hy hq (Γ ∘ seamDepth (M.O i)) ?_ ?_ ?_
  · exact ContDiffAt.comp _ (by rw [sd]; exact smooth) sψ
  · have dΓ : DifferentiableAt ℝ Γ (seamDepth (M.O i) (0,M.O i x₀)) := by
      rw [sd]
      exact smooth.differentiableAt (by simp)
    rw [fderiv_comp _ dΓ (sψ.differentiableAt (by simp)),ContinuousLinearMap.coe_comp,sd]
    refine regular.comp (injective_fderiv_of_leftInverse (θ:=seamLevel (M.O i))
      (sψ.differentiableAt (by simp))
      ((contDiff_seamLevel (M.O i)).differentiable (by simp) _) ?_)
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds one] with c hc
      using seamLevel_seamDepth (M.O i) hc
  · have ηpos : 0 < min δ ((1-b)/2) := lt_min N.δ_pos (by linarith)
    have ηδ : min δ ((1-b)/2) ≤ δ := min_le_left _ _
    have ηb : min δ ((1-b)/2) ≤ (1-b)/2 := min_le_right _ _
    have l0 : Real.log (1-((0:ℝ),M.O i x₀).1) = 0 := by simp
    have cl : ContinuousAt (fun c : ℝ × Ambient m => Real.log (1-c.1)) (0,M.O i x₀) :=
      (continuousAt_const.sub continuousAt_fst).log (by
        change (1:ℝ)-0 ≠ 0
        norm_num)
    have logs : ∀ᶠ c in 𝓝 ((0,M.O i x₀) : ℝ × Ambient m),
        Real.log (1-c.1) ∈ Ioo (-min δ ((1-b)/2)) (min δ ((1-b)/2)) :=
      cl.eventually (Ioo_mem_nhds
        (show -min δ ((1-b)/2) < Real.log (1-((0:ℝ),M.O i x₀).1) by rw [l0]; linarith)
        (show Real.log (1-((0:ℝ),M.O i x₀).1) < min δ ((1-b)/2) by rw [l0]; linarith))
    have small : ∀ᶠ c in 𝓝 ((0,M.O i x₀) : ℝ × Ambient m), c.1 < 1 ∧ ‖c.2‖ < 1 :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds ⟨show (0:ℝ) < 1 from zero_lt_one,hy⟩
    have col : ∀ᶠ c in 𝓝 ((0,M.O i x₀) : ℝ × Ambient m),
        (0 ≤ (seamDepth (M.O i) c).1 →
          raw none (outerCollar (F i) (seamDepth (M.O i) c)) = Γ (seamDepth (M.O i) c)) ∧
        ((seamDepth (M.O i) c).1 ≤ 0 →
          Attachment.tip (fun i (x : RoundBall.Source m) => F i x.val)
            (fun i (x : RoundBall.Source m) => H i x.val) i
            (outerCollar (H i) (-(seamDepth (M.O i) c).1,(seamDepth (M.O i) c).2)) ∈
              Attachment.punctured (fun i (x : RoundBall.Source m) => F i x.val)
                (fun i (x : RoundBall.Source m) => H i x.val) X →
          raw (some i) (outerCollar (H i) (-(seamDepth (M.O i) c).1,(seamDepth (M.O i) c).2)) =
            Γ (seamDepth (M.O i) c)) :=
      sψ.continuousAt.eventually (by rw [sd]; exact collar)
    filter_upwards [logs,small,col] with c hl hs hc v _
    obtain ⟨c1,cy⟩ := hs
    have pos : 0 < 1-c.1 := by linarith
    have yε : ‖c.2‖ ≤ 1+ε := by linarith [N.ε_pos]
    have depth : seamDepth (M.O i) c = (-Real.log (1-c.1),(M.O i).symm c.2) := rfl
    constructor
    · intro c0 eq
      change expCollar a b (M.A v) = (1-c.1) • (refMiddleChart m i c.2 : V) at eq
      have lneg : Real.log (1-c.1) ≤ 0 := Real.log_nonpos pos.le (by linarith)
      have ex : Real.exp (1+Real.log (1-c.1)-1) = 1-c.1 := by
        rw [add_sub_cancel_left,Real.exp_log pos]
      rw [← ex] at eq
      have vv := middle_of_adjusted M N ha hab i yε (s:=1+Real.log (1-c.1))
        (by linarith [hl.1]) (by linarith [hl.1]) (by nlinarith [hl.1]) eq
      have form : outerCollar (F i) (seamDepth (M.O i) c) = v := by
        rw [vv,depth]
        change (1- -Real.log (1-c.1)) • (F i ((M.O i).symm c.2) : V) = _
        rw [sub_neg_eq_add]
      rw [← form]
      exact hc.1 (by rw [depth]; change 0 ≤ -Real.log (1-c.1); linarith)
    · intro c0 eq occ
      change expCollar a b (M.C i v) = (1-c.1/(c.1-1)) • (backChart m c.2 : V) at eq
      have lpos : 0 ≤ Real.log (1-c.1) := Real.log_nonneg (by linarith)
      have ex : Real.exp (1-Real.log (1-c.1)-1) = 1-c.1/(c.1-1) := by
        have ne1 : c.1-1 ≠ 0 := by linarith
        have ne2 : 1-c.1 ≠ 0 := pos.ne'
        rw [sub_sub_cancel_left,Real.exp_neg,Real.exp_log pos]
        field_simp
        ring
      rw [← ex] at eq
      have vv := end_of_adjusted M N ha hab i yε (s:=1-Real.log (1-c.1))
        (by linarith [hl.2]) (by linarith [hl.2]) (by nlinarith [hl.2]) eq
      have form : outerCollar (H i) (-(seamDepth (M.O i) c).1,(seamDepth (M.O i) c).2) = v := by
        rw [vv,depth]
        change (1- - -Real.log (1-c.1)) • (H i ((M.O i).symm c.2) : V) = _
        rw [neg_neg]
      rw [← form] at occ ⊢
      exact hc.2 (by rw [depth]; change -Real.log (1-c.1) ≤ 0; linarith) occ

/-- The holes of the ends are kept by the adjusted matching when their
images lie in the core of the radial change. -/
theorem adjusted_holes (K : NearCorrection m) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) (X Y : Bool → SmoothDiskEmbedding (m+1))
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image)
    (core : ∀ i, ∀ w ∈ (Y i).image, ‖w‖^2 ≤ a) (i : Bool) :
    (K.correctMatch (radialAdjust a b ha hab hb M)).C i '' (X i).image = (Y i).image := by
  rw [← holes i]
  exact radialAdjust_image ha hab hb M i fun v hv => core i _ ((holes i).subset ⟨v,hv,rfl⟩)

/-- A core containing the placed holes exists when they lie in the open
ball. -/
theorem exists_core (Y : Bool → SmoothDiskEmbedding (m+1))
    (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ i, ∀ w ∈ (Y i).image, ‖w‖^2 ≤ a := by
  have each (i : Bool) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w ∈ (Y i).image, ‖w‖ ≤ r := by
    by_cases ne : (Y i).image.Nonempty
    · obtain ⟨w₀,hw₀,top⟩ := (Y i).isCompact_image.exists_isMaxOn ne continuous_norm.continuousOn
      have lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (insideY i hw₀)
      refine ⟨(‖w₀‖+1)/2,by linarith [norm_nonneg w₀],by linarith,fun w hw => ?_⟩
      have := top hw
      change ‖w‖ ≤ ‖w₀‖ at this
      linarith
    · exact ⟨1/2,by norm_num,by norm_num,fun w hw => absurd ⟨w,hw⟩ ne⟩
  obtain ⟨r₀,p₀,l₀,b₀⟩ := each false
  obtain ⟨r₁,p₁,l₁,b₁⟩ := each true
  have rpos : 0 < max r₀ r₁ := lt_max_of_lt_left p₀
  have rlt : max r₀ r₁ < 1 := max_lt l₀ l₁
  refine ⟨(max r₀ r₁)^2,((max r₀ r₁)^2+1)/2,by positivity,by nlinarith,by nlinarith,?_⟩
  intro i w hw
  have le : ‖w‖ ≤ max r₀ r₁ := by
    cases i
    · exact (b₀ w hw).trans (le_max_left _ _)
    · exact (b₁ w hw).trans (le_max_right _ _)
  exact pow_le_pow_left₀ (norm_nonneg w) le 2

/-! ### The statement for material pieces -/

/-- **The common extension for a material piece presentation.** The collar
conditions are tested on the handle and on the annulus of the end through
the given immersion: the handle point at affine depth `t` over `x` is sent
to `Γ (t,x)`, and the annulus point with end coordinate at affine depth `t`
over `x` is sent to `Γ (-t,x)`. -/
theorem commonExtension_of_piece_collar {W B : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m+1)) W] [TopologicalSpace B]
    [ChartedSpace (Ambient ((m+1)-1)) B] (K : NearCorrection m) {ε δ : ℝ}
    (N : M.Normalized ε δ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {X : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (P : PiecePresentation (fun i (x : RoundBall.Source m) => F i x.val)
      (fun i (x : RoundBall.Source m) => H i x.val) X W)
    (g : ImmersedRegion (m+1) W B) (raw : Option Bool → V → V)
    (middle : ∀ z : RoundBall.Source (m+1), raw none z.val = g.map (P.mid z))
    (ends : ∀ i x, x ∈ P.ann i → raw (some i) (P.coord i x) = g.map x)
    (i : Bool) {x₀ : Ambient m} (hx : ‖x₀‖ < 1) (Γ : ℝ × Ambient m → V)
    (smooth : ContDiffAt ℝ ∞ Γ (0,x₀)) (regular : Injective (fderiv ℝ Γ (0,x₀)))
    (collar : ∀ᶠ p in 𝓝 ((0,x₀) : ℝ × Ambient m),
      (∀ z : RoundBall.Source (m+1), 0 ≤ p.1 → z.val = outerCollar (F i) p →
        g.map (P.mid z) = Γ p) ∧
      (∀ x ∈ P.ann i, p.1 ≤ 0 → P.coord i x = outerCollar (H i) (-p.1,p.2) →
        g.map x = Γ p)) :
    CommonExtension (K.correctMatch (radialAdjust a b ha hab hb.le M)) X raw
      (P.point (P.mid ⟨(F i x₀ : V),sphere_subset_closedBall (F i x₀).property⟩)) := by
  rw [P.point_mid]
  apply commonExtension_of_shared_collar M K N ha hab hb X raw i hx Γ smooth regular
  have window : ∀ᶠ p in 𝓝 ((0,x₀) : ℝ × Ambient m), -1 < p.1 ∧ p.1 < 1 :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨show (-1:ℝ) < 0 by norm_num,show (0:ℝ) < 1 from zero_lt_one⟩
  filter_upwards [collar,window] with p hp hw
  constructor
  · intro p0
    have mem := outerCollar_mem_closedBall (F i) p0 hw.2.le
    exact (middle ⟨_,mem⟩).trans (hp.1 ⟨_,mem⟩ p0 rfl)
  · intro p0 occ
    have mem : outerCollar (H i) (-p.1,p.2) ∈ closedBall (0:V) 1 :=
      outerCollar_mem_closedBall (H i) (q:=(-p.1,p.2)) (by change 0 ≤ -p.1; linarith)
        (by change -p.1 ≤ 1; linarith [hw.1])
    have out := (Attachment.tip_mem_punctured_iff inside mem).mp occ
    have vr : outerCollar (H i) (-p.1,p.2) ∈ P.coord i '' P.ann i := by
      rw [P.image_coord i]
      exact ⟨mem,out⟩
    obtain ⟨x,hxa,ex⟩ := vr
    rw [← ex]
    exact (ends i x hxa).trans (hp.2 x hxa p0 ex)

end Shared

end InteriorCollar
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.commonExtension_of_seam_readings,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.middle_of_adjusted,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.end_of_adjusted,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.commonExtension_of_shared_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.adjusted_holes,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.exists_core,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.commonExtension_of_piece_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
