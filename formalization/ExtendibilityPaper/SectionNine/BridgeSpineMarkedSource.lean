import ExtendibilityPaper.SectionNine.BridgeSpineAngularMark
import ExtendibilityPaper.SectionNine.BridgeSpineMarkPlacement
import ExtendibilityPaper.SectionNine.BridgeSpineCompression
import ExtendibilityPaper.SectionNine.BridgeFrameSheetMatch

/-! Realization of a change of marking of one labeled boundary sphere.
The given sphere diffeomorphism fixes a neighborhood of the direction of
the other hole. It need not come equipped with an isotopy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private def radialEquiv (φ : SphereMark d) : Ambient d ≃ Ambient d where
  toFun := radialMark φ
  invFun := radialMark φ.symm
  left_inv := radialMark_inverse φ
  right_inv := radialMark_inverse φ.symm

/-- A regular reparametrization of the round source with a specified
action on one marked sphere and the identity on the opposite hole. -/
def ExtendsRoundMark (u v : Ambient d) (r : ℝ) (φ : SphereMark d) : Prop :=
    ∃ e : Ambient d ≃ Ambient d, e '' roundSource u v r=roundSource u v r ∧
      (∀ x∈roundSource u v r, ContDiffAt ℝ ∞ e x ∧ Injective (fderiv ℝ e x)) ∧
      (∀ n : RoundBall.Boundary d, e (u+r • n.val)=u+r • (φ n : Ambient d)) ∧
      (∀ x∈closedBall v r, e x=x)

theorem realize_corrected_round_mark (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (φ : SphereMark d) (T : Ambient d ≃ Ambient d)
    (fixed : ⇑T =ᶠ[𝓝 v] id)
    (inner : ∀ x, ‖T x‖<r ↔ ‖x‖<r) (outerBall : ∀ x, ‖T x‖≤3 ↔ ‖x‖≤3)
    (action : ∀ n : RoundBall.Boundary d, T (r • n.val)=r • (φ n : Ambient d))
    (smooth : ∀ x ≠ 0, ContDiffAt ℝ ∞ T x) (regular : ∀ x ≠ 0, Injective (fderiv ℝ T x)) :
    ExtendsRoundMark u v r φ := by
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp fixed
  let scale := min 1 (b / (2*r))
  have hs : 0<scale := lt_min zero_lt_one (div_pos hb (by positivity))
  have small : scale*r<b := by
    have bound : scale*(2*r)≤b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith [mul_pos hs hr]
  obtain ⟨A,first,last,outer⟩ := center_and_shrink_holes u v hu hv sep hl hs (min_le_left _ _)
  let e := (A.toEquiv.trans T).trans A.toEquiv.symm
  have eval (x) : A (e x)=T (A x) := A.apply_symm_apply _
  have pin (x) (hx : x∈closedBall v r) : e x=x := by
    apply A.injective
    change A (e x)=A x
    rw [eval]
    apply sub
    rw [mem_ball,last x hx,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (show ‖x-v‖≤r from hx) hs.le).trans_lt small
  have ball_at (x) : x∈ball u r ↔ ‖A x‖<r := by
    constructor
    · intro hx; rw [first x (ball_subset_closedBall hx)]; exact hx
    · intro h
      have near : A x+u∈ball u r := by simpa [mem_ball,dist_eq_norm] using h
      have eq := first _ (ball_subset_closedBall near)
      have same : A x+u=x := A.injective (by simpa using eq)
      rwa [same] at near
  have shell (x) : x∈closedBall 0 3 ↔ A x∈closedBall 0 3 := by
    calc
      _ ↔ A x∈ A '' closedBall 0 3 := (show Injective (fun z => A z) from A.injective).mem_set_image.symm
      _ ↔ _ := by rw [outer]
  have stable (x) : e x∈roundSource u v r ↔ x∈roundSource u v r := by
    have one : e x∈ball u r ↔ x∈ball u r := by rw [ball_at,ball_at,eval,inner]
    have two : e x∈ball v r ↔ x∈ball v r := by
      constructor
      · intro h
        have eq := e.injective (pin (e x) (ball_subset_closedBall h))
        rwa [← eq]
      · intro h; rwa [pin x (ball_subset_closedBall h)]
    have out : e x∈closedBall 0 3 ↔ x∈closedBall 0 3 := by
      calc
        _ ↔ A (e x) ∈ closedBall 0 3 := shell _
        _ ↔ A x ∈ closedBall 0 3 := by simp only [mem_closedBall_zero_iff,eval,outerBall]
        _ ↔ _ := (shell _).symm
    exact and_congr out (not_congr (or_congr one two))
  refine ⟨e,Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact (stable x).mpr hx)
    (fun x hx => ⟨e.symm x,(stable _).mp (by simpa using hx),e.apply_symm_apply _⟩),?_,?_,pin⟩
  · intro x hx
    have nz' : A x≠0 := by
      intro h
      exact hx.2 (Or.inl ((ball_at _).mpr (by simpa [h] using hr)))
    have sm := smooth _ nz'
    have sA := contMDiff_iff_contDiff.mp A.contMDiff
    have sI := contMDiff_iff_contDiff.mp A.symm.contMDiff
    change ContDiffAt ℝ ∞ (A.symm ∘ T ∘ A) x ∧ _
    refine ⟨sI.contDiffAt.comp x (sm.comp x sA.contDiffAt),?_⟩
    change Injective (fderiv ℝ (A.symm ∘ T ∘ A) x)
    rw [fderiv_comp x (sI.differentiable (by simp) _) ((sm.comp x sA.contDiffAt).differentiableAt (by simp)),
      fderiv_comp x (sm.differentiableAt (by simp)) (sA.differentiable (by simp) _)]
    have reg (D : Ambient d ≃ₘ[ℝ] Ambient d) (y) : Injective (fderiv ℝ D y) := by
      have h : (D.mfderivToContinuousLinearEquiv (by simp) y).toContinuousLinearMap=fderiv ℝ D y := by
        change mfderiv (𝓡 d) (𝓡 d) D y=_
        rw [mfderiv_eq_fderiv]; rfl
      exact h ▸ (D.mfderivToContinuousLinearEquiv (by simp) y).injective
    exact (reg A.symm _).comp ((regular _ nz').comp (reg A _))
  · intro n
    have near (m : RoundBall.Boundary d) : u+r • m.val∈closedBall u r := by
      simp [mem_closedBall,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp m.property]
    apply A.injective
    change A (e (u+r • n.val))=A (u+r • (φ n : Ambient d))
    rw [eval,first _ (near n),first _ (near (φ n)),add_sub_cancel_left,add_sub_cancel_left,action]


theorem realize_round_mark (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (φ : SphereMark d) (cap : ⇑φ =ᶠ[𝓝 (unitDirection v)] id) :
    ExtendsRoundMark u v r φ := by
  have nv := mark_center_distance u v hu hv sep
  have nz : v≠0 := norm_pos_iff.mp (by rw [nv]; norm_num)
  have fixed : radialMark φ =ᶠ[𝓝 v] id := by
    filter_upwards [(smooth_unitDirection nz).continuousAt.tendsto.eventually cap] with x hx
    change φ (unitDirection x)=unitDirection x at hx
    simpa only [radialMark,hx,id_eq] using radial_unitDirection x
  exact realize_corrected_round_mark u v hu hv sep hr hl φ (radialEquiv φ) fixed
    (fun x => by change ‖radialMark φ x‖<r ↔ _; rw [norm_radialMark])
    (fun x => by change ‖radialMark φ x‖≤3 ↔ _; rw [norm_radialMark])
    (fun n => radialMark_on_sphere φ n hr) (fun _ hx => smooth_radialMark φ hx)
    (fun _ hx => regular_radialMark φ hx)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

/-- Lift a regular reparametrization of the image to the material manifold. -/
private theorem material_mark (j : ImmersedRegion d M N) (ij : Injective j.map)
    (e : Ambient d ≃ Ambient d) (im : e '' range j.map=range j.map)
    (reg : ∀ y∈range j.map, ContDiffAt ℝ ∞ e y ∧ Injective (fderiv ℝ e y)) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M ∞, ∀ x, j.map (E x)=e (j.map x) := by
  let k : ImmersedRegion d M N := {
    boundary := j.boundary
    map := ⟨e ∘ j.map,fun x => (reg _ (mem_range_self x)).1.contMDiffAt.comp _ j.map.contMDiff.contMDiffAt⟩
    differential_injective := fun x => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (e ∘ j.map) x)
      rw [mfderiv_comp x ((reg _ (mem_range_self x)).1.contMDiffAt.mdifferentiableAt (by simp))
        (j.map.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
      exact (reg _ (mem_range_self x)).2.comp (j.differential_injective x) }
  have ik : Injective k.map := e.injective.comp ij
  have eq : range k.map=range j.map := by change range (e ∘ j.map)=_; rwa [range_comp]
  obtain ⟨E,aligned,_⟩ := BridgeFrame.diffeomorph_of_matching_sheets k j
    (fun _ : Unit => univ) (fun _ => univ) (fun _ => isClosed_univ) (fun _ => isClosed_univ)
    (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ik.injOn) (fun _ => ij.injOn)
    (fun _ _ => by simpa using eq)
  exact ⟨E,aligned⟩

/-- Prescribe the two marked sphere maps independently, working componentwise
on a round source. Each map fixes a germ facing the other hole. -/
theorem material_marks_of_extensions (j : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) 
    {r : ℝ} (hr : 0<r) (model : range j.map=roundSource u v r)
    (φ ψ : SphereMark d) (left : ExtendsRoundMark u v r φ) (right : ExtendsRoundMark v u r ψ) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M ∞,
      (∀ x (n : RoundBall.Boundary d), j.map x=u+r • n.val → j.map (E x)=u+r • (φ n : Ambient d)) ∧
      (∀ x (n : RoundBall.Boundary d), j.map x=v+r • n.val → j.map (E x)=v+r • (ψ n : Ambient d)) := by
  obtain ⟨f,im,reg,first,fixv⟩ := left
  obtain ⟨g,im',reg',last,fixu⟩ := right
  have flip : roundSource v u r=roundSource u v r := by simp only [roundSource,union_comm]
  rw [flip] at im' reg'
  rw [←model] at im im' reg reg'
  obtain ⟨E,hE⟩ := material_mark j ij f im reg
  obtain ⟨G,hG⟩ := material_mark j ij g im' reg'
  have onBall (w : Ambient d) (n : RoundBall.Boundary d) : w+r • n.val∈closedBall w r := by
    simp [mem_closedBall,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp n.property]
  refine ⟨E.trans G,?_,?_⟩
  · intro x n hx
    change j.map (G (E x))=_
    rw [hG,hE,hx,first,fixu _ (onBall _ _)]
  · intro x n hx
    change j.map (G (E x))=_
    rw [hG,hE,hx,fixv _ (onBall _ _),last]


theorem realize_two_material_marks (j : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (φ ψ : SphereMark d) (cφ : ⇑φ =ᶠ[𝓝 (unitDirection v)] id) (cψ : ⇑ψ =ᶠ[𝓝 (unitDirection u)] id) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M ∞,
      (∀ x (n : RoundBall.Boundary d), j.map x=u+r • n.val → j.map (E x)=u+r • (φ n : Ambient d)) ∧
      (∀ x (n : RoundBall.Boundary d), j.map x=v+r • n.val → j.map (E x)=v+r • (ψ n : Ambient d)) :=
  material_marks_of_extensions j ij u v hr model φ ψ (realize_round_mark u v hu hv sep hr hl φ cφ)
    (realize_round_mark v u hv hu (by rwa [dist_comm]) hr hl ψ cψ)

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M'] [T2Space M']

/-- Identify separate material sources with their prescribed markings. The
two round charts give coordinates only; the markings may differ between them. -/
theorem identify_two_marked_sources (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) (model' : range k.map=roundSource u v r)
    (φ ψ : SphereMark d) (cφ : ⇑φ =ᶠ[𝓝 (unitDirection v)] id) (cψ : ⇑ψ =ᶠ[𝓝 (unitDirection u)] id) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞,
      (∀ x (n : RoundBall.Boundary d), j.map x=u+r • n.val → k.map (E x)=u+r • (φ n : Ambient d)) ∧
      (∀ x (n : RoundBall.Boundary d), j.map x=v+r • n.val → k.map (E x)=v+r • (ψ n : Ambient d)) := by
  obtain ⟨G,first,last⟩ := realize_two_material_marks j ij u v hu hv sep hr hl model φ ψ cφ cψ
  obtain ⟨J,coords,_⟩ := BridgeFrame.diffeomorph_of_matching_sheets j k (fun _ : Unit => univ)
    (fun _ => univ) (fun _ => isClosed_univ) (fun _ => isClosed_univ)
    (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ij.injOn) (fun _ => ik.injOn)
    (fun _ _ => by simpa using model.trans model'.symm)
  exact ⟨G.trans J,fun x n hx => (coords _).trans (first x n hx),fun x n hx => (coords _).trans (last x n hx)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
