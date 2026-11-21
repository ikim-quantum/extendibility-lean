import ExtendibilityPaper.SectionNine.BridgeSpineFilledFace
import ExtendibilityPaper.SectionNine.BridgeSpineFaceSide

/-! Identify two independently round-charted material bridges using the
images and occupied sides of their two outer spheres. Boundary markings
are constructed from the physical embeddings. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
  [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N]
  [ChartedSpace (Ambient (d-1)) N'] [Nonempty M] [Nonempty M']

def sphereTrace (f j : ImmersedRegion d M N) (u : Ambient d) (r : ℝ) (n : RoundBall.Boundary d) : Ambient d :=
  f.map (sphereLift j u r n)

private theorem smooth_sphere_lift (j : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) :
    ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ (fun n : RoundBall.Boundary d => sphereLift j u r n.val) := by
  have affine : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n : RoundBall.Boundary d => u+r • n.val) :=
    contMDiff_const.add ((contMDiff_const : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (fun _ : RoundBall.Boundary d => r)).smul (RoundBall.contMDiff_boundary_coe d))
  have phys : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (j.map ∘ fun n : RoundBall.Boundary d => sphereLift j u r n.val) :=
    affine.congr (sphere_chart_point j u v hu sep hr hl model)
  exact BridgeFrame.smooth_parameter_lift _ j
    ((j.map.contMDiff.continuous.isClosedEmbedding ij).isEmbedding.continuous_iff.mpr phys.continuous) phys

private theorem smooth_matching_map (j f : ImmersedRegion d M N) (k g : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d) (hu : ‖u‖≤1)
    (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r) (e : RoundBall.Boundary d → RoundBall.Boundary d)
    (ct : Continuous e) (agree : ∀ n, sphereTrace f j u r n=sphereTrace g k u r (e n)) :
    ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ e := by
  let b (n : RoundBall.Boundary d) := sphereLift k u r (e n).val
  have sb := smooth_sphere_lift k ik u v hu sep hr hl model'
  have fs := f.map.contMDiff.comp (smooth_sphere_lift j ij u v hu sep hr hl model)
  have sg : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (g.map ∘ b) := fs.congr (fun n => (agree n).symm)
  have sk := k.map.contMDiff.comp (BridgeFrame.smooth_parameter_lift _ g (sb.continuous.comp ct) sg)
  have scaled : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n => r⁻¹ • (k.map (b n)-u)) :=
    (contMDiff_const : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (fun _ : RoundBall.Boundary d => r⁻¹)).smul (sk.sub contMDiff_const)
  have val : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n => (e n : Ambient d)) := by
    apply scaled.congr
    intro n
    rw [show k.map (b n)=u+r • (e n).val from sphere_chart_point k u v hu sep hr hl model' (e n),
      add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  exact val.codRestrict_sphere _

theorem exists_physical_mark (j f : ImmersedRegion d M N) (k g : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d) (hu : ‖u‖≤1)
    (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r) (left : Injective (sphereTrace f j u r))
    (right : Injective (sphereTrace g k u r)) (same : range (sphereTrace f j u r)=range (sphereTrace g k u r)) :
    ∃ φ : SphereMark d, ∀ n, sphereTrace f j u r n=sphereTrace g k u r (φ n) := by
  letI : Nonempty (RoundBall.Boundary d) := ⟨RoundBall.boundaryBasepoint d⟩
  let F := sphereTrace f j u r
  let G := sphereTrace g k u r
  let e (n) := invFun G (F n)
  let e' (n) := invFun F (G n)
  have ranges : range F=range G := same
  have h (n) : G (e n)=F n := invFun_eq (show F n∈range G from ranges ▸ mem_range_self n)
  have h' (n) : F (e' n)=G n := invFun_eq (show G n∈range F from ranges.symm ▸ mem_range_self n)
  have cF : Continuous F := (f.map.contMDiff.comp (smooth_sphere_lift j ij u v hu sep hr hl model)).continuous
  have cG : Continuous G := (g.map.contMDiff.comp (smooth_sphere_lift k ik u v hu sep hr hl model')).continuous
  have ct := (cG.isClosedEmbedding right).isEmbedding.continuous_iff.mpr
    (show Continuous (G ∘ e) from (funext h : G ∘ e=F) ▸ cF)
  have ct' := (cF.isClosedEmbedding left).isEmbedding.continuous_iff.mpr
    (show Continuous (F ∘ e') from (funext h' : F ∘ e'=G) ▸ cG)
  refine ⟨{
    toFun := e
    invFun := e'
    left_inv := fun n => left ((h' _).trans (h n))
    right_inv := fun n => right ((h _).trans (h' n))
    contMDiff_toFun := smooth_matching_map j f k g ij ik u v hu sep hr hl model model' e ct (fun n => (h n).symm)
    contMDiff_invFun := smooth_matching_map k g j f ik ij u v hu sep hr hl model' model e' ct' (fun n => (h' n).symm)
  },fun n => (h n).symm⟩

structure PlacedOuterFace (j f : ImmersedRegion d M N) (u : Ambient d) (r : ℝ) (D : SmoothDiskEmbedding d) : Prop where
  embedded : Injective (sphereTrace f j u r)
  frontier : range (sphereTrace f j u r)=frontier D.image
  inward : ∀ n : RoundBall.Boundary d, ∀ᶠ x in 𝓝 (sphereLift j u r n), f.map x∈D.image

private theorem physical_face_lift (j f : ImmersedRegion d M N) (k g : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (sep : 2≤dist u v) {r R : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r) (D : SmoothDiskEmbedding d) (tame : D.IsTameBoundary R)
    (left : PlacedOuterFace j f u r D) (right : PlacedOuterFace k g u r D) :
    ∃ φ : SphereMark d, (∀ n, sphereTrace f j u r n=sphereTrace g k u r (φ n)) ∧
      ∃ x y, j.map x∈sphere u r ∧ k.map y∈sphere u r ∧
        CoorientedFaceMatch (physicalFrame f j x) (physicalFrame g k y) (fderiv ℝ (radialMark φ) v) := by
  obtain ⟨φ,agree⟩ := exists_physical_mark j f k g ij ik u v hu sep hr hl model model'
    left.embedded right.embedded (left.frontier.trans right.frontier.symm)
  let n := unitDirection v
  have nv := mark_center_distance u v hu hv sep
  have en : n.val=v := by simpa [n,nv] using radial_unitDirection v
  have sphere (m : RoundBall.Boundary d) : u+r • m.val∈sphere u r := by
    simp [mem_sphere,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp m.property]
  refine ⟨φ,agree,sphereLift j u r n,sphereLift k u r (φ n),?_,?_,?_⟩
  · rw [sphere_chart_point j u v hu sep hr hl model]; exact sphere n
  · rw [sphere_chart_point k u v hu sep hr hl model']; exact sphere (φ n)
  · have m := match_of_filled_outer_face j f k g ij ik u v hu sep hr hl model model' φ n D tame agree
      (fun q => left.frontier ▸ mem_range_self (f:=sphereTrace f j u r) q) (left.inward n) (right.inward (φ n))
    exact (congrArg (fun z => CoorientedFaceMatch (physicalFrame f j (sphereLift j u r n))
      (physicalFrame g k (sphereLift k u r (φ n))) (fderiv ℝ (radialMark φ) z)) en).mp m

variable [T2Space M] [T2Space M']

/-- The two bridge charts may start with completely independent boundary
parametrizations. Their physical outer faces and inward sides determine
a single material diffeomorphism matching the physical maps pointwise. -/
theorem match_placed_bridge_faces (hd : 2≤d) (j f : ImmersedRegion d M N) (k g : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (sep : 2≤dist u v) {r R : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r) (D : Bool → SmoothDiskEmbedding d) (tame : ∀ i, (D i).IsTameBoundary R)
    (left : ∀ i : Bool, PlacedOuterFace j f (if i then v else u) r (D i))
    (right : ∀ i : Bool, PlacedOuterFace k g (if i then v else u) r (D i)) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, ∀ w∈({u,v} : Set (Ambient d)), ∀ x,
      (j.map x∈sphere w r ↔ k.map (E x)∈sphere w r) ∧ (j.map x∈sphere w r → g.map (E x)=f.map x) := by
  have flip : roundSource u v r=roundSource v u r := by simp only [roundSource,union_comm]
  obtain ⟨φ,first,x,x',hx,hx',near⟩ := physical_face_lift j f k g ij ik u v hu hv sep hr hl model model'
    (D false) (tame false) (left false) (right false)
  obtain ⟨ψ,last,y,y',hy,hy',far⟩ := physical_face_lift j f k g ij ik v u hv hu (by rwa [dist_comm])
    hr hl (model.trans flip) (model'.trans flip) (D true) (tame true) (left true) (right true)
  obtain ⟨E,mark,nmark⟩ := identify_cooriented_round_sources hd j f k g ij ik u v hu hv sep hr hl
    model model' φ ψ x y x' y' hx hy hx' hy' near far
  have hit (w : Ambient d) (Z : SphereMark d)
      (same : ∀ n, sphereTrace f j w r n=sphereTrace g k w r (Z n))
      (coords : ∀ x (n : RoundBall.Boundary d), j.map x=w+r • n.val → k.map (E x)=w+r • (Z n).val)
      (x : M) (hx : j.map x∈sphere w r) : k.map (E x)∈sphere w r ∧ g.map (E x)=f.map x := by
    let n := unitDirection (j.map x-w)
    have dist : ‖j.map x-w‖=r := hx
    have eq : j.map x=w+r • n.val := by rw [←dist,radial_unitDirection]; abel
    have e := coords x n eq
    refine ⟨by rw [e]; simp [mem_sphere,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp (Z n).property],?_⟩
    have a : sphereLift j w r n=x := by change invFun j.map (w+r • n.val)=x; rw [←eq]; exact leftInverse_invFun ij x
    have b : sphereLift k w r (Z n)=E x := by change invFun k.map (w+r • (Z n).val)=E x; rw [←e]; exact leftInverse_invFun ik (E x)
    have H := same n
    change f.map (sphereLift j w r n)=g.map (sphereLift k w r (Z n)) at H
    simpa only [a,b] using H.symm
  have both (w : Ambient d) (Z : SphereMark d)
      (same : ∀ n, sphereTrace f j w r n=sphereTrace g k w r (Z n))
      (coords : ∀ x (n : RoundBall.Boundary d), j.map x=w+r • n.val → k.map (E x)=w+r • (Z n).val)
      (onto : ∀ n : RoundBall.Boundary d, j.map (sphereLift j w r n)=w+r • n.val) (x : M) :
      (j.map x∈sphere w r ↔ k.map (E x)∈sphere w r) ∧ (j.map x∈sphere w r → g.map (E x)=f.map x) := by
    refine ⟨⟨fun hx => (hit w Z same coords x hx).1,?_⟩,fun hx => (hit w Z same coords x hx).2⟩
    intro hx
    let n := unitDirection (k.map (E x)-w)
    have eq : k.map (E x)=w+r • n.val := by rw [←(show ‖k.map (E x)-w‖=r from hx),radial_unitDirection]; abel
    let y := sphereLift j w r (Z.symm n).val
    have target := coords y (Z.symm n) (onto _)
    rw [Diffeomorph.apply_symm_apply,←eq] at target
    have source := E.injective (ik target)
    rw [←source,onto]
    simp [mem_sphere,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp (Z.symm n).property]
  refine ⟨E,?_⟩
  intro w hw
  rcases (show w=u ∨ w=v from hw) with hw|hw
  · subst w; exact both _ φ first mark (sphere_chart_point j u v hu sep hr hl model)
  · subst w; exact both _ ψ last nmark (sphere_chart_point j v u hv (by rwa [dist_comm]) hr hl (model.trans flip))
end ExtendibilityPaper.SectionNine.BridgeSpine
