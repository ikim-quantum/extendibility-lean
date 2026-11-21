import ExtendibilityPaper.SectionNine.BridgeCapRimExtension
import ExtendibilityPaper.SectionNine.BridgeCapOneSidedFace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The side of a disk beyond an attaching face.

An open smooth chart `c` carries the closed unit disk of its zero section
into the boundary of a smooth disk `G`. The transversal derivative of a
defining function of `G` along the zero section does not vanish at any
point of the closed face, the rim included, because the chart has full
rank and the function vanishes on the face. It is continuous, so its sign
is the same over the whole closed face. One point of the face which is
approached from the nonpositive side by points of the interior of `G`
therefore decides the side: every point with small positive first
coordinate over the closed face lies outside `G`. Nothing is assumed about
the chart away from the face, and no other sheet is involved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- A function with positive transversal derivative at a point of the
zero section increases along the transversal lines through all nearby
points of the zero section. -/
theorem transversal_increase {ψ : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (sψ : ContDiffOn ℝ ∞ ψ Ω)
    {x₀ : E} (h₀ : ((0,x₀) : P)∈Ω) (pos : 0<fderiv ℝ ψ (0,x₀) (1,0)) :
    ∃ δ>0, ∀ x, dist x x₀<δ → ∀ t : ℝ, |t|<δ →
      (0<t → ψ (0,x)<ψ (t,x)) ∧ (t<0 → ψ (t,x)<ψ (0,x)) := by
  have cont : ContinuousOn (fun p : P => fderiv ℝ ψ p (1,0)) Ω :=
    (sψ.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have openW : IsOpen (Ω ∩ (fun p : P => fderiv ℝ ψ p (1,0)) ⁻¹' Ioi 0) :=
    cont.isOpen_inter_preimage hΩ isOpen_Ioi
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp openW (0,x₀) ⟨h₀,pos⟩
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have inW (s : ℝ) (hs : |s|<δ) :
      ((s,x) : P)∈Ω ∩ (fun p : P => fderiv ℝ ψ p (1,0)) ⁻¹' Ioi 0 := by
    apply sub
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hs) hx
  let k (s : ℝ) := ψ (s,x)
  have der (s : ℝ) (hs : |s|<δ) : HasDerivAt k (fderiv ℝ ψ (s,x) (1,0)) s := by
    have dψ : DifferentiableAt ℝ ψ (s,x) :=
      (sψ.contDiffAt (hΩ.mem_nhds (inW s hs).1)).differentiableAt (by simp)
    have ray : HasDerivAt (fun t : ℝ => ((t,x) : P)) ((1,0) : P) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const _ _)
    exact dψ.hasFDerivAt.comp_hasDerivAt s ray
  have mono : StrictMonoOn k (Ioo (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs => (der s (abs_lt.mpr hs)).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Ioo] at hs
        rw [(der s (abs_lt.mpr hs)).deriv]
        exact (inW s (abs_lt.mpr hs)).2)
  intro t ht
  have tm : t∈Ioo (-δ) δ := abs_lt.mp ht
  have zm : (0:ℝ)∈Ioo (-δ) δ := ⟨by linarith,hδ⟩
  exact ⟨fun h => mono zm tm h,fun h => mono tm zm h⟩

/-- The side of the unit ball beyond a face on the unit sphere. Points on
the nonpositive side of the chart which accumulate at one point of the
closed face and lie in the closed ball force every point with small
positive first coordinate over the closed face out of the closed ball. -/
theorem ball_side (c : OpenPartialHomeomorph P V)
    (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (face : ∀ x∈closedBall (0:E) 1, ‖c (0,x)‖=1)
    {x₀ : E} (hx₀ : x₀∈closedBall (0:E) 1)
    (inside : ∃ᶠ p in 𝓝 ((0,x₀) : P), p.1<0 ∧ p.2∈closedBall (0:E) 1 ∧ ‖c p‖≤1) :
    ∀ x∈closedBall (0:E) 1, ∀ᶠ t in 𝓝[>] (0:ℝ), 1<‖c (t,x)‖ := by
  have onFace (x : E) (hx : x∈closedBall (0:E) 1) : ((0,x) : P)∈c.source := cover ⟨rfl,hx⟩
  let ψ (p : P) : ℝ := ‖c p‖^2-1
  have normSmooth : ContDiff ℝ ∞ (fun y : V => ‖y‖^2) := contDiff_norm_sq ℝ
  have sψ : ContDiffOn ℝ ∞ ψ c.source := (normSmooth.comp_contDiffOn sc).sub contDiffOn_const
  have zero (x : E) (hx : x∈closedBall (0:E) 1) : ψ (0,x)=0 := by
    change ‖c (0,x)‖^2-1=0
    rw [face x hx]
    norm_num
  have uniq : UniqueDiffOn ℝ (closedBall (0:E) 1) := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0,mem_ball_self zero_lt_one⟩)
  have diff (x : E) (hx : x∈closedBall (0:E) 1) : DifferentiableAt ℝ ψ (0,x) :=
    (sψ.contDiffAt (c.open_source.mem_nhds (onFace x hx))).differentiableAt (by simp)
  -- The derivative vanishes along the face.
  have tangent (x : E) (hx : x∈closedBall (0:E) 1) (v : E) : fderiv ℝ ψ (0,x) (0,v)=0 := by
    have der := (diff x hx).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) x)
    have hconst : HasFDerivWithinAt (ψ ∘ fun z : E => ((0,z) : P)) 0 (closedBall 0 1) x :=
      (hasFDerivWithinAt_const (𝕜:=ℝ) (0:ℝ) x (closedBall (0:E) 1)).congr zero (zero x hx)
    exact congrArg (fun M : E →L[ℝ] ℝ => M v)
      ((der.hasFDerivWithinAt.fderivWithin (uniq x hx)).symm.trans
        (hconst.fderivWithin (uniq x hx)))
  -- The derivative does not vanish, as the chart has full rank.
  have full (x : E) (hx : x∈closedBall (0:E) 1) : fderiv ℝ ψ (0,x)≠0 := by
    intro bad
    let p : P := (0,x)
    have hp : p∈c.source := onFace x hx
    have dc := (sc.contDiffAt (c.open_source.mem_nhds hp)).differentiableAt (by simp)
    have di := (sic.contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt
      (by simp)
    have sd := normSmooth.differentiable (by simp) (c p)
    let v := fderiv ℝ c.symm (c p) (c p)
    have near : c ∘ c.symm =ᶠ[𝓝 (c p)] id :=
      mem_of_superset (c.open_target.mem_nhds (c.map_source hp)) (fun _ hy => c.right_inv hy)
    have dc' := dc
    rw [←c.left_inv hp] at dc'
    have comp := dc'.hasFDerivAt.comp (c p) di.hasFDerivAt
    have undo := comp.unique ((hasFDerivAt_id (c p)).congr_of_eventuallyEq near)
    have sur : fderiv ℝ c p v=c p := by
      rw [c.left_inv hp] at undo
      exact congrArg (fun D : V →L[ℝ] V => D (c p)) undo
    change fderiv ℝ (fun p => ‖c p‖^2-1) p=0 at bad
    rw [fderiv_sub_const,show (fun y : P => ‖c y‖^2)=(fun y : V => ‖y‖^2) ∘ c from rfl,
      fderiv_comp _ sd dc,fderiv_norm_sq_apply] at bad
    have val := congrArg (fun D : P →L[ℝ] ℝ => D v) bad
    simp only [ContinuousLinearMap.comp_apply,smul_apply,
      sur,innerSL_apply_apply,real_inner_self_eq_norm_sq,zero_apply] at val
    have unit : ‖c p‖=1 := face x hx
    norm_num [unit] at val
  have slope (x : E) (hx : x∈closedBall (0:E) 1) : fderiv ℝ ψ (0,x) (1,0)≠0 := by
    intro h
    apply full x hx
    apply ContinuousLinearMap.ext
    intro q
    have split : q=q.1 • ((1,0) : P)+(0,q.2) := by ext <;> simp
    calc
      fderiv ℝ ψ (0,x) q=fderiv ℝ ψ (0,x) (q.1 • ((1,0) : P)+(0,q.2)) :=
        congrArg (fderiv ℝ ψ (0,x)) split
      _=0 := by rw [map_add,map_smul,h,tangent x hx,smul_zero,add_zero]
  have contSlope : ContinuousOn (fun x : E => fderiv ℝ ψ (0,x) (1,0)) (closedBall 0 1) := by
    have whole : ContinuousOn (fun p : P => fderiv ℝ ψ p (1,0)) c.source :=
      (sψ.continuousOn_fderiv_of_isOpen c.open_source (by simp)).clm_apply continuousOn_const
    exact whole.comp (continuous_const.prodMk continuous_id).continuousOn onFace
  -- The sign at the base point.
  have base : 0<fderiv ℝ ψ (0,x₀) (1,0) := by
    apply lt_of_le_of_ne _ (slope x₀ hx₀).symm
    by_contra neg
    have sneg : ContDiffOn ℝ ∞ (fun p => -ψ p) c.source := sψ.neg
    have dneg : 0<fderiv ℝ (fun p => -ψ p) (0,x₀) (1,0) := by
      rw [fderiv_fun_neg]
      change 0< -(fderiv ℝ ψ (0,x₀) (1,0))
      linarith [not_le.mp neg]
    obtain ⟨δ,hδ,grow⟩ := transversal_increase c.open_source sneg (onFace x₀ hx₀) dneg
    obtain ⟨p,⟨below,disk,le⟩,close⟩ := (inside.and_eventually (ball_mem_nhds _ hδ)).exists
    rw [Prod.dist_eq] at close
    have dt : |p.1|<δ := by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt close
    have dx : dist p.2 x₀<δ := (le_max_right _ _).trans_lt close
    have out := (grow p.2 dx p.1 dt).2 below
    change -(‖c (p.1,p.2)‖^2-1)< -ψ (0,p.2) at out
    rw [zero p.2 disk] at out
    have same : c (p.1,p.2)=c p := rfl
    rw [same] at out
    nlinarith [norm_nonneg (c p)]
  -- The sign is constant along the closed face.
  have positive (x : E) (hx : x∈closedBall (0:E) 1) : 0<fderiv ℝ ψ (0,x) (1,0) := by
    by_contra neg
    have mem : (0:ℝ)∈Icc (fderiv ℝ ψ (0,x) (1,0)) (fderiv ℝ ψ (0,x₀) (1,0)) :=
      ⟨not_lt.mp neg,base.le⟩
    obtain ⟨y,hy,eq⟩ := (convex_closedBall (0:E) 1).isPreconnected.intermediate_value hx hx₀
      contSlope mem
    exact slope y hy eq
  intro x hx
  obtain ⟨δ,hδ,grow⟩ := transversal_increase c.open_source sψ (onFace x hx) (positive x hx)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have up := (grow x (by rw [dist_self]; exact hδ) t (by rw [abs_of_pos ht.1]; exact ht.2)).1 ht.1
  rw [zero x hx] at up
  change 0<‖c (t,x)‖^2-1 at up
  by_contra le
  nlinarith [norm_nonneg (c (t,x)),not_lt.mp le]

/-- The side of a smooth disk beyond a face in its boundary. The chart
`c` sends the closed unit disk of its zero section into the frontier of
`G`. If points of the interior of `G` in the nonpositive part of the chart
over the closed disk accumulate at one point of the face, then every point
with small positive first coordinate over the closed face, the rim
included, lies outside `G`. -/
theorem disk_side [NeZero m] (G : SmoothDiskEmbedding (m+1)) (c : OpenPartialHomeomorph P V)
    (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (face : ∀ x∈closedBall (0:E) 1, c (0,x)∈frontier G.image)
    {x₀ : E} (hx₀ : x₀∈closedBall (0:E) 1)
    (inside : ∃ᶠ p in 𝓝 ((0,x₀) : P),
      p.1≤0 ∧ p.2∈closedBall (0:E) 1 ∧ c p∈interior G.image) :
    ∀ x∈closedBall (0:E) 1, ∀ᶠ t in 𝓝[>] (0:ℝ), c (t,x)∉G.image := by
  obtain ⟨u,inc,su,siu,eq⟩ := chart_of_disk_embedding G
  have img : G.image=u '' closedBall 0 1 := by
    rw [←G.ambientMap_image_closedBall]
    exact (eq.image_eq).symm
  have inImage {y : V} (hy : y∈G.image) : y∈u.target ∧ ‖u.symm y‖≤1 := by
    rw [img] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨u.map_source (inc hz),by rw [u.left_inv (inc hz)]; exact mem_closedBall_zero_iff.mp hz⟩
  have strict {y : V} (hy : y∈u.target) (lt : ‖u.symm y‖<1) : y∈interior G.image := by
    have op : IsOpen (u '' ball 0 1) :=
      u.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans inc)
    have sub : u '' ball 0 1 ⊆ G.image := by
      rw [img]
      exact image_mono ball_subset_closedBall
    exact interior_maximal sub op ⟨u.symm y,mem_ball_zero_iff.mpr lt,u.right_inv hy⟩
  have onSphere {y : V} (hy : y∈frontier G.image) : y∈u.target ∧ ‖u.symm y‖=1 := by
    have mem := inImage (G.isClosed_image.frontier_subset hy)
    refine ⟨mem.1,le_antisymm mem.2 (not_lt.mp fun lt => ?_)⟩
    exact hy.2 (strict mem.1 lt)
  let c' : OpenPartialHomeomorph P V := c.trans u.symm
  have cover' : {0} ×ˢ closedBall (0:E) 1 ⊆ c'.source := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have t0 : t=0 := mem_singleton_iff.mp ht
    subst t
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨cover ⟨rfl,hx⟩,(onSphere (face x hx)).1⟩
  have sc' : ContDiffOn ℝ ∞ c' c'.source := by
    refine siu.comp (sc.mono ?_) fun p hp => ?_
    · rw [OpenPartialHomeomorph.trans_source]
      exact inter_subset_left
    · rw [OpenPartialHomeomorph.trans_source] at hp
      exact hp.2
  have sic' : ContDiffOn ℝ ∞ c'.symm c'.target := by
    refine sic.comp (su.mono ?_) fun y hy => ?_
    · rw [OpenPartialHomeomorph.trans_target]
      exact inter_subset_left
    · rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy.2
  have face' (x : E) (hx : x∈closedBall (0:E) 1) : ‖c' (0,x)‖=1 := (onSphere (face x hx)).2
  have inside' : ∃ᶠ p in 𝓝 ((0,x₀) : P), p.1<0 ∧ p.2∈closedBall (0:E) 1 ∧ ‖c' p‖≤1 := by
    refine inside.mono fun p hp => ⟨lt_of_le_of_ne hp.1 fun h0 => ?_,hp.2.1,
      (inImage (interior_subset hp.2.2)).2⟩
    have same : p=(0,p.2) := Prod.ext h0 rfl
    have fr := face p.2 hp.2.1
    rw [←same] at fr
    exact fr.2 hp.2.2
  intro x hx
  filter_upwards [ball_side c' cover' sc' sic' face' hx₀ inside' x hx] with t ht hit
  exact (not_le.mpr ht) (inImage hit).2

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion
