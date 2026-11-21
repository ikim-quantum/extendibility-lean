import ExtendibilityPaper.SectionNine.BridgeCapAttachingDisk
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
import ExtendibilityPaper.SectionNine.BridgeFrameSphereRotation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Two disjoint attaching disks in the boundary of a smooth disk.

A closed disk with two disjoint smoothly embedded closed disks marked in
its boundary sphere has one reparametrization which sends the two marked
disks, as sets, to two opposite round caps of any prescribed height. The
reparametrization preserves every radial level, fixes the central half
ball, and is the product of one sphere diffeomorphism with the radial
coordinate on the outer quarter shell. No orientation or parametrization
of the faces is prescribed, and the boundary circle of a two-dimensional
disk needs no separate argument. The axis of the two caps can be chosen,
and two marked pairs are matched to each other.

The first face is rounded in a stereographic chart. The second face then
lies in the open complementary cap, and is rounded by a motion confined
to that cap, so the first cap stays fixed pointwise. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- Stereographic radius of the round cap of height `a`. -/
def capRadius (a : ℝ) : ℝ := 2*√((1-a)/(1+a))

theorem capRadius_pos {a : ℝ} (lo : -1<a) (hi : a<1) : 0<capRadius a := by
  have : 0<(1-a)/(1+a) := div_pos (by linarith) (by linarith)
  unfold capRadius
  positivity

private theorem capRadius_sq {a : ℝ} (lo : -1<a) (hi : a<1) :
    capRadius a^2=4*((1-a)/(1+a)) := by
  have q : 0≤(1-a)/(1+a) := (div_pos (by linarith) (by linarith)).le
  unfold capRadius
  rw [mul_pow,Real.sq_sqrt q]
  norm_num

theorem height_le {a t : ℝ} (lo : -1<a) (hi : a<1) (ht : 0≤t) :
    t≤capRadius a ↔ a≤(4-t^2)/(t^2+4) := by
  have pos : 0<1+a := by linarith
  rw [←sq_le_sq₀ ht (capRadius_pos lo hi).le,capRadius_sq lo hi,le_div_iff₀ (by positivity),
    ←mul_div_assoc,le_div_iff₀ pos]
  constructor <;> intro h <;> nlinarith

theorem height_lt {a t : ℝ} (lo : -1<a) (hi : a<1) (ht : 0≤t) :
    t<capRadius a ↔ a<(4-t^2)/(t^2+4) := by
  have pos : 0<1+a := by linarith
  rw [←sq_lt_sq₀ ht (capRadius_pos lo hi).le,capRadius_sq lo hi,lt_div_iff₀ (by positivity),
    ←mul_div_assoc,lt_div_iff₀ pos]
  constructor <;> intro h <;> nlinarith

theorem capRadius_lt {a : ℝ} (ha : 0<a) (hi : a<1) : capRadius a<capRadius (-a) := by
  have p : 0<1-a := by linarith
  have q : 0<1+a := by linarith
  unfold capRadius
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ)<2)
  apply Real.sqrt_lt_sqrt (div_pos p q).le
  rw [sub_neg_eq_add,←sub_eq_add_neg,div_lt_div_iff₀ q p]
  nlinarith

theorem chart_source (q : Sph) : (chartAt E q).source={-q}ᶜ := by
  let : Fact (Module.finrank ℝ (Ambient (m+1))=m+1) := ⟨by simp [Ambient]⟩
  change (stereographic' m (-q)).source=_
  rw [stereographic'_source]

theorem chart_target (q : Sph) : (chartAt E q).target=univ := by
  let : Fact (Module.finrank ℝ (Ambient (m+1))=m+1) := ⟨by simp [Ambient]⟩
  exact stereographic'_target _

/-- The height over the pole of a point given in the stereographic chart
centered at that pole. -/
theorem chart_height (q : Sph) (x : E) :
    ⟪q.val,((chartAt E q).symm x).val⟫_ℝ=(4-‖x‖^2)/(‖x‖^2+4) := by
  let : Fact (Module.finrank ℝ (Ambient (m+1))=m+1) := ⟨by simp [Ambient]⟩
  let c := stereographic' m (-q)
  change ⟪q.val,(c.symm x).val⟫_ℝ=_
  have hn := mem_sphere_zero_iff_norm.mp (-q).property
  let U : (ℝ ∙ (-q).val)ᗮ ≃ₗᵢ[ℝ] Ambient m :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m (ne_zero_of_mem_unit_sphere (-q))).repr
  have ortho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm x).property
  have size : ‖(U.symm x).val‖=‖x‖ := U.symm.norm_map x
  have opposite : ⟪(-q).val,(c.symm x).val⟫_ℝ=(‖x‖^2+4)⁻¹*(‖x‖^2-4) := by
    rw [show (c.symm x).val=_ from stereographic'_symm_apply (-q) x]
    change ⟪(-q).val,(‖(U.symm x).val‖^2+4)⁻¹ • (4:ℝ) • (U.symm x).val +
      (‖(U.symm x).val‖^2+4)⁻¹ • (‖(U.symm x).val‖^2-4) • (-q).val⟫_ℝ=_
    simp only [inner_add_right,real_inner_smul_right,ortho,mul_zero,zero_add,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,size]
  change ⟪-q.val,(c.symm x).val⟫_ℝ=_ at opposite
  rw [inner_neg_left] at opposite
  have pos : 0<‖x‖^2+4 := by positivity
  rw [eq_div_iff pos.ne',neg_eq_iff_eq_neg.mp opposite]
  field_simp
  ring

theorem height_eq (q : Sph) {n : Sph} (hn : n∈(chartAt E q).source) :
    ⟪q.val,n.val⟫_ℝ=(4-‖chartAt E q n‖^2)/(‖chartAt E q n‖^2+4) := by
  rw [←chart_height q (chartAt E q n),(chartAt E q).left_inv hn]

theorem mem_chart_source (q : Sph) {n : Sph} (h : -1<⟪q.val,n.val⟫_ℝ) :
    n∈(chartAt E q).source := by
  rw [chart_source]
  intro eq
  have e := mem_singleton_iff.mp eq
  subst n
  change -1<⟪q.val,-q.val⟫_ℝ at h
  rw [inner_neg_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp q.property] at h
  norm_num at h

/-- A centered ball of a stereographic chart is a round cap. -/
theorem chart_cap (q : Sph) {a : ℝ} (lo : -1<a) (hi : a<1) :
    (chartAt E q).symm '' closedBall 0 (capRadius a)={n : Sph | a≤⟪q.val,n.val⟫_ℝ} := by
  ext n
  constructor
  · rintro ⟨x,hx,rfl⟩
    change a≤_
    rw [chart_height]
    exact (height_le lo hi (norm_nonneg x)).mp (mem_closedBall_zero_iff.mp hx)
  · intro h
    have src := mem_chart_source q (lo.trans_le h)
    refine ⟨chartAt E q n,mem_closedBall_zero_iff.mpr
      ((height_le lo hi (norm_nonneg _)).mpr ?_),(chartAt E q).left_inv src⟩
    rw [←height_eq q src]
    exact h

/-- Move an embedded closed disk into the coordinates of an open chart. -/
private theorem disk_in_chart [NeZero m] (e : OpenPartialHomeomorph E E)
    (smooth : ContDiffOn ℝ ∞ e e.source) (inverse : ContDiffOn ℝ ∞ e.symm e.target)
    (F : SmoothDiskEmbedding m) (inside : F.image ⊆ e.target) :
    ∃ L : SmoothDiskEmbedding m, L.image=e.symm '' F.image := by
  have hm (x : RoundBall.Source m) : F.map x∈e.target := inside ⟨x,rfl⟩
  have hs := inverse.contMDiffOn.comp_contMDiff F.map.contMDiff hm
  let L : SmoothDiskEmbedding m := {
    map := ⟨e.symm ∘ F.map,hs⟩
    injective := fun x y h => F.injective (e.symm.injOn (hm x) (hm y) h)
    differential_injective := by
      intro x
      have eq : e ∘ (e.symm ∘ F.map)=F.map := funext (fun y => e.right_inv (hm y))
      have hi := F.differential_injective x
      have der := (smooth.contDiffAt (e.open_source.mem_nhds (e.map_target (hm x)))).contMDiffAt
      rw [←eq,mfderiv_comp x (der.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hi
      exact fun v w h => hi (congrArg (mfderiv (𝓡 m) (𝓡 m) e _) h) }
  exact ⟨L,range_comp e.symm F.map⟩

/-- Round a smooth disk by a motion supported in a compact subset of a
given open ball containing it. The terminal radius is prescribed. -/
theorem confined_rounding [NeZero m] (D : SmoothDiskEmbedding m) {r s : ℝ} (hs : 0<s) (hsr : s<r)
    (inside : D.image ⊆ ball 0 r) :
    ∃ (H : ℝ → E ≃ₘ[ℝ] E) (K : Set E), IsCompact K ∧ K ⊆ ball 0 r ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∉K → H t x=x) ∧ H 1 '' D.image=closedBall 0 s := by
  have hr : 0<r := hs.trans hsr
  let u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (0:E) r
  have tgt : u.target=ball 0 r := OpenPartialHomeomorph.univBall_target 0 hr
  have srcu : u.source=univ := OpenPartialHomeomorph.univBall_source 0 r
  have su : ContDiffOn ℝ ∞ u u.source := OpenPartialHomeomorph.contDiff_univBall.contDiffOn
  have si : ContDiffOn ℝ ∞ u.symm u.target := tgt ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm
  have app (x : E) : u x=r • (√(1+‖x‖^2))⁻¹ • x := by
    simp [u,OpenPartialHomeomorph.univBall,hr,OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall]
  have nu (x : E) : ‖u x‖=r*‖x‖/√(1+‖x‖^2) := by
    have w0 : 0<√(1+‖x‖^2) := Real.sqrt_pos.mpr (by positivity)
    rw [app,norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg w0.le]
    field_simp
  have gap : 0<r^2-s^2 := by nlinarith
  let g := √(r^2-s^2)
  have g0 : 0<g := Real.sqrt_pos.mpr gap
  have g2 : g^2=r^2-s^2 := Real.sq_sqrt gap.le
  let ρ := s/g
  have hρ : 0<ρ := div_pos hs g0
  have key (x : E) : ‖u x‖ ≤ s ↔ ‖x‖ ≤ ρ := by
    have w0 : 0<√(1+‖x‖^2) := Real.sqrt_pos.mpr (by positivity)
    have w2 : √(1+‖x‖^2)^2=1+‖x‖^2 := Real.sq_sqrt (by positivity)
    rw [nu,div_le_iff₀ w0,le_div_iff₀ g0,←sq_le_sq₀ (by positivity) (by positivity),
      ←sq_le_sq₀ (a:=‖x‖*g) (by positivity) hs.le,mul_pow,mul_pow,mul_pow,w2,g2]
    constructor <;> intro h <;> nlinarith
  have inside' : D.image ⊆ u.target := tgt ▸ inside
  obtain ⟨L,hL⟩ := disk_in_chart u su si D inside'
  obtain ⟨B,_,_,J,sJ,_,J0,Jfix,Jend,_⟩ :=
    ((FilledDiskExterior.roundifiable L).change_center 0).exists_prescribed_radius hρ
  let J' (t : ℝ) := J (Real.smoothTransition t)
  let K₀ := closedBall (0:E) B
  have hK₀ : IsCompact K₀ := isCompact_closedBall _ _
  have hKU : K₀ ⊆ u.source := srcu ▸ subset_univ _
  have fixed (t : ℝ) (x : E) (hx : x∉K₀) : J' t x=x :=
    Jfix _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ x
      (fun h => hx (ball_subset_closedBall h))
  have sJ' : ContDiff ℝ ∞ (fun z : ℝ × E => J' z.1 z.2) :=
    sJ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  let H (t : ℝ) : E ≃ₘ[ℝ] E :=
    SmoothChartSupportedMotion.ambientDiffeomorph u (J' t) hK₀ hKU (fixed t) su si
  have supp : u '' K₀ ⊆ u.target := SmoothChartSupportedMotion.chartSupport_subset_target u hKU
  have act (t : ℝ) (y : E) (hy : y∈u.target) : H t y=u (J' t (u.symm y)) := by
    have h := SmoothChartSupportedMotion.ambientDiffeomorph_apply u (J' t) hK₀ hKU (fixed t) su si
      (x:=u.symm y) (srcu ▸ mem_univ _)
    rwa [u.right_inv hy] at h
  refine ⟨H,u '' K₀,SmoothChartSupportedMotion.isCompact_chartSupport u hK₀ hKU,tgt ▸ supp,
    SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family u hK₀ hKU su si J' fixed sJ',
    ?_,fun t x hx =>
      SmoothChartSupportedMotion.ambientDiffeomorph_fixed u (J' t) hK₀ hKU (fixed t) su si hx,?_⟩
  · intro x
    by_cases hx : x∈u.target
    · rw [act 0 x hx]
      change u (J (Real.smoothTransition 0) (u.symm x))=x
      rw [Real.smoothTransition.zero,J0,u.right_inv hx]
    · exact SmoothChartSupportedMotion.ambientDiffeomorph_fixed u (J' 0) hK₀ hKU (fixed 0) su si
        (fun h => hx (supp h))
  · have last (y : E) (hy : y∈u.target) : H 1 y=u (J 1 (u.symm y)) := by
      rw [act 1 y hy]
      change u (J (Real.smoothTransition 1) (u.symm y))=_
      rw [Real.smoothTransition.one]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [last y (inside' hy)]
      have mem : J 1 (u.symm y)∈closedBall (0:E) ρ :=
        Jend ▸ ⟨u.symm y,hL ▸ ⟨y,hy,rfl⟩,rfl⟩
      exact mem_closedBall_zero_iff.mpr ((key _).mpr (mem_closedBall_zero_iff.mp mem))
    · intro hz
      have zt : z∈u.target :=
        tgt ▸ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hsr)
      have mem : u.symm z∈closedBall (0:E) ρ := mem_closedBall_zero_iff.mpr
        ((key _).mp (by rw [u.right_inv zt]; exact mem_closedBall_zero_iff.mp hz))
      rw [←Jend,hL] at mem
      obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := mem
      refine ⟨y,hy,?_⟩
      rw [last y (inside' hy),eq,u.right_inv zt]

/-- A marked face, moved by a sphere diffeomorphism into a chart, is a
smooth filled disk in the chart coordinates. -/
theorem chart_disk [NeZero m] (f : RoundBall.Source m → Sph)
    (sm : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) (φ : SphereMark (m+1))
    (e : OpenPartialHomeomorph Sph E) (se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source)
    (si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target) (h : ∀ x, φ (f x)∈e.source) :
    ∃ D : SmoothDiskEmbedding m, ∀ x, D.map x=e (φ (f x)) := by
  have sφ : ContMDiff (𝓡∂ m) (𝓡 m) ∞ (φ ∘ f) := φ.contMDiff.comp sm
  have smap := se.comp_contMDiff sφ h
  refine ⟨{ map := ⟨e ∘ φ ∘ f,smap⟩
            injective := fun x y eq => inj (φ.injective (e.injOn (h x) (h y) eq))
            differential_injective := ?_ },fun _ => rfl⟩
  intro x
  have eq : (φ.symm ∘ e.symm) ∘ (e ∘ φ ∘ f)=f := funext fun y => by
    change φ.symm (e.symm (e (φ (f y))))=f y
    rw [e.left_inv (h y),φ.symm_apply_apply]
  have back : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (φ.symm ∘ e.symm) (e (φ (f x))) :=
    φ.symm.contMDiff.contMDiffAt.comp _
      (si.contMDiffAt (e.open_target.mem_nhds (e.map_source (h x))))
  have reg := regular x
  rw [←eq,mfderiv_comp x (back.mdifferentiableAt (by simp)) (smap.mdifferentiableAt (by simp))] at reg
  exact fun v w hv => reg (congrArg (mfderiv (𝓡 m) (𝓡 m) (φ.symm ∘ e.symm) _) hv)

/-- A sphere diffeomorphism acting through a chart with full target
preserves the complement of the chart domain. -/
theorem lifted_complement (e : OpenPartialHomeomorph Sph E) (all : e.target=univ)
    (φ : SphereMark (m+1)) (H : E ≃ₘ[ℝ] E) (action : ∀ n∈e.source, φ n=e.symm (H (e n)))
    {n : Sph} (hn : n∉e.source) : φ n∉e.source := by
  intro h
  have ks : e.symm (H.symm (e (φ n)))∈e.source := e.map_target (all ▸ mem_univ _)
  have same : φ (e.symm (H.symm (e (φ n))))=φ n := by
    rw [action _ ks,e.right_inv (all ▸ mem_univ _),H.apply_symm_apply,e.left_inv h]
  exact hn (φ.injective same ▸ ks)

/-- One reparametrization of the disk sends two disjoint marked faces in
its boundary to the two opposite round caps of height `a`. It preserves
radial levels, fixes the central half ball and is a product with the
radial coordinate on the outer quarter shell. -/
theorem straighten_face_pair [NeZero m] (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1) :
    ∃ (pole : Sph) (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      φ '' range (f false)={n : Sph | a≤⟪pole.val,n.val⟫_ℝ} ∧
      φ '' range (f true)={n : Sph | ⟪pole.val,n.val⟫_ℝ≤-a} := by
  have lo : -1<a := by linarith
  -- The first face becomes the cap around the pole.
  obtain ⟨e,D,⟨pole,chart⟩,all,inside,se,si,coord⟩ :=
    attaching_disk_chart (f false) (sm false) (inj false) (regular false)
  obtain ⟨R,_,_,H,hs,_,h₀,fix,ends,_⟩ :=
    ((FilledDiskExterior.roundifiable D).change_center 0).exists_prescribed_radius
      (capRadius_pos lo ha₁)
  obtain ⟨A₀,φ₀,norm₀,core₀,collar₀,action₀⟩ := lift_cap_chart_motion e all se si H hs h₀
    (isCompact_closedBall (0:E) R)
    (fun t ht x hx => fix t ht x (fun h => hx (ball_subset_closedBall h)))
  have first : φ₀ '' range (f false)={n : Sph | a≤⟪pole.val,n.val⟫_ℝ} := by
    have mov (x : RoundBall.Source m) : φ₀ (f false x)=e.symm (H 1 (D.map x)) := by
      rw [action₀ _ (inside ⟨x,rfl⟩),coord]
    rw [←chart_cap pole lo ha₁,←chart,←ends]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,(mov x).symm⟩
    · rintro _ ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩,mov x⟩
  -- The second face lies in the open opposite cap.
  let q : Sph := -pole
  let e₁ := chartAt E q
  have src₁ : e₁.source={pole}ᶜ := by
    change (chartAt E (-pole)).source=_
    rw [chart_source,neg_neg]
  have all₁ : e₁.target=univ := chart_target q
  have se₁ : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e₁ e₁.source := contMDiffOn_chart
  have si₁ : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e₁.symm e₁.target := contMDiffOn_chart_symm
  have opp (n : Sph) : ⟪q.val,n.val⟫_ℝ=-⟪pole.val,n.val⟫_ℝ := by
    change ⟪-pole.val,n.val⟫_ℝ=_
    rw [inner_neg_left]
  have below (x : RoundBall.Source m) : ⟪pole.val,(φ₀ (f true x)).val⟫_ℝ<a := by
    by_contra h
    have mem : φ₀ (f true x)∈φ₀ '' range (f false) := first ▸ not_lt.mp h
    obtain ⟨_,⟨y,rfl⟩,eq⟩ := mem
    exact disjoint_left.mp apart ⟨y,rfl⟩ (φ₀.injective eq ▸ ⟨x,rfl⟩)
  have in₁ (x : RoundBall.Source m) : φ₀ (f true x)∈e₁.source :=
    mem_chart_source q (by rw [opp]; linarith [below x])
  obtain ⟨D₁,coord₁⟩ := chart_disk (f true) (sm true) (inj true) (regular true) φ₀ e₁ se₁ si₁ in₁
  have small : D₁.image ⊆ ball 0 (capRadius (-a)) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ball_zero_iff]
    change ‖D₁.map x‖<_
    rw [coord₁]
    apply (height_lt (by linarith) (by linarith) (norm_nonneg _)).mpr
    rw [←height_eq q (in₁ x),opp]
    linarith [below x]
  obtain ⟨H₁,K,cK,subK,sH₁,start₁,fix₁,ends₁⟩ :=
    confined_rounding D₁ (capRadius_pos lo ha₁) (capRadius_lt ha ha₁) small
  obtain ⟨A₁,φ₁,norm₁,core₁,collar₁,action₁⟩ := lift_cap_chart_motion e₁ all₁ se₁ si₁ H₁ sH₁
    start₁ cK (fun t _ x hx => fix₁ t x hx)
  have second : φ₁ '' (φ₀ '' range (f true))={n : Sph | ⟪pole.val,n.val⟫_ℝ≤-a} := by
    have mov (x : RoundBall.Source m) : φ₁ (φ₀ (f true x))=e₁.symm (H₁ 1 (D₁.map x)) := by
      rw [action₁ _ (in₁ x),coord₁]
    have cap : φ₁ '' (φ₀ '' range (f true))=e₁.symm '' closedBall 0 (capRadius a) := by
      rw [←ends₁]
      apply Subset.antisymm
      · rintro _ ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
        exact ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,(mov x).symm⟩
      · rintro _ ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
        exact ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,mov x⟩
    rw [cap,chart_cap q lo ha₁]
    ext n
    change a≤⟪q.val,n.val⟫_ℝ ↔ ⟪pole.val,n.val⟫_ℝ≤-a
    rw [opp]
    constructor <;> intro h <;> linarith
  -- The second motion fixes the first cap.
  have keep (n : Sph) (hn : a≤⟪pole.val,n.val⟫_ℝ) : φ₁ n=n := by
    by_cases src : n∈e₁.source
    · have far : e₁ n∉K := by
        intro hit
        have lt := mem_ball_zero_iff.mp (subK hit)
        have h := (height_lt (by linarith) (by linarith) (norm_nonneg _)).mp lt
        rw [←height_eq q src,opp] at h
        linarith
      rw [action₁ n src,fix₁ 1 _ far,e₁.left_inv src]
    · have out := lifted_complement e₁ all₁ φ₁ (H₁ 1) action₁ src
      rw [src₁,notMem_compl_iff,mem_singleton_iff] at src out
      rw [out,src]
  refine ⟨pole,A₀.trans A₁,φ₀.trans φ₁,fun x => (norm₁ _).trans (norm₀ x),?_,?_,?_,?_⟩
  · intro x hx
    change A₁ (A₀ x)=x
    have h : A₀ x=x := core₀ hx
    rw [h]
    exact core₁ hx
  · intro n r hr
    change A₁ (A₀ (r • n.val))=r • (φ₁ (φ₀ n)).val
    rw [collar₀ n hr,collar₁ (φ₀ n) hr]
  · change (φ₁ ∘ φ₀) '' range (f false)=_
    rw [image_comp,first]
    exact (image_congr fun n hn => keep n hn).trans (image_id _)
  · change (φ₁ ∘ φ₀) '' range (f true)=_
    rw [image_comp,second]

/-- The inverse of a reparametrization which is a product on the outer
shell is the inverse product there. -/
theorem collar_symm (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1))
    (collar : ∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) (n : Sph)
    {r : ℝ} (hr : 3/4≤r) : A.symm (r • n.val)=r • (φ.symm n : V) := by
  have h := collar (φ.symm n) hr
  rw [φ.apply_symm_apply] at h
  rw [←h,A.symm_apply_apply]

/-- A reparametrization of the disk which rotates one point of the
boundary sphere to another. On the sphere and on the outer quarter shell
it is one linear isometry. -/
theorem rotate_pole [NeZero m] (p q : Sph) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (R : V ≃ₗᵢ[ℝ] V),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      R p.val=q.val ∧ ∀ n : Sph, (φ n).val=R n.val := by
  have hd : 2≤Module.finrank ℝ V := by
    have := NeZero.pos m
    simp only [Ambient,finrank_euclideanSpace_fin]
    omega
  obtain ⟨L,sL,L0,L1⟩ := BridgeFrame.smooth_sphere_rotation hd p.val q.val
    ((mem_sphere_zero_iff_norm.mp p.property).trans (mem_sphere_zero_iff_norm.mp q.property).symm)
  let H (t : ℝ) : V ≃ₘ[ℝ] V := (L t).toContinuousLinearEquiv.toDiffeomorph
  have sH : ContDiff ℝ ∞ (fun z : ℝ × V => H z.1 z.2) := sL
  have sHi : ContDiff ℝ ∞ (fun z : ℝ × V => (L z.1).symm z.2) :=
    SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H sH
  have unit (R : V ≃ₗᵢ[ℝ] V) (n : Sph) : R n.val∈sphere (0:V) 1 := by
    rw [mem_sphere_zero_iff_norm,R.norm_map]
    exact mem_sphere_zero_iff_norm.mp n.property
  let fwd (t : ℝ) (n : Sph) : Sph := ⟨L t n.val,unit (L t) n⟩
  let bwd (t : ℝ) (n : Sph) : Sph := ⟨(L t).symm n.val,unit (L t).symm n⟩
  have val : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) (𝓡 (m+1)) ∞
      (fun z : ℝ × Sph => (z.2 : V)) :=
    (RoundBall.contMDiff_boundary_coe (m+1)).comp contMDiff_snd
  have fst : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × Sph => z.1) :=
    contMDiff_fst
  have pair : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) 𝓘(ℝ,ℝ × V) ∞
      (fun z : ℝ × Sph => (z.1,(z.2 : V))) := fst.prodMk_space val
  have fv : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) (𝓡 (m+1)) ∞
      (fun z : ℝ × Sph => L z.1 (z.2 : V)) := sL.contMDiff.comp pair
  have bv : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) (𝓡 (m+1)) ∞
      (fun z : ℝ × Sph => (L z.1).symm (z.2 : V)) := sHi.contMDiff.comp pair
  have sf : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) (𝓡 ((m+1)-1)) ∞
      (fun z : ℝ × Sph => fwd z.1 z.2) :=
    fv.codRestrict_sphere (fun z => unit (L z.1) z.2)
  have sb : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 ((m+1)-1))) (𝓡 ((m+1)-1)) ∞
      (fun z : ℝ × Sph => bwd z.1 z.2) :=
    bv.codRestrict_sphere (fun z => unit (L z.1).symm z.2)
  let P (t : ℝ) : SphereMark (m+1) := {
    toFun := fwd t
    invFun := bwd t
    left_inv := fun n => Subtype.ext ((L t).symm_apply_apply n.val)
    right_inv := fun n => Subtype.ext ((L t).apply_symm_apply n.val)
    contMDiff_toFun := sf.comp (contMDiff_const.prodMk contMDiff_id)
    contMDiff_invFun := sb.comp (contMDiff_const.prodMk contMDiff_id) }
  have start (n : Sph) : P 0 n=n := Subtype.ext (L0 n.val)
  obtain ⟨A,normA,core,collar⟩ := extend_cap_boundary_motion P sf sb start
  exact ⟨A,P 1,L 1,normA,core,collar,L1,fun _ => rfl⟩

/-- One reparametrization of the disk sends two disjoint marked faces to
the two round caps of height `a` around a prescribed point of the sphere
and around its antipode. -/
theorem straighten_face_pair_at [NeZero m] (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (wanted : Sph) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      φ '' range (f false)={n : Sph | a≤⟪wanted.val,n.val⟫_ℝ} ∧
      φ '' range (f true)={n : Sph | ⟪wanted.val,n.val⟫_ℝ≤-a} := by
  obtain ⟨pole,A₀,φ₀,norm₀,core₀,collar₀,first,second⟩ :=
    straighten_face_pair f sm inj regular apart ha ha₁
  obtain ⟨A₁,φ₁,R,norm₁,core₁,collar₁,Rp,act⟩ := rotate_pole pole wanted
  have height (n : Sph) : ⟪wanted.val,(φ₁ n).val⟫_ℝ=⟪pole.val,n.val⟫_ℝ := by
    rw [act,←Rp,R.inner_map_map]
  have turn (T : Set ℝ) : φ₁ '' {n : Sph | ⟪pole.val,n.val⟫_ℝ∈T}=
      {n : Sph | ⟪wanted.val,n.val⟫_ℝ∈T} := by
    apply Subset.antisymm
    · rintro _ ⟨n,hn,rfl⟩
      change ⟪wanted.val,(φ₁ n).val⟫_ℝ∈T
      rw [height]
      exact hn
    · intro n hn
      refine ⟨φ₁.symm n,?_,φ₁.apply_symm_apply n⟩
      change ⟪pole.val,(φ₁.symm n).val⟫_ℝ∈T
      rw [←height,φ₁.apply_symm_apply]
      exact hn
  refine ⟨A₀.trans A₁,φ₀.trans φ₁,fun x => (norm₁ _).trans (norm₀ x),?_,?_,?_,?_⟩
  · intro x hx
    change A₁ (A₀ x)=x
    have h : A₀ x=x := core₀ hx
    rw [h]
    exact core₁ hx
  · intro n r hr
    change A₁ (A₀ (r • n.val))=r • (φ₁ (φ₀ n)).val
    rw [collar₀ n hr,collar₁ (φ₀ n) hr]
  · change (φ₁ ∘ φ₀) '' range (f false)=_
    rw [image_comp,first]
    exact turn (Ici a)
  · change (φ₁ ∘ φ₀) '' range (f true)=_
    rw [image_comp,second]
    exact turn (Iic (-a))

/-- Two marked pairs of disjoint faces in the boundary of the disk are
matched, face by face as sets, by one reparametrization of the disk. -/
theorem match_face_pairs [NeZero m] (f g : Bool → RoundBall.Source m → Sph)
    (sf : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (injf : ∀ i, Injective (f i))
    (regf : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (sg : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (g i)) (injg : ∀ i, Injective (g i))
    (regg : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (g i) x))
    (apartg : Disjoint (range (g false)) (range (g true))) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      ∀ i, φ '' range (f i)=range (g i) := by
  let w : Sph := RoundBall.boundaryBasepoint (m+1)
  have half : (0:ℝ)<1/2 := by norm_num
  have less : (1/2:ℝ)<1 := by norm_num
  obtain ⟨A,φ,normA,coreA,collarA,a₀,a₁⟩ := straighten_face_pair_at f sf injf regf apartf half less w
  obtain ⟨B,χ,normB,coreB,collarB,b₀,b₁⟩ := straighten_face_pair_at g sg injg regg apartg half less w
  have move {X Y T : Set Sph} (hx : φ '' X=T) (hy : χ '' Y=T) : (χ.symm ∘ φ) '' X=Y := by
    rw [image_comp,hx,←hy,←image_comp]
    exact (show χ.symm ∘ χ=id from funext χ.symm_apply_apply) ▸ image_id Y
  refine ⟨A.trans B.symm,φ.trans χ.symm,?_,?_,?_,?_⟩
  · intro x
    change ‖B.symm (A x)‖=‖x‖
    rw [←normB (B.symm (A x)),B.apply_symm_apply,normA]
  · intro x hx
    change B.symm (A x)=x
    have h : A x=x := coreA hx
    rw [h]
    exact B.injective ((B.apply_symm_apply x).trans (coreB hx).symm)
  · intro n r hr
    change B.symm (A (r • n.val))=r • (χ.symm (φ n)).val
    rw [collarA n hr,collar_symm B χ collarB _ hr]
  · intro i
    change (χ.symm ∘ φ) '' range (f i)=range (g i)
    cases i
    · exact move a₀ b₀
    · exact move a₁ b₁

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
