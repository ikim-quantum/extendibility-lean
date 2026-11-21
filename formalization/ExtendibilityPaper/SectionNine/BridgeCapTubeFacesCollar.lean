import ExtendibilityPaper.SectionNine.BridgeCapTubeFaces
import ExtendibilityPaper.SectionNine.BridgeCapRimChart

/-! Attaching collar germs of a handle given only as a disk.

The handle is the unit ball with two disjoint marked faces in its boundary
sphere, together with a smooth map `g` of a neighborhood of the ball, which
stands for its physical position. The map `g` is a local diffeomorphism
along the two faces and injective on each face. It need not be injective on
the ball, so the handle may cross itself and no embedded cylinder is
assumed.

After the reparametrization of `straighten_face_pair` the two faces are the
round caps. Polar coordinates over a cap give a collar chart on both sides
of the sphere, defined past the rim of the cap. Its composition with the
inverse reparametrization and with `g` is an open smooth chart around the
whole closed face. On the outer quarter shell the reparametrization is a
product, so there the collar germ is `g` on the radial segments over the
original face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- The standard parametrization of the round cap of height `a` around
`q` by the closed unit disk. It is defined past the rim. -/
def stdCap (q : Sph) (a : ℝ) (x : E) : Sph := (chartAt E q).symm (capRadius a • x)

theorem stdCap_image (q : Sph) {a : ℝ} (lo : -1<a) (hi : a<1) :
    stdCap q a '' closedBall 0 1={n : Sph | a≤⟪q.val,n.val⟫_ℝ} := by
  have pos := capRadius_pos lo hi
  rw [←chart_cap q lo hi]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨capRadius a • x,?_,rfl⟩
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg pos.le]
    exact mul_le_of_le_one_right pos.le (mem_closedBall_zero_iff.mp hx)
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨(capRadius a)⁻¹ • y,?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg pos.le,
        inv_mul_le_iff₀ pos,mul_one]
      exact mem_closedBall_zero_iff.mp hy
    · change (chartAt E q).symm (capRadius a • (capRadius a)⁻¹ • y)=_
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

/-- The pole of the cap which receives the face with a given label. -/
def facePole (pole : Sph) (i : Bool) : Sph := bif i then -pole else pole

/-- The two marked faces go to the two standard caps, written with one
formula for both labels. -/
theorem straighten_face_pair_caps [NeZero m] (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (pole : Sph) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      ∀ i, φ '' range (f i)=stdCap (facePole pole i) a '' closedBall 0 1 := by
  obtain ⟨A,φ,normA,core,collar,first,second⟩ :=
    straighten_face_pair_at f sm inj regular apart ha ha₁ pole
  have lo : -1<a := by linarith
  refine ⟨A,φ,normA,core,collar,fun i => ?_⟩
  cases i
  · rw [first]
    exact (stdCap_image pole lo ha₁).symm
  · rw [second]
    change _=stdCap (-pole) a '' closedBall 0 1
    rw [stdCap_image (-pole) lo ha₁]
    ext n
    change ⟪pole.val,n.val⟫_ℝ≤-a ↔ a≤⟪-pole.val,n.val⟫_ℝ
    rw [inner_neg_left]
    constructor <;> intro h <;> linarith

private theorem smooth_cap_val (q : Sph) :
    ContDiff ℝ ∞ (fun x : E => ((chartAt E q).symm x).val) := by
  have whole : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (chartAt E q).symm (chartAt E q).target :=
    contMDiffOn_chart_symm
  rw [chart_target] at whole
  exact contMDiff_iff_contDiff.mp
    ((RoundBall.contMDiff_boundary_coe (m+1)).comp (contMDiffOn_univ.mp whole))

private theorem contDiff_polar (q : Sph) (ρ : ℝ) :
    ContDiff ℝ ∞ (fun p : P => (1+p.1) • ((chartAt E q).symm (ρ • p.2)).val) :=
  (contDiff_const.add contDiff_fst).smul
    ((smooth_cap_val q).comp (contDiff_snd.const_smul ρ))

private theorem contDiffAt_polar_symm (q : Sph) (ρ : ℝ) {v : V} (hv : v≠0)
    (hs : unitDirection v∈(chartAt E q).source) :
    ContDiffAt ℝ ∞ (fun v : V => ((‖v‖-1,ρ⁻¹ • chartAt E q (unitDirection v)) : P)) v := by
  have se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (chartAt E q) (chartAt E q).source := contMDiffOn_chart
  have ang : ContMDiffAt (𝓡 (m+1)) (𝓡 m) ∞ (fun v : V => chartAt E q (unitDirection v)) v :=
    (se.contMDiffAt ((chartAt E q).open_source.mem_nhds hs)).comp v (smooth_unitDirection hv)
  exact ((contDiffAt_norm ℝ hv).sub contDiffAt_const).prodMk
    ((contMDiffAt_iff_contDiffAt.mp ang).const_smul ρ⁻¹)

/-- Polar coordinates over a stereographic chart of the sphere. The first
coordinate is the radial level minus one, so it is negative inside the
unit ball, and the second is the chart coordinate divided by `ρ`. -/
def polarCollar (q : Sph) (ρ : ℝ) (hρ : 0<ρ) : OpenPartialHomeomorph P V where
  toFun p := (1+p.1) • ((chartAt E q).symm (ρ • p.2)).val
  invFun v := (‖v‖-1,ρ⁻¹ • chartAt E q (unitDirection v))
  source := Ioi (-1:ℝ) ×ˢ univ
  target := {v | v≠0 ∧ unitDirection v∈(chartAt E q).source}
  map_source' := by
    rintro ⟨t,x⟩ ⟨ht,-⟩
    have pos : 0<1+t := by have := mem_Ioi.mp ht; linarith
    constructor
    · intro h
      have hn := congrArg norm h
      change ‖(1+t) • ((chartAt E q).symm (ρ • x)).val‖=‖(0:V)‖ at hn
      rw [norm_smul,Real.norm_of_nonneg pos.le,
        mem_sphere_zero_iff_norm.mp ((chartAt E q).symm (ρ • x)).property,mul_one,norm_zero] at hn
      linarith
    · change unitDirection ((1+t) • ((chartAt E q).symm (ρ • x)).val)∈_
      rw [unitDirection_radial _ pos]
      exact (chartAt E q).map_target (chart_target q ▸ mem_univ _)
  map_target' := by
    rintro v ⟨hv,-⟩
    refine ⟨?_,mem_univ _⟩
    change -1<‖v‖-1
    linarith [norm_pos_iff.mpr hv]
  left_inv' := by
    rintro ⟨t,x⟩ ⟨ht,-⟩
    have pos : 0<1+t := by have := mem_Ioi.mp ht; linarith
    have nr : ‖(1+t) • ((chartAt E q).symm (ρ • x)).val‖=1+t := by
      rw [norm_smul,Real.norm_of_nonneg pos.le,
        mem_sphere_zero_iff_norm.mp ((chartAt E q).symm (ρ • x)).property,mul_one]
    change ((‖(1+t) • ((chartAt E q).symm (ρ • x)).val‖-1,
      ρ⁻¹ • chartAt E q (unitDirection ((1+t) • ((chartAt E q).symm (ρ • x)).val))) : P)=(t,x)
    rw [nr,unitDirection_radial _ pos,(chartAt E q).right_inv (chart_target q ▸ mem_univ _),
      smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    exact Prod.ext (by change 1+t-1=t; ring) rfl
  right_inv' := by
    rintro v ⟨hv,hs⟩
    change (1+(‖v‖-1)) •
      ((chartAt E q).symm (ρ • ρ⁻¹ • chartAt E q (unitDirection v))).val=v
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,(chartAt E q).left_inv hs,
      show 1+(‖v‖-1)=‖v‖ by ring]
    exact radial_unitDirection v
  open_source := isOpen_Ioi.prod isOpen_univ
  open_target := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨hv,hs⟩
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show v∈({0}:Set V)ᶜ from hv),
      (smooth_unitDirection hv).continuousAt.preimage_mem_nhds
        ((chartAt E q).open_source.mem_nhds hs)] with w hw hw'
    exact ⟨hw,hw'⟩
  continuousOn_toFun := (contDiff_polar q ρ).continuous.continuousOn
  continuousOn_invFun := fun v hv =>
    (contDiffAt_polar_symm q ρ hv.1 hv.2).continuousAt.continuousWithinAt

theorem polarCollar_apply (q : Sph) {ρ : ℝ} (hρ : 0<ρ) (p : P) :
    polarCollar q ρ hρ p=(1+p.1) • ((chartAt E q).symm (ρ • p.2)).val := rfl

theorem contDiff_polarCollar (q : Sph) {ρ : ℝ} (hρ : 0<ρ) :
    ContDiff ℝ ∞ (polarCollar q ρ hρ) := contDiff_polar q ρ

theorem contDiffOn_polarCollar_symm (q : Sph) {ρ : ℝ} (hρ : 0<ρ) :
    ContDiffOn ℝ ∞ (polarCollar q ρ hρ).symm (polarCollar q ρ hρ).target :=
  fun _ hv => (contDiffAt_polar_symm q ρ hv.1 hv.2).contDiffWithinAt

/-- The attaching collar germ at one face. The face is the preimage of a
chart disk under the boundary part `φ` of a reparametrization `A`. The
physical map `g` is a local diffeomorphism along the face and injective on
it. The germ is an open chart around the closed face, defined on both
sides and past the rim. -/
theorem face_collar_germ [NeZero m] (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (normA : ∀ x, ‖A x‖=‖x‖)
    (collar : ∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V))
    (q : Sph) {ρ : ℝ} (hρ : 0<ρ) (g : V → V) (sg : ContDiff ℝ ∞ g)
    (reg : ∀ x∈closedBall (0:E) 1,
      (fderiv ℝ g (φ.symm ((chartAt E q).symm (ρ • x))).val).IsInvertible)
    (emb : InjOn (fun x : E => g (φ.symm ((chartAt E q).symm (ρ • x))).val) (closedBall 0 1)) :
    ∃ c : OpenPartialHomeomorph P V, {0} ×ˢ closedBall (0:E) 1 ⊆ c.source ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
      (∀ p∈c.source, -1<p.1 ∧
        c p=g (A.symm ((1+p.1) • ((chartAt E q).symm (ρ • p.2)).val))) ∧
      (∀ p∈c.source, -1/4≤p.1 →
        c p=g ((1+p.1) • (φ.symm ((chartAt E q).symm (ρ • p.2))).val)) ∧
      ∀ p∈c.source, ‖A.symm ((1+p.1) • ((chartAt E q).symm (ρ • p.2)).val)‖=1+p.1 := by
  let ψ (x : E) : V := (φ.symm ((chartAt E q).symm (ρ • x))).val
  have cψ : Continuous ψ := by
    have inv : Continuous (chartAt E q).symm := by
      have whole := (chartAt E q).continuousOn_symm
      rwa [chart_target,continuousOn_univ] at whole
    exact continuous_subtype_val.comp (φ.symm.continuous.comp
      (inv.comp (continuous_const_smul ρ)))
  let B := ψ '' closedBall (0:E) 1
  have cB : IsCompact B := (isCompact_closedBall _ _).image cψ
  have injB : InjOn g B := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg ψ (emb hx hy eq)
  have regB : ∀ v∈B, (fderiv ℝ g v).IsInvertible := by
    rintro _ ⟨x,hx,rfl⟩
    exact reg x hx
  obtain ⟨e,inc,se,sie,eq⟩ := smooth_chart_around_compact cB sg injB regB
  let κ := polarCollar q ρ hρ
  let back : OpenPartialHomeomorph V V := A.symm.toHomeomorph.toOpenPartialHomeomorph
  let c₁ : OpenPartialHomeomorph P V := κ.trans back
  let c : OpenPartialHomeomorph P V := c₁.trans e
  have val (p : P) : c₁ p=A.symm ((1+p.1) • ((chartAt E q).symm (ρ • p.2)).val) := rfl
  have near (p : P) (hp : -1/4≤p.1) :
      c₁ p=(1+p.1) • (φ.symm ((chartAt E q).symm (ρ • p.2))).val := by
    rw [val]
    exact collar_symm A φ collar _ (by linarith)
  have src (p : P) (hp : p∈c.source) : -1<p.1 ∧ c₁ p∈e.source := by
    rw [OpenPartialHomeomorph.trans_source] at hp
    have h1 : p∈c₁.source := hp.1
    rw [OpenPartialHomeomorph.trans_source] at h1
    exact ⟨h1.1.1,hp.2⟩
  have smooth₁ : ContDiff ℝ ∞ c₁ :=
    (contMDiff_iff_contDiff.mp A.symm.contMDiff).comp (contDiff_polarCollar q hρ)
  refine ⟨c,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    have t0 : t=0 := mem_singleton_iff.mp ht
    subst t
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨⟨(by norm_num : (-1:ℝ)<0),mem_univ _⟩,mem_univ _⟩
    · apply inc
      refine ⟨x,hx,?_⟩
      rw [near (0,x) (by norm_num : (-1/4:ℝ)≤(0:ℝ))]
      change _=(1+(0:ℝ)) • _
      rw [add_zero,one_smul]
  · exact se.comp smooth₁.contDiffOn fun p hp => (src p hp).2
  · have inner : ContDiffOn ℝ ∞ c₁.symm c₁.target := by
      have fwd : ContDiff ℝ ∞ A := contMDiff_iff_contDiff.mp A.contMDiff
      refine (contDiffOn_polarCollar_symm q hρ).comp fwd.contDiffOn fun w hw => ?_
      rw [OpenPartialHomeomorph.trans_target] at hw
      exact hw.2
    refine inner.comp (sie.mono ?_) fun y hy => ?_
    · rw [OpenPartialHomeomorph.trans_target]
      exact inter_subset_left
    · rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy.2
  · intro p hp
    refine ⟨(src p hp).1,?_⟩
    change e (c₁ p)=_
    rw [eq (src p hp).2,val]
  · intro p hp far
    change e (c₁ p)=_
    rw [eq (src p hp).2,near p far]
  · intro p hp
    have pos : 0<1+p.1 := by linarith [(src p hp).1]
    have same : ‖A.symm ((1+p.1) • ((chartAt E q).symm (ρ • p.2)).val)‖=
        ‖(1+p.1) • ((chartAt E q).symm (ρ • p.2)).val‖ := by
      rw [←normA (A.symm _),A.apply_symm_apply]
    rw [same,norm_smul,Real.norm_of_nonneg pos.le,
      mem_sphere_zero_iff_norm.mp ((chartAt E q).symm (ρ • p.2)).property,mul_one]

/-- The two attaching collar germs of a handle which is given as a disk
with two disjoint marked faces. The physical map `g` may identify points
of the handle away from the faces. Each germ is an open smooth chart
around its closed face. At level `t` it is `g` at radius `1+t` of the
reparametrized ball, and for `t≥-1/4` it is `g` on the radial segments over
the original face. -/
theorem attaching_collar_germs [NeZero m] (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (g : V → V) (sg : ContDiff ℝ ∞ g)
    (reg : ∀ i x, (fderiv ℝ g (f i x).val).IsInvertible)
    (emb : ∀ i, Injective fun x => g (f i x).val) (pole : Sph) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (c : Bool → OpenPartialHomeomorph P V),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      (∀ i, φ '' range (f i)=stdCap (facePole pole i) a '' closedBall 0 1) ∧
      ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (c i).source ∧
        ContDiffOn ℝ ∞ (c i) (c i).source ∧ ContDiffOn ℝ ∞ (c i).symm (c i).target ∧
        (∀ p∈(c i).source, -1<p.1 ∧
          c i p=g (A.symm ((1+p.1) • (stdCap (facePole pole i) a p.2).val))) ∧
        (∀ p∈(c i).source, -1/4≤p.1 →
          c i p=g ((1+p.1) • (φ.symm (stdCap (facePole pole i) a p.2)).val)) ∧
        (∀ p∈(c i).source,
          ‖A.symm ((1+p.1) • (stdCap (facePole pole i) a p.2).val)‖=1+p.1) ∧
        (fun x : E => c i (0,x)) '' closedBall 0 1=range fun x => g (f i x).val := by
  obtain ⟨A,φ,normA,core,collar,faces⟩ :=
    straighten_face_pair_caps f sm inj regular apart ha ha₁ pole
  have lo : -1<a := by linarith
  have pos := capRadius_pos lo ha₁
  -- A point of the standard cap comes from the original face.
  have lift (i : Bool) (x : E) (hx : x∈closedBall (0:E) 1) :
      ∃ y, f i y=φ.symm (stdCap (facePole pole i) a x) := by
    have mem : stdCap (facePole pole i) a x∈φ '' range (f i) := by
      rw [faces i]
      exact ⟨x,hx,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,eq⟩ := mem
    exact ⟨y,by rw [←eq,φ.symm_apply_apply]⟩
  have germ (i : Bool) := face_collar_germ A φ normA collar (facePole pole i) pos g sg
    (fun x hx => by
      obtain ⟨y,hy⟩ := lift i x hx
      change (fderiv ℝ g (φ.symm (stdCap (facePole pole i) a x)).val).IsInvertible
      rw [←hy]
      exact reg i y)
    (fun x hx z hz eq => by
      obtain ⟨y,hy⟩ := lift i x hx
      obtain ⟨w,hw⟩ := lift i z hz
      change g (φ.symm (stdCap (facePole pole i) a x)).val=
        g (φ.symm (stdCap (facePole pole i) a z)).val at eq
      rw [←hy,←hw] at eq
      have same : stdCap (facePole pole i) a x=stdCap (facePole pole i) a z :=
        φ.symm.injective (hy.symm.trans ((congrArg (f i) (emb i eq)).trans hw))
      have all (w : E) : w∈(chartAt E (facePole pole i)).symm.source := by
        rw [OpenPartialHomeomorph.symm_source,chart_target]
        exact mem_univ _
      have scaled : capRadius a • x=capRadius a • z :=
        (chartAt E (facePole pole i)).symm.injOn (all _) (all _) same
      exact smul_right_injective E pos.ne' scaled)
  choose c cover smooth inverse formula near level using germ
  refine ⟨A,φ,c,normA,core,collar,faces,fun i =>
    ⟨cover i,smooth i,inverse i,formula i,near i,level i,?_⟩⟩
  have zero (x : E) (hx : x∈closedBall (0:E) 1) :
      c i (0,x)=g (φ.symm (stdCap (facePole pole i) a x)).val := by
    have h := near i (0,x) (cover i ⟨rfl,hx⟩) (by norm_num : (-1/4:ℝ)≤(0:ℝ))
    change c i (0,x)=g ((1+(0:ℝ)) • (φ.symm (stdCap (facePole pole i) a x)).val) at h
    rwa [add_zero,one_smul] at h
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := lift i x hx
    exact ⟨y,by change g (f i y).val=c i (0,x); rw [zero x hx,hy]⟩
  · rintro _ ⟨y,rfl⟩
    have mem : φ (f i y)∈stdCap (facePole pole i) a '' closedBall 0 1 := by
      rw [←faces i]
      exact ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem
    refine ⟨x,hx,?_⟩
    change c i (0,x)=g (f i y).val
    rw [zero x hx,eq,φ.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

section AxiomCheck
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
#print axioms chart_cap
#print axioms confined_rounding
#print axioms straighten_face_pair
#print axioms straighten_face_pair_at
#print axioms match_face_pairs
#print axioms straighten_face_pair_caps
#print axioms polarCollar
#print axioms face_collar_germ
#print axioms attaching_collar_germs
end AxiomCheck
