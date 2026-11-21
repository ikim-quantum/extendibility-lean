import ExtendibilityPaper.SectionNine.BridgeCapTubeFacesCollar
import ExtendibilityPaper.SectionNine.BridgeCapTubeImmersion
import ExtendibilityPaper.SectionNine.BridgeCapTubeImmersionSide
import ExtendibilityPaper.SectionNine.BridgeCapStandardAttachment
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed

/-! The standard attachment of a handle given as an immersed closed disk.

The handle is a smooth immersion `h` of the closed unit ball, as a manifold
with boundary, with two disjoint marked faces in its boundary sphere. It
is injective on each face and is not assumed injective elsewhere. No
extension of `h` beyond the ball is assumed. The two attaching collar
germs are charts around the closed faces which reproduce `h` at every
handle point of their domain.

The face and side conditions of the standard attachment are derived from
the incidence with the inner disks `G i`. Each face lies in the frontier
of `G i`, and at one point in the relative interior of each face the handle
enters the interior of `G i`. The second condition follows when a piece
mapped outside the interior of `G i` fills the other side of the face in a
source on which the physical map is open at that point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
variable {m : ℕ}
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- The two attaching collar germs of an immersed handle. Each germ is an
open smooth chart around its closed face. At a point of its domain whose
model position `(1+t) • stdCap x` is the reparametrized position of a
handle point `s`, the germ equals `h s`. -/
theorem handle_collar_germs [NeZero m] (h : RoundBall.Source (m+1) → V)
    (sh : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ h)
    (imm : ∀ s, Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) h s))
    (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (emb : ∀ i, Injective fun x => h (RoundBall.boundaryInclusion (m+1) (f i x)))
    (pole : Sph) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (c : Bool → OpenPartialHomeomorph P V),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      (∀ i, φ '' range (f i)=stdCap (facePole pole i) a '' closedBall 0 1) ∧
      ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (c i).source ∧
        ContDiffOn ℝ ∞ (c i) (c i).source ∧ ContDiffOn ℝ ∞ (c i).symm (c i).target ∧
        ∀ p∈(c i).source, ∀ s : RoundBall.Source (m+1),
          A s.val=(1+p.1) • (stdCap (facePole pole i) a p.2).val → c i p=h s := by
  obtain ⟨g,sg,agree,reg⟩ := immersion_extension sh imm
  have onFace (i : Bool) (x : RoundBall.Source m) :
      g (f i x).val=h (RoundBall.boundaryInclusion (m+1) (f i x)) :=
    agree (RoundBall.boundaryInclusion (m+1) (f i x))
  obtain ⟨A,φ,c,normA,core,collar,faces,germs⟩ :=
    attaching_collar_germs f sm inj regular apart ha ha₁ g sg
      (fun i x => reg _ (sphere_subset_closedBall (f i x).property))
      (fun i x y eq => emb i ((onFace i x).symm.trans (eq.trans (onFace i y)))) pole
  refine ⟨A,φ,c,normA,core,collar,faces,fun i => ?_⟩
  obtain ⟨cover,smooth,inverse,formula,-,-,-⟩ := germs i
  refine ⟨cover,smooth,inverse,fun p hp s eq => ?_⟩
  rw [(formula p hp).2,←eq,A.symm_apply_apply,agree]

/-- The handle enters a set `K` at a point where a piece mapped outside the
interior of `K` fills the rest of a neighborhood in the source. The
physical map `fm` is open at the point, and the point is mapped to a limit
of interior points of `K`. -/
theorem frequently_inside_of_abutting {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] {θ : T → X} (hθ : IsInducing θ) {fm : X → Y} {K : Set Y}
    {Ann : Set X} {s₀ : T} (openAt : ∀ U∈𝓝 (θ s₀), fm '' U∈𝓝 (fm (θ s₀)))
    (lim : fm (θ s₀)∈closure (interior K)) (nbhd : range θ ∪ Ann∈𝓝 (θ s₀))
    (out : ∀ y∈Ann, fm y∉interior K) : ∃ᶠ s in 𝓝 s₀, fm (θ s)∈interior K := by
  rw [Filter.frequently_iff]
  intro O hO
  rw [hθ.nhds_eq_comap] at hO
  obtain ⟨O',hO',sub⟩ := hO
  obtain ⟨_,⟨y,⟨yO,yN⟩,rfl⟩,inK⟩ :=
    mem_closure_iff_nhds.mp lim _ (openAt _ (inter_mem hO' nbhd))
  rcases yN with ⟨s,rfl⟩|ann
  · exact ⟨s,sub yO,inK⟩
  · exact (out y ann inK).elim

/-- The standard attachment for an immersed handle. The faces of the
handle lie in the frontiers of the inner disks `G i`, and the handle enters
the interior of `G i` at one point in the relative interior of each face.
The collar germs then satisfy the face and side conditions over the whole
closed faces, and there is a standard attachment in round normal form. -/
theorem handle_standard_attachment [NeZero m] (F G : Bool → SmoothDiskEmbedding (m+1))
    (nested : ∀ i, (G i).image⊆interior (F i).image)
    (h : RoundBall.Source (m+1) → V) (sh : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ h)
    (imm : ∀ s, Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) h s))
    (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (emb : ∀ i, Injective fun x => h (RoundBall.boundaryInclusion (m+1) (f i x)))
    (pole : Sph)
    (onFrontier : ∀ i x, h (RoundBall.boundaryInclusion (m+1) (f i x))∈frontier (G i).image)
    (inside : ∀ i, ∃ w∈interior (range (f i)),
      ∃ᶠ s in 𝓝 (RoundBall.boundaryInclusion (m+1) w), h s∈interior (G i).image) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (c : Bool → OpenPartialHomeomorph P V),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      (∀ i, φ '' range (f i)=stdCap (facePole pole i) a '' closedBall 0 1) ∧
      (∀ i, ∀ p∈(c i).source, ∀ s : RoundBall.Source (m+1),
        A s.val=(1+p.1) • (stdCap (facePole pole i) a p.2).val → c i p=h s) ∧
      (∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (c i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (c i) (c i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target) ∧
      (∀ i x, x∈closedBall (0:E) 1 → c i (0,x)∈frontier (G i).image) ∧
      (∀ i x, x∈closedBall (0:E) 1 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image) ∧
      ∃ S : CapHandle.StandardAttachment F G c, S.Round := by
  obtain ⟨A,φ,c,normA,core,collar,faces,germs⟩ :=
    handle_collar_germs h sh imm f sm inj regular apart ha ha₁ emb pole
  have cover (i : Bool) := (germs i).1
  have sc (i : Bool) := (germs i).2.1
  have sic (i : Bool) := (germs i).2.2.1
  have germ (i : Bool) := (germs i).2.2.2
  have lo : -1<a := by linarith
  have hρ := capRadius_pos lo ha₁
  have unitCollar (n : Sph) : A n.val=(φ n).val := by
    have one := collar n (r:=1) (by norm_num)
    rwa [one_smul,one_smul] at one
  -- The faces lie in the frontiers.
  have face (i : Bool) (x : E) (hx : x∈closedBall (0:E) 1) :
      c i (0,x)∈frontier (G i).image := by
    have mem : stdCap (facePole pole i) a x∈φ '' range (f i) := by
      rw [faces i]
      exact ⟨x,hx,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,eq⟩ := mem
    have key := germ i (0,x) (cover i ⟨rfl,hx⟩) (RoundBall.boundaryInclusion (m+1) (f i y)) (by
      change A (f i y).val=(1+(0:ℝ)) • (stdCap (facePole pole i) a x).val
      rw [unitCollar,eq,add_zero,one_smul])
    rw [key]
    exact onFrontier i y
  -- The side beyond each face.
  have side (i : Bool) (x : E) (hx : x∈closedBall (0:E) 1) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image := by
    obtain ⟨w,hw,fr⟩ := inside i
    let q := facePole pole i
    let e := chartAt E q
    have all : e.target=univ := chart_target q
    have back (z : E) : (capRadius a)⁻¹ • e (stdCap q a z)=z := by
      change (capRadius a)⁻¹ • e (e.symm (capRadius a • z))=z
      rw [e.right_inv (all ▸ mem_univ _),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    have wCap : φ w∈stdCap q a '' closedBall 0 1 := by
      rw [←faces i]
      exact ⟨w,interior_subset hw,rfl⟩
    obtain ⟨x₁,hx₁,eq₁⟩ := wCap
    let s₀ := RoundBall.boundaryInclusion (m+1) w
    have norm₀ : ‖s₀.val‖=1 := mem_sphere_zero_iff_norm.mp w.property
    have ne₀ : s₀.val≠0 := by
      intro z
      rw [z,norm_zero] at norm₀
      exact zero_ne_one norm₀
    have ud₀ : unitDirection s₀.val=w := by
      have one := unitDirection_radial w (r:=1) one_pos
      rwa [one_smul] at one
    let π (s : RoundBall.Source (m+1)) : P :=
      (‖s.val‖-1,(capRadius a)⁻¹ • e (φ (unitDirection s.val)))
    have π₀ : π s₀=(0,x₁) := by
      apply Prod.ext
      · change ‖s₀.val‖-1=0
        rw [norm₀,sub_self]
      · change (capRadius a)⁻¹ • e (φ (unitDirection s₀.val))=x₁
        rw [ud₀,←eq₁,back]
    have cnorm : Continuous fun s : RoundBall.Source (m+1) => ‖s.val‖ :=
      continuous_norm.comp continuous_subtype_val
    have cud : ContinuousAt (fun s : RoundBall.Source (m+1) => unitDirection s.val) s₀ :=
      ContinuousAt.comp (f := fun s : RoundBall.Source (m+1) => s.val) (g := unitDirection)
        (smooth_unitDirection ne₀).continuousAt continuous_subtype_val.continuousAt
    have src₀ : φ (unitDirection s₀.val)∈e.source := by
      rw [ud₀,←eq₁]
      exact e.map_target (all ▸ mem_univ _)
    have cang : ContinuousAt (fun s : RoundBall.Source (m+1) => e (φ (unitDirection s.val))) s₀ :=
      ContinuousAt.comp (f := fun s : RoundBall.Source (m+1) => φ (unitDirection s.val)) (g := e)
        (e.continuousAt src₀)
        (ContinuousAt.comp (f := fun s : RoundBall.Source (m+1) => unitDirection s.val) (g := φ)
          φ.continuous.continuousAt cud)
    have cont : ContinuousAt π s₀ :=
      ((cnorm.sub continuous_const).continuousAt).prodMk (cang.const_smul (capRadius a)⁻¹)
    have tend : Tendsto π (𝓝 s₀) (𝓝 ((0,x₁) : P)) := by
      have t := cont.tendsto
      rwa [π₀] at t
    have ev1 : ∀ᶠ s in 𝓝 s₀, π s∈(c i).source :=
      tend.eventually ((c i).open_source.mem_nhds (cover i ⟨rfl,hx₁⟩))
    have ev2 : ∀ᶠ s in 𝓝 s₀, 3/4≤‖s.val‖ := by
      have big : ∀ᶠ s in 𝓝 s₀, (3/4:ℝ)<‖s.val‖ :=
        cnorm.continuousAt.eventually
          (Ioi_mem_nhds (show (3/4:ℝ)<‖s₀.val‖ by rw [norm₀]; norm_num))
      exact big.mono fun _ hs => hs.le
    have ev3 : ∀ᶠ s in 𝓝 s₀, unitDirection s.val∈range (f i) :=
      cud.eventually (show range (f i)∈𝓝 (unitDirection s₀.val) by
        rw [ud₀]
        exact mem_interior_iff_mem_nhds.mp hw)
    have inside' : ∃ᶠ p in 𝓝 ((0,x₁) : P),
        p.1≤0 ∧ p.2∈closedBall (0:E) 1 ∧ c i p∈interior (G i).image := by
      apply tend.frequently
      refine (fr.and_eventually (ev1.and (ev2.and ev3))).mono ?_
      rintro s ⟨hs,src,big,⟨y,hy⟩⟩
      have cap : φ (unitDirection s.val)∈stdCap q a '' closedBall 0 1 := by
        rw [←faces i,←hy]
        exact ⟨_,⟨y,rfl⟩,rfl⟩
      obtain ⟨x₂,hx₂,eq₂⟩ := cap
      have second : (π s).2=x₂ := by
        change (capRadius a)⁻¹ • e (φ (unitDirection s.val))=x₂
        rw [←eq₂,back]
      have model : A s.val=(1+(π s).1) • (stdCap (facePole pole i) a (π s).2).val := by
        rw [second]
        change A s.val=(1+(‖s.val‖-1)) • (stdCap q a x₂).val
        rw [eq₂,show 1+(‖s.val‖-1)=‖s.val‖ by ring,←collar _ big,radial_unitDirection]
      refine ⟨?_,second ▸ hx₂,?_⟩
      · change ‖s.val‖-1≤0
        linarith [mem_closedBall_zero_iff.mp s.property]
      · rw [germ i (π s) src s model]
        exact hs
    exact (disk_side (G i) (c i) (cover i) (sc i) (sic i) (face i) hx₁ inside' x hx).mono
      fun t ht hin => ht (interior_subset hin)
  obtain ⟨S,round⟩ := CapHandle.standard_attachment_exists_round F G nested c cover sc sic face side
  exact ⟨A,φ,c,normA,core,collar,faces,germ,cover,sc,sic,face,side,S,round⟩

/-- The standard attachment for an immersed handle inside a source. The
handle is the image of the ball under an inducing map `θ`, and `fm` is the
physical map of the source. For each end there is a piece `Ann i` which
`fm` sends outside the interior of `G i`. At one point in the relative
interior of each face the map `fm` is open and the handle and `Ann i`
together fill a neighborhood. The faces lie in the frontiers of the inner
disks. The physical images of the handle and of the pieces may overlap. -/
theorem handle_standard_attachment_of_abutting [NeZero m] {M : Type*} [TopologicalSpace M]
    (F G : Bool → SmoothDiskEmbedding (m+1))
    (nested : ∀ i, (G i).image⊆interior (F i).image)
    (θ : RoundBall.Source (m+1) → M) (hθ : IsInducing θ) (fm : M → V)
    (sh : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ (fm ∘ θ))
    (imm : ∀ s, Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) (fm ∘ θ) s))
    (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (emb : ∀ i, Injective fun x => fm (θ (RoundBall.boundaryInclusion (m+1) (f i x))))
    (pole : Sph)
    (onFrontier : ∀ i x,
      fm (θ (RoundBall.boundaryInclusion (m+1) (f i x)))∈frontier (G i).image)
    (Ann : Bool → Set M) (out : ∀ i, ∀ y∈Ann i, fm y∉interior (G i).image)
    (abut : ∀ i, ∃ w∈interior (range (f i)),
      (∀ U∈𝓝 (θ (RoundBall.boundaryInclusion (m+1) w)),
        fm '' U∈𝓝 (fm (θ (RoundBall.boundaryInclusion (m+1) w)))) ∧
      range θ ∪ Ann i∈𝓝 (θ (RoundBall.boundaryInclusion (m+1) w))) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (c : Bool → OpenPartialHomeomorph P V),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      (∀ i, φ '' range (f i)=stdCap (facePole pole i) a '' closedBall 0 1) ∧
      (∀ i, ∀ p∈(c i).source, ∀ s : RoundBall.Source (m+1),
        A s.val=(1+p.1) • (stdCap (facePole pole i) a p.2).val → c i p=fm (θ s)) ∧
      (∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (c i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (c i) (c i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target) ∧
      (∀ i x, x∈closedBall (0:E) 1 → c i (0,x)∈frontier (G i).image) ∧
      (∀ i x, x∈closedBall (0:E) 1 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image) ∧
      ∃ S : CapHandle.StandardAttachment F G c, S.Round := by
  refine handle_standard_attachment F G nested (fm ∘ θ) sh imm f sm inj regular apart ha ha₁
    emb pole onFrontier fun i => ?_
  obtain ⟨w,hw,openAt,nbhd⟩ := abut i
  refine ⟨w,hw,frequently_inside_of_abutting hθ openAt ?_ nbhd (out i)⟩
  obtain ⟨y,rfl⟩ := interior_subset hw
  rw [(G i).closure_interior_image]
  exact (G i).isClosed_image.frontier_subset (onFrontier i y)

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion

section AxiomCheck
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion
#print axioms smooth_extension
#print axioms immersion_extension
#print axioms transversal_increase
#print axioms ball_side
#print axioms disk_side
#print axioms handle_collar_germs
#print axioms frequently_inside_of_abutting
#print axioms handle_standard_attachment
#print axioms handle_standard_attachment_of_abutting
end AxiomCheck
