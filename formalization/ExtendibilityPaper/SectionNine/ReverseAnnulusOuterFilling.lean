import ExtendibilityPaper.SectionNine.FilledDiskExteriorOneSided
import ExtendibilityPaper.Geometry.RawFamilyNormalCollarAssembly
import ExtendibilityPaper.Geometry.RoundAnnulusTame
import ExtendibilityPaper.Geometry.RoundBallTame
import ExtendibilityPaper.Geometry.SmoothDiskInverse
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed
import ExtendibilityPaper.Geometry.WorkingCollarChart

/-! The ball `ABCDE` of Proposition 9.12 (Section 9).

`K` is a smooth embedded disk and `A` is an injective immersion of the
product annulus `S × [0,1]`, tame at radius `R`. The face `S × {0}` of `A`
is the boundary sphere of `K`, as a set, and `A` does not meet the interior
of `K`. No relation between the parametrization of `∂K` by `K` and by `A` is
assumed, and no collar of `K` is assumed to match `A`.

The union `K ∪ A` is the image of a smooth embedded disk `F` whose boundary
sphere is the face `S × {1}` of `A`, and `F` is a tame region at the same
radius `R`.

The disk `F` is `exists_one_sided_occupied_filling`: an ambient
diffeomorphism moves the face `S × {0}` of `A` to the face `S × {1}`, and
`F` is `K` followed by it. That theorem uses only the injective immersion `A`.

Tameness of `F` is transferred from the face `S × {1}` of `A`, and it uses
the inward collar of `A` only. The definition `ImmersedRegion.IsTame` asks
for a unit normal, the curvature bound, and an inward normal collar of depth
`R` in the source; it does not ask for an embedded tube on the outer side of
the boundary, and none is used or produced here.

* The two parametrizations of the outer sphere, by `F` and by `A`, differ by
  a smooth map `ρ` of the sphere (`exists_outer_mark`). It is the angular
  coordinate of the slice `S × {1}` on an ambient neighborhood, applied to
  the boundary map of `F`.
* The normal of `F` is the normal of `A` on its face `S × {1}` after `ρ`.
  Orthogonality and the curvature bound at `R` follow from the chain rule
  (`transferredNormal`, `transferredNormal_curvature`).
* The inward ray of `F` from a boundary point, of depth `t < R`, is the
  image under `A` of the collar of `A`. So it lies in the image of `F`, and
  its lift to the source of `F` is the inverse of `F` on it. The lift is an
  open embedding of the half-open strip `S × [0,R)`: its image is the
  preimage under `F` of an open set, because the collar of the face
  `S × {1}` of `A` does not meet `K` (`lift_isOpenEmbedding`). The collar of
  `F` of depth exactly `R` is then `normalCollarOfOpenLift`, in which the
  smoothness of the inverse is derived from the curvature bound.

The two-sided embedding convention of Section 5 is therefore not needed for
`A` in this step. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling
open ExtendibilityPaper.Geometry ImmersedRegion ImmersedRegion.InnerNormalCollar
variable {d : ℕ} [NeZero d]

/-! ### The two faces of the annulus -/

theorem boundaryMap_inl
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (haB : A.boundary = RoundAnnulus.boundary d)
    (n : RoundBall.Boundary d) : A.boundaryMap (Sum.inl n) = A.map (n,0) := by
  change A.map (A.boundary.inclusion (Sum.inl n)) = _
  rw [haB]
  rfl

theorem boundaryMap_inr
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (haB : A.boundary = RoundAnnulus.boundary d)
    (n : RoundBall.Boundary d) : A.boundaryMap (Sum.inr n) = A.map (n,1) := by
  change A.map (A.boundary.inclusion (Sum.inr n)) = _
  rw [haB]
  rfl

theorem inclusion_inl
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (haB : A.boundary = RoundAnnulus.boundary d)
    (n : RoundBall.Boundary d) : A.boundary.inclusion (Sum.inl n) = (n,0) := by
  rw [haB]
  rfl

/-- The disk meets the annulus only in the inner face. -/
theorem seam (K : SmoothDiskEmbedding d)
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (insideFace : range K.boundaryMap = range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map)) :
    K.image ∩ range A.map ⊆ range (fun n : RoundBall.Boundary d => A.map (n,0)) := by
  rintro x ⟨hK,hA⟩
  rw [←insideFace]
  by_contra hb
  exact Set.disjoint_left.mp adjacent (K.image_diff_boundary_subset_interior ⟨hK,hb⟩) hA

/-! ### The change of marking of the outer sphere -/

/-- The boundary map of a disk whose boundary sphere is the outer face of
the annulus is the outer face after a smooth bijection of the sphere. -/
theorem exists_outer_mark
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (injA : Injective A.map) (G : SmoothDiskEmbedding d)
    (hout : range G.boundaryMap = range (fun n : RoundBall.Boundary d => A.map (n,1))) :
    ∃ ρ : RoundBall.Boundary d → RoundBall.Boundary d,
      ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ ρ ∧ Bijective ρ ∧
      ∀ n, A.map (ρ n,1) = G.boundaryMap n := by
  obtain ⟨U,π,_,hBU,hπ,hπb⟩ := FilledDiskExterior.exists_slice_retraction A injA 1
  have hmem (n : RoundBall.Boundary d) :
      G.boundaryMap n ∈ range (fun m : RoundBall.Boundary d => A.map (m,1)) := by
    rw [←hout]
    exact mem_range_self n
  have hρ (n : RoundBall.Boundary d) : A.map (π (G.boundaryMap n),1) = G.boundaryMap n := by
    obtain ⟨m,hm⟩ := hmem n
    rw [←hm]
    exact congrArg (fun k : RoundBall.Boundary d => A.map (k,1)) (hπb m)
  refine ⟨fun n => π (G.boundaryMap n),
    hπ.comp_contMDiff G.boundaryMap.contMDiff (fun n => hBU (hmem n)),⟨?_,?_⟩,hρ⟩
  · intro n m h
    apply G.boundaryMap_injective
    rw [←hρ n,←hρ m]
    exact congrArg (fun k : RoundBall.Boundary d => A.map (k,1)) h
  · intro m
    have hm : A.map (m,1) ∈ range G.boundaryMap := by
      rw [hout]
      exact ⟨m,rfl⟩
    obtain ⟨n,hn⟩ := hm
    refine ⟨n,?_⟩
    have h := injA ((hρ n).trans hn)
    exact congrArg Prod.fst h

/-! ### Transfer of the normal and of the curvature bound -/

section Transfer
variable
    {A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)}
    {G : SmoothDiskEmbedding d}
  (θ : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), RoundAnnulus.Boundary d⟯)
  (mark : ∀ n, A.boundaryMap (θ n) = G.boundaryMap n)

include mark in
/-- The derivative of the boundary map of the disk is the derivative of the
boundary map of the annulus after the change of marking. -/
theorem boundaryDerivative_eq (x : RoundBall.Boundary d) (v : TangentSpace (𝓡 (d-1)) x) :
    G.toImmersedRegion.boundaryDerivative x v =
      A.boundaryDerivative (θ x) (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) θ x v) := by
  have hfun : (G.toImmersedRegion.boundaryMap : RoundBall.Boundary d → Ambient d) =
      A.boundaryMap ∘ θ := funext fun n => (mark n).symm
  change mfderiv (𝓡 (d-1)) (𝓡 d) (G.toImmersedRegion.boundaryMap :
    RoundBall.Boundary d → Ambient d) x v = _
  rw [hfun,mfderiv_comp x (A.boundaryMap.contMDiff.mdifferentiable (by simp) (θ x))
    (θ.contMDiff.mdifferentiable (by simp) x)]
  rfl

/-- The normal of the annulus on the outer sphere, in the marking of the
disk. -/
def transferredNormal (ν : A.UnitNormal) : G.toImmersedRegion.UnitNormal where
  map := ν.map.comp θ
  norm_one x := ν.norm_one (θ x)
  orthogonal x v := by
    rw [boundaryDerivative_eq θ mark x v]
    exact ν.orthogonal (θ x) _

@[simp] theorem transferredNormal_map (ν : A.UnitNormal) (x : RoundBall.Boundary d) :
    (transferredNormal θ mark ν).map x = ν.map (θ x) := rfl

/-- The curvature bound is transferred at the same radius. -/
theorem transferredNormal_curvature (ν : A.UnitNormal) {R : ℝ} (hc : A.CurvatureBound ν R) :
    G.toImmersedRegion.CurvatureBound (transferredNormal θ mark ν) R := by
  intro x v
  rw [boundaryDerivative_eq θ mark x v]
  have hn : (transferredNormal θ mark ν).derivative x v =
      ν.derivative (θ x) (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) θ x v) := by
    change mfderiv (𝓡 (d-1)) (𝓡 d) (ν.map ∘ θ) x v = _
    rw [mfderiv_comp x (ν.map.contMDiff.mdifferentiable (by simp) (θ x))
      (θ.contMDiff.mdifferentiable (by simp) x)]
    rfl
  rw [hn]
  exact hc (θ x) _

end Transfer

/-! ### The inward rays of the disk and their lift -/

section Lift
variable
    {A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)}
    {G : SmoothDiskEmbedding d} {R : ℝ}
  (θ : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), RoundAnnulus.Boundary d⟯)
  (mark : ∀ n, A.boundaryMap (θ n) = G.boundaryMap n)
  {ν : A.UnitNormal} (u : A.InnerNormalCollar ν R)

/-- The inward ray of the disk in the transferred normal. -/
def ray (ν : A.UnitNormal) (p : RoundBall.Boundary d × ℝ) : Ambient d :=
  G.boundaryMap p.1 - p.2 • (transferredNormal θ mark ν).map p.1

/-- The lift of the inward rays to the source of the disk. -/
def lift (ν : A.UnitNormal) (p : RoundBall.Boundary d × ℝ) : RoundBall.Source d :=
  Function.invFun G.map (ray θ mark ν p)

include u in
/-- In the collar of the annulus the ray is the image of the collar. -/
theorem ray_eq_collar (p : RoundBall.Boundary d × EuclideanHalfSpace 1)
    (hp : collarParameter p < R) :
    ray θ mark ν (p.1,collarParameter p) = A.map (u.chart (θ p.1,p.2)) := by
  have hs : (θ p.1,p.2) ∈ u.chart.source := by
    rw [u.source_eq]
    exact hp
  rw [u.normal_formula _ hs,mark]
  rfl

include u in
theorem ray_mem_range (n : RoundBall.Boundary d) {t : ℝ} (ht : t ∈ Ico 0 R) :
    ray θ mark ν (n,t) ∈ range A.map := by
  have hpar : collarParameter (n,WorkingCollar.inwardHalf t) = t := max_eq_right ht.1
  have h := ray_eq_collar θ mark u (n,WorkingCollar.inwardHalf t) (by rw [hpar]; exact ht.2)
  rw [hpar] at h
  exact ⟨_,h.symm⟩

include u in
/-- The lift is mapped by the disk onto the ray. -/
theorem map_lift (inside : range A.map ⊆ G.image) (n : RoundBall.Boundary d) {t : ℝ}
    (ht : t ∈ Ico 0 R) : G.map (lift θ mark ν (n,t)) = ray θ mark ν (n,t) :=
  Function.invFun_eq (inside (ray_mem_range θ mark u n ht))

include u in
theorem lift_zero (hR : 0 < R) (inside : range A.map ⊆ G.image) (n : RoundBall.Boundary d) :
    lift θ mark ν (n,0) = G.toImmersedRegion.boundary.inclusion n := by
  apply G.injective
  rw [map_lift θ mark u inside n ⟨le_rfl,hR⟩]
  change G.boundaryMap n - (0 : ℝ) • _ = G.boundaryMap n
  rw [zero_smul,sub_zero]

theorem contMDiff_ray (ν : A.UnitNormal) :
    ContMDiff ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ (ray (G:=G) θ mark ν) :=
  (G.boundaryMap.contMDiff.comp contMDiff_fst).sub
    (contMDiff_snd.smul ((transferredNormal θ mark ν).map.contMDiff.comp contMDiff_fst))

include u in
theorem contMDiffOn_lift (inside : range A.map ⊆ G.image) :
    ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ (lift (G:=G) θ mark ν)
      (univ ×ˢ Ico 0 R) := by
  apply G.contMDiffOn_of_map_comp ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ))
  exact (contMDiff_ray θ mark ν).contMDiffOn.congr
    (fun p hp => map_lift θ mark u inside p.1 hp.2)

include u in
/-- The lift on the half-open strip of depth `R` is an open embedding into
the source of the disk. The disk is the union of a closed set `C` and the
annulus, and `C` meets the annulus only in its inner face. -/
theorem lift_isOpenEmbedding (haB : A.boundary = RoundAnnulus.boundary d) (injA : Injective A.map)
    (hR : 0 < R) (ρ : RoundBall.Boundary d → RoundBall.Boundary d) (hρ : Surjective ρ)
    (hθ : ∀ n, θ n = Sum.inr (ρ n)) (injθ : Injective θ)
    {C : Set (Ambient d)} (hC : IsClosed C) (hG : G.image = C ∪ range A.map)
    (hseam : C ∩ range A.map ⊆ range (fun n : RoundBall.Boundary d => A.map (n,0))) :
    IsOpenEmbedding ((normalLiftSource (N:=RoundBall.Boundary d) R).domRestrict
      (normalLiftForward (lift (G:=G) θ mark ν))) := by
  have inside : range A.map ⊆ G.image := hG ▸ subset_union_right
  let Src := normalLiftSource (N:=RoundBall.Boundary d) R
  let Φ : ↥Src → RoundBall.Source d := Src.domRestrict (normalLiftForward (lift (G:=G) θ mark ν))
  have hsrc (p : ↥Src) : (θ p.val.1,p.val.2) ∈ u.chart.source := by
    rw [u.source_eq]
    exact p.property
  let j : ↥Src → ↥u.chart.source := fun p => ⟨(θ p.val.1,p.val.2),hsrc p⟩
  let Ψ : ↥Src → Ambient d := fun p => A.map (u.chart (θ p.val.1,p.val.2))
  have hΦ (p : ↥Src) : G.map (Φ p) = Ψ p := by
    change G.map (lift θ mark ν (p.val.1,collarParameter p.val)) = _
    rw [map_lift θ mark u inside p.val.1 ⟨collarParameter_nonneg p.val,p.property⟩,
      ray_eq_collar θ mark u p.val p.property]
  -- The physical map of the collar is an embedding.
  have embθ : IsEmbedding (θ : RoundBall.Boundary d → RoundAnnulus.Boundary d) :=
    (θ.contMDiff.continuous.isClosedEmbedding injθ).isEmbedding
  have embj : IsEmbedding j := by
    have hpair : IsEmbedding (fun p : ↥Src => ((θ p.val.1,p.val.2) :
        RoundAnnulus.Boundary d × EuclideanHalfSpace 1)) :=
      (embθ.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
    exact hpair.codRestrict _ hsrc
  have embA : IsEmbedding A.map :=
    (A.map.contMDiff.continuous.isClosedEmbedding injA).isEmbedding
  have embΨ : IsEmbedding Ψ :=
    embA.comp (u.chart.isOpenEmbedding_restrict.isEmbedding.comp embj)
  have embG : IsEmbedding G.map := G.isClosedEmbedding_map.isEmbedding
  have embΦ : IsEmbedding Φ := by
    apply (IsEmbedding.of_comp_iff embG).mp
    have hcomp : (G.map : RoundBall.Source d → Ambient d) ∘ Φ = Ψ := funext hΦ
    rw [hcomp]
    exact embΨ
  -- The image of the collar in the source of the annulus.
  let O : Set (RoundAnnulus.Boundary d × EuclideanHalfSpace 1) :=
    u.chart.source ∩ Prod.fst ⁻¹' range Sum.inr
  have hO : IsOpen O := u.chart.open_source.inter (isOpen_range_inr.preimage continuous_fst)
  let T : Set (RoundAnnulus.Source d) := u.chart '' O
  have hT : IsOpen T := u.chart.isOpen_image_of_subset_source hO inter_subset_left
  have rangeΨ : range Ψ = A.map '' T := by
    apply Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      exact ⟨_,⟨_,⟨hsrc p,⟨ρ p.val.1,(hθ p.val.1).symm⟩⟩,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨q,⟨hq,⟨m,hm⟩⟩,rfl⟩,rfl⟩
      obtain ⟨n,rfl⟩ := hρ m
      have hpar : collarParameter ((n,q.2) : RoundBall.Boundary d × EuclideanHalfSpace 1) < R := by
        have h := hq
        rw [u.source_eq] at h
        exact h
      refine ⟨⟨(n,q.2),hpar⟩,?_⟩
      change A.map (u.chart (θ n,q.2)) = A.map (u.chart q)
      rw [hθ n,hm]
  -- The collar of the outer face does not meet `C`.
  have away {q : RoundAnnulus.Source d} (hq : q ∈ T) : A.map q ∉ C := by
    intro hc
    obtain ⟨n,hn⟩ := hseam ⟨hc,mem_range_self q⟩
    have hqn : q = (n,0) := (injA hn).symm
    obtain ⟨q',⟨hq',⟨m,hm⟩⟩,rfl⟩ := hq
    have hzero : ((Sum.inl n,0) : RoundAnnulus.Boundary d × EuclideanHalfSpace 1) ∈
        u.chart.source := by
      rw [u.source_eq]
      exact hR
    have hsame : u.chart q' = u.chart (Sum.inl n,0) := by
      rw [hqn,u.boundary_eq,inclusion_inl A haB]
    have heq := u.chart.injOn hq' hzero hsame
    have hfst : q'.1 = Sum.inl n := congrArg Prod.fst heq
    rw [←hm] at hfst
    exact Sum.inr_ne_inl hfst
  obtain ⟨W,hW,hWT⟩ := (embA.isInducing.isOpen_iff).mp hT
  have rangeΦ : range Φ = G.map ⁻¹' (W ∩ Cᶜ) := by
    apply Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      have hp : Ψ p ∈ A.map '' T := rangeΨ ▸ mem_range_self p
      obtain ⟨q,hq,hqp⟩ := hp
      change G.map (Φ p) ∈ W ∩ Cᶜ
      rw [hΦ p,←hqp]
      exact ⟨by
        have : q ∈ A.map ⁻¹' W := hWT ▸ hq
        exact this,away hq⟩
    · rintro z ⟨hzW,hzC⟩
      have hz : G.map z ∈ C ∪ range A.map := hG ▸ (mem_range_self z : G.map z ∈ G.image)
      obtain hz | ⟨q,hq⟩ := hz
      · exact (hzC hz).elim
      · have hqT : q ∈ T := by
          rw [←hWT]
          change A.map q ∈ W
          rw [hq]
          exact hzW
        have hmem : A.map q ∈ range Ψ := rangeΨ ▸ mem_image_of_mem _ hqT
        obtain ⟨p,hp⟩ := hmem
        refine ⟨p,G.injective ?_⟩
        rw [hΦ p,hp,hq]
  refine ⟨embΦ,?_⟩
  rw [rangeΦ]
  exact (hW.inter hC.isOpen_compl).preimage G.map.contMDiff.continuous

end Lift

/-! ### Tameness of the filled disk -/

/-- A smooth disk which is the union of a closed set and a tame product
annulus, with the outer face of the annulus as its boundary sphere, is tame
at the radius of the annulus. The closed set meets the annulus only in the
inner face. Only the inward collar of the annulus is used. -/
theorem isTame_of_outer_annulus
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (haB : A.boundary = RoundAnnulus.boundary d)
    (injA : Injective A.map) {R : ℝ} (tameA : A.IsTame R) (G : SmoothDiskEmbedding d)
    (hout : range G.boundaryMap = range (fun n : RoundBall.Boundary d => A.map (n,1)))
    {C : Set (Ambient d)} (hC : IsClosed C) (hG : G.image = C ∪ range A.map)
    (hseam : C ∩ range A.map ⊆ range (fun n : RoundBall.Boundary d => A.map (n,0))) :
    G.toImmersedRegion.IsTame R := by
  obtain ⟨hR,ν,hc,⟨u⟩⟩ := tameA
  obtain ⟨ρ,hρs,hρb,hρ⟩ := exists_outer_mark A injA G hout
  let θ : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), RoundAnnulus.Boundary d⟯ :=
    ⟨fun n => Sum.inr (ρ n),ContMDiff.inr.comp hρs⟩
  have hθ (n : RoundBall.Boundary d) : θ n = Sum.inr (ρ n) := rfl
  have mark (n : RoundBall.Boundary d) : A.boundaryMap (θ n) = G.boundaryMap n := by
    rw [hθ,boundaryMap_inr A haB]
    exact hρ n
  have injθ : Injective θ := fun n m h => hρb.injective (Sum.inr_injective h)
  have inside : range A.map ⊆ G.image := hG ▸ subset_union_right
  have hopen := lift_isOpenEmbedding θ mark u haB injA hR ρ hρb.surjective hθ injθ hC hG hseam
  refine ⟨hR,transferredNormal θ mark ν,transferredNormal_curvature θ mark ν hc,
    ⟨(RoundBall.collar (d:=d) 0 1 one_pos).normalCollarOfOpenLift R (lift θ mark ν) hopen
      G.toImmersedRegion (transferredNormal θ mark ν) (transferredNormal_curvature θ mark ν hc)
      hR le_rfl (contMDiffOn_lift θ mark u inside) (lift_zero θ mark u hR inside)
      (fun n t ht => map_lift θ mark u inside n ht)⟩⟩

/-- **The ball `ABCDE` of Proposition 9.12.** The union of the smooth disk
`K` and the tame product annulus `A` attached along `∂K` from outside is a
smooth embedded disk. Its boundary sphere is the outer face of `A`, and it
is a tame region at the radius of `A`. -/
theorem exists_tame_outer_filling (K : SmoothDiskEmbedding d)
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (haB : A.boundary = RoundAnnulus.boundary d) (injA : Injective A.map) {R : ℝ}
    (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap = range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map)) :
    ∃ F : SmoothDiskEmbedding d, F.image = K.image ∪ range A.map ∧
      range F.boundaryMap = range (fun z : RoundBall.Boundary d => A.map (z,1)) ∧
      F.toImmersedRegion.IsTame R := by
  obtain ⟨F,hout,hF⟩ :=
    FilledDiskExterior.exists_one_sided_occupied_filling A injA K insideFace adjacent
  exact ⟨F,hF,hout,isTame_of_outer_annulus A haB injA tameA F hout K.isClosed_image hF
    (seam K A insideFace adjacent)⟩

/-- The same disk in the form of the hypotheses `tame`, `inside`, `outer` of
`ReversePhysical.manuscript_reverse_extendible`. -/
theorem exists_manuscript_outer_ball (K : SmoothDiskEmbedding d)
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (haB : A.boundary = RoundAnnulus.boundary d) (injA : Injective A.map) {R : ℝ}
    (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap = range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map)) :
    ∃ F : SmoothDiskEmbedding d, F.toImmersedRegion.IsTame R ∧ range A.map ⊆ F.image ∧
      range F.boundaryMap = range (fun z : RoundBall.Boundary d => A.map (z,1)) ∧
      K.image ⊆ F.image := by
  obtain ⟨F,hF,hout,tame⟩ := exists_tame_outer_filling K A haB injA tameA insideFace adjacent
  exact ⟨F,tame,hF ▸ subset_union_right,hout,hF ▸ subset_union_left⟩

end ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.exists_outer_mark,
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.transferredNormal,
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.transferredNormal_curvature,
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.lift_isOpenEmbedding,
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.isTame_of_outer_annulus,
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.exists_tame_outer_filling,
      ``ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling.exists_manuscript_outer_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
