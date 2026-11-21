import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostSeam
import ExtendibilityPaper.Geometry.SelectedWitness

/-! # The working completion of the old host in physical space

The working completion of the old host adds an exterior strip of width `a`
over each of its three boundary spheres. For any unit normal of the host with
an inward collar, the completed physical map is explicit on the strips: over
`∂(O j)` the point at exterior depth `-t` is the point of signed normal height
`t ≤ 0` inside the disk, and over the outer sphere it is `c + (L - t) • x`.

If `a` is below the tame radius of the disks, the completed map is injective
on the whole completion: the host, the two strips inside the disks and the
strip outside the ball are pairwise disjoint and each is embedded. Hence every
witness region of the host is embedded, whatever boundary labels are fixed.

The images are computed. The visible region is the host. The selected witness
with the outer sphere fixed stays in the closed ball and within the witness
width of the two disk boundaries. The selected witness with the seam fixed is
the open ball of radius `L + w` minus the two open disks. The whole completion
lies in the closed ball of radius `L + a`.

The inward collar of the outer sphere of depth `κ` is the round shell
`closedBall c L \ closedBall c (L - κ)`. The disks lie in the closed ball of
radius `L - δ`, so the shell misses the `w`-neighborhood of both disks as soon
as `κ + w ≤ δ`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ImmersedRegion WorkingCollar

variable {d : ℕ} [NeZero d] {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

/-- The enclosure margin in radial form: both disks lie in the closed ball of
radius `L - δ`. -/
theorem Placement.image_subset_closedBall_sub (P : Placement O c L R δ) (j : Bool) :
    (O j).image ⊆ closedBall c (L-δ) := by
  intro y hy
  by_contra far
  rw [mem_closedBall,not_le,dist_eq_norm] at far
  obtain ⟨e,he,rep⟩ : ∃ e : Ambient d, ‖e‖=1 ∧ y-c=‖y-c‖ • e := by
    by_cases h : y-c=0
    · exact ⟨RoundBall.e0 d,RoundBall.norm_e0 d,by rw [h,norm_zero,zero_smul]⟩
    · have pos : 0 < ‖y-c‖ := norm_pos_iff.mpr h
      refine ⟨‖y-c‖⁻¹ • (y-c),?_,?_⟩
      · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pos.ne']
      · rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  let s := (max (L-‖y-c‖) 0+δ)/2
  have s₁ : s < δ := by
    have : max (L-‖y-c‖) 0 < δ := max_lt (by linarith) P.gap_pos
    dsimp [s]
    linarith
  have s₂ : L-‖y-c‖ < s := by
    have h0 := le_max_left (L-‖y-c‖) 0
    have h1 := le_max_right (L-‖y-c‖) 0
    have : max (L-‖y-c‖) 0 < δ := max_lt (by linarith) P.gap_pos
    dsimp [s]
    linarith
  have s₀ : 0 < s := by
    have h1 := le_max_right (L-‖y-c‖) 0
    dsimp [s]
    linarith [P.gap_pos]
  have near : y+s • e ∈ thickening δ (O j).image := by
    refine mem_thickening_iff.mpr ⟨y,hy,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_of_nonneg s₀.le]
    exact s₁
  have inside := mem_closedBall.mp (P.enclosed j near)
  have eq : y+s • e-c=(‖y-c‖+s) • e := by
    rw [add_smul,←rep]
    abel
  rw [dist_eq_norm,eq,norm_smul,he,mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖y-c‖+s)] at inside
  linarith

/-- The `w`-neighborhood of either disk lies in the ball of radius `L - δ + w`. -/
theorem Placement.thickening_subset_ball (P : Placement O c L R δ) (j : Bool) (w : ℝ) :
    thickening w (O j).image ⊆ ball c (L-δ+w) := by
  intro z hz
  obtain ⟨y,hy,hzy⟩ := mem_thickening_iff.mp hz
  have inner := mem_closedBall.mp (P.image_subset_closedBall_sub j hy)
  rw [mem_ball]
  linarith [dist_triangle z y c]

/-- A round shell of depth `κ` at the outer sphere misses the
`w`-neighborhood of both disks when `κ + w ≤ δ`. -/
theorem Placement.outer_shell_disjoint (P : Placement O c L R δ) (j : Bool) {κ w : ℝ}
    (fit : κ+w ≤ δ) :
    Disjoint (closedBall c L \ closedBall c (L-κ)) (thickening w (O j).image) := by
  apply disjoint_left.mpr
  rintro z ⟨_,out⟩ near
  apply out
  have h := mem_ball.mp (P.thickening_subset_ball j w near)
  rw [mem_closedBall]
  linarith

section
variable (P : Placement O c L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)})

/-- **The exterior strip over a hole** runs inside the disk: exterior depth
`-t` over the sphere parameter `y` is signed normal height `t ≤ 0`. -/
theorem extendedMap_outer_hole :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (a : ℝ) (j : Bool) (ν : (O j).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
      (tube : InjOn (WorkingCollar.normalTube (O j).toImmersedRegion ν) (univ ×ˢ Ioo (-r) r))
      (y : RoundBall.Boundary d) (t : Icc (-a) 0),
      extendedMap A.immersedRegion n' a
          (outer A.immersedRegion.boundary a (holeLabel P A edge j y,t))=
        (O j).normalRay ((O j).outwardNormal ν hr tube) y t.val := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a j ν r hr tube y t
  rw [extendedMap_outer]
  change (O j).boundaryMap y-t.val • n'.map (holeLabel P A edge j y)=_
  rw [normal_holeLabel P A edge v hτ j ν hr tube y,smul_neg,sub_neg_eq_add]
  rfl

/-- **The exterior strip over the outer sphere** is radial: exterior depth
`-t` over `y` is the point `c + (L - t) • y`. -/
theorem extendedMap_outer_outer :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (a : ℝ) (y : RoundBall.Boundary d) (t : Icc (-a) 0),
      extendedMap A.immersedRegion n' a
          (outer A.immersedRegion.boundary a (outerLabel P A edge y,t))=
        c+(L-t.val) • (y : Ambient d) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a y t
  rw [extendedMap_outer]
  change c+L • (y : Ambient d)-t.val • n'.map (outerLabel P A edge y)=_
  rw [normal_outerLabel P A edge v hτ y,sub_smul]
  abel

/-- A point of the completion is an original point, a strictly exterior
point over a hole, or a strictly exterior point over the outer sphere. -/
theorem completion_cases :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ (a : ℝ) (z : Completion A.immersedRegion.boundary a),
      (∃ x, z=original A.immersedRegion.boundary a x) ∨
      (∃ (j : Bool) (y : RoundBall.Boundary d) (t : Icc (-a) 0), t.val < 0 ∧
        z=outer A.immersedRegion.boundary a (holeLabel P A edge j y,t)) ∨
      ∃ (y : RoundBall.Boundary d) (t : Icc (-a) 0), t.val < 0 ∧
        z=outer A.immersedRegion.boundary a (outerLabel P A edge y,t) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro a z
  obtain ⟨w,rfl⟩ := cover_surjective A.immersedRegion.boundary a z
  rcases w with x|⟨s,t⟩
  · exact Or.inl ⟨x,rfl⟩
  · by_cases h0 : t.val=0
    · exact Or.inl ⟨A.immersedRegion.boundary.inclusion s,
        ((original_eq_outer_iff A.immersedRegion.boundary a _ (s,t)).mpr ⟨rfl,h0⟩).symm⟩
    · have neg : t.val < 0 := lt_of_le_of_ne t.property.2 h0
      rcases range_labels_cover P A edge s with ⟨y,rfl⟩|⟨j,y,rfl⟩
      · exact Or.inr (Or.inr ⟨y,t,neg,rfl⟩)
      · exact Or.inr (Or.inl ⟨j,y,t,neg,rfl⟩)

/-- An exterior point over a hole lies in the disk. A strictly exterior one
lies in its interior. -/
theorem outer_hole_mem :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a : ℝ}, a < R → ∀ (j : Bool) (y : RoundBall.Boundary d) (t : Icc (-a) 0),
      extendedMap A.immersedRegion n' a
          (outer A.immersedRegion.boundary a (holeLabel P A edge j y,t)) ∈ (O j).image ∧
        dist (extendedMap A.immersedRegion n' a
          (outer A.immersedRegion.boundary a (holeLabel P A edge j y,t))) ((O j).boundaryMap y)=
            -t.val ∧
        (t.val < 0 → extendedMap A.immersedRegion n' a
          (outer A.immersedRegion.boundary a (holeLabel P A edge j y,t)) ∈ interior (O j).image) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a haR j y t
  obtain ⟨hR,ν,_,tube⟩ := P.tame j
  have small : |t.val| < R := by
    rw [abs_of_nonpos t.property.2]
    linarith [t.property.1]
  rw [extendedMap_outer_hole P A edge v hτ a j ν hR tube y t]
  refine ⟨((O j).outwardNormal_mem_image_iff ν hR tube y small).mpr t.property.2,?_,
    fun neg => ((O j).outwardNormal_mem_interior_iff ν hR tube y small).mpr neg⟩
  exact ((O j).toImmersedRegion.normalTube_dist _ y t.val).trans (abs_of_nonpos t.property.2)

/-- An exterior point over the outer sphere at depth `-t` is at distance
`L - t` from the centre. -/
theorem outer_outer_dist :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (a : ℝ) (y : RoundBall.Boundary d) (t : Icc (-a) 0),
      dist (extendedMap A.immersedRegion n' a
        (outer A.immersedRegion.boundary a (outerLabel P A edge y,t))) c=L-t.val := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a y t
  rw [extendedMap_outer_outer P A edge v hτ a y t,dist_eq_norm,add_sub_cancel_left,norm_smul,
    mem_sphere_zero_iff_norm.mp y.property,mul_one,
    Real.norm_of_nonneg (by linarith [t.property.2,P.radius_pos])]

include P edge in
/-- **The completed physical map of the old host is injective** when the
completion width is below the tame radius of the disks. The exterior strips
neither meet the host nor each other. -/
theorem extendedMap_injective :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a : ℝ}, a < R → Injective (extendedMap A.immersedRegion n' a) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a haR z z' h
  have hL := P.radius_pos
  have Fo (x : ↥(oldHost O c L)) :
      extendedMap A.immersedRegion n' a (original A.immersedRegion.boundary a x)=x.val :=
    extendedMap_original _ _ _ _
  have Fh (j : Bool) (y : RoundBall.Boundary d) (t : Icc (-a) 0) (ht : t.val < 0) :=
    (outer_hole_mem P A edge v hτ haR j y t).2.2 ht
  have Fs (y : RoundBall.Boundary d) (t : Icc (-a) 0) (ht : t.val < 0) :
      L < dist (extendedMap A.immersedRegion n' a
        (outer A.immersedRegion.boundary a (outerLabel P A edge y,t))) c := by
    rw [outer_outer_dist P A edge v hτ a y t]
    linarith
  have inBall (j : Bool) {p : Ambient d} (hp : p ∈ interior (O j).image) : dist p c < L :=
    mem_ball.mp (P.image_subset_ball j (interior_subset hp))
  have inHost (x : ↥(oldHost O c L)) : dist x.val c ≤ L := mem_closedBall.mp x.property.1
  rcases completion_cases P A edge a z with ⟨x,rfl⟩|⟨j,y,t,ht,rfl⟩|⟨y,t,ht,rfl⟩ <;>
    rcases completion_cases P A edge a z' with ⟨x',rfl⟩|⟨j',y',t',ht',rfl⟩|⟨y',t',ht',rfl⟩
  · rw [Fo,Fo] at h
    exact congrArg _ (Subtype.ext h)
  · exfalso
    have m := Fh j' y' t' ht'
    rw [←h,Fo] at m
    exact x.property.2 (mem_iUnion.mpr ⟨j',m⟩)
  · exfalso
    have m := Fs y' t' ht'
    rw [←h,Fo] at m
    linarith [inHost x]
  · exfalso
    have m := Fh j y t ht
    rw [h,Fo] at m
    exact x'.property.2 (mem_iUnion.mpr ⟨j,m⟩)
  · have m := Fh j y t ht
    have m' := Fh j' y' t' ht'
    rw [h] at m
    have jj : j=j' := by
      by_contra ne
      cases j <;> cases j'
      · exact ne rfl
      · exact P.disjoint_images (interior_subset m) (interior_subset m')
      · exact P.disjoint_images (interior_subset m') (interior_subset m)
      · exact ne rfl
    subst jj
    obtain ⟨hR,ν,_,tube⟩ := P.tame j
    rw [extendedMap_outer_hole P A edge v hτ a j ν hR tube,
      extendedMap_outer_hole P A edge v hτ a j ν hR tube] at h
    have mem (q : RoundBall.Boundary d) (s : Icc (-a) 0) :
        (q,s.val) ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-R) R :=
      ⟨mem_univ _,by linarith [s.property.1],by linarith [s.property.2]⟩
    have he : WorkingCollar.normalTube (O j).toImmersedRegion ((O j).outwardNormal ν hR tube)
        (y,t.val)=WorkingCollar.normalTube (O j).toImmersedRegion
          ((O j).outwardNormal ν hR tube) (y',t'.val) := h
    have inj := (O j).outwardNormal_normalTube_injOn ν hR tube (mem y t) (mem y' t') he
    have h1 : y=y' := congrArg Prod.fst inj
    have h2 : t=t' := Subtype.ext (congrArg Prod.snd inj)
    rw [h1,h2]
  · exfalso
    have m := Fh j y t ht
    have s := Fs y' t' ht'
    rw [←h] at s
    linarith [inBall j m]
  · exfalso
    have m := Fs y t ht
    rw [h,Fo] at m
    linarith [inHost x']
  · exfalso
    have m := Fh j' y' t' ht'
    have s := Fs y t ht
    rw [h] at s
    linarith [inBall j' m]
  · rw [extendedMap_outer_outer P A edge v hτ a y t,
      extendedMap_outer_outer P A edge v hτ a y' t'] at h
    have scaled : (L-t.val) • (y : Ambient d)=(L-t'.val) • (y' : Ambient d) := add_left_cancel h
    have ny : ‖(y : Ambient d)‖=1 := mem_sphere_zero_iff_norm.mp y.property
    have ny' : ‖(y' : Ambient d)‖=1 := mem_sphere_zero_iff_norm.mp y'.property
    have pt : 0 < L-t.val := by linarith
    have pt' : 0 < L-t'.val := by linarith
    have norms := congrArg norm scaled
    rw [norm_smul,norm_smul,ny,ny',mul_one,mul_one,Real.norm_of_nonneg pt.le,
      Real.norm_of_nonneg pt'.le] at norms
    have tt : t=t' := Subtype.ext (by linarith)
    subst tt
    have yy : y=y' := Subtype.ext (smul_right_injective (Ambient d) pt.ne' scaled)
    rw [yy]

/-- The visible region of the completion is the host. -/
theorem image_visibleRegion :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ (n' : A.immersedRegion.UnitNormal) (a : ℝ),
      extendedMap A.immersedRegion n' a '' visibleRegion A.immersedRegion.boundary a=
        oldHost O c L := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro n' a
  ext p
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    rw [extendedMap_original]
    exact x.property
  · intro hp
    exact ⟨original A.immersedRegion.boundary a ⟨p,hp⟩,⟨_,rfl⟩,extendedMap_original _ _ _ _⟩

/-- **The selected witness with the outer sphere fixed.** Its image is the
host together with points of the two disks within the witness width of their
boundaries. In particular it stays in the closed host ball. -/
theorem image_selected_outerFixed_subset :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a : ℝ}, a < R → ∀ (K : Set A.Boundary), range (outerLabel P A edge) ⊆ K →
      ∀ w : ℝ, extendedMap A.immersedRegion n' a ''
          selectedWitnessRegion A.immersedRegion.boundary a K w ⊆
        (oldHost O c L ∪ ⋃ j, (O j).image ∩ thickening w (frontier (O j).image)) ∩
          closedBall c L := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  rintro τ n' v hτ a haR K hK w _ ⟨z,hz,rfl⟩
  rcases hz with ⟨x,rfl⟩|⟨⟨s,t⟩,hp,rfl⟩
  · rw [extendedMap_original]
    exact ⟨Or.inl x.property,x.property.1⟩
  · rcases range_labels_cover P A edge s with hs|⟨j,y,rfl⟩
    · exact (hp.1 (hK hs)).elim
    · obtain ⟨inO,dst,_⟩ := outer_hole_mem P A edge v hτ haR j y t
      refine ⟨Or.inr (mem_iUnion.mpr ⟨j,inO,mem_thickening_iff.mpr
        ⟨(O j).boundaryMap y,boundaryMap_mem_frontier (O j) y,?_⟩⟩),
        ball_subset_closedBall (P.image_subset_ball j inO)⟩
      rw [dst]
      linarith [hp.2]

/-- **The selected witness with the seam fixed** keeps the exterior strip
over the outer sphere only. Its image is the open ball of radius `L + w`
minus the two open disks. -/
theorem image_selected_seamFixed :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a w : ℝ}, 0 < w → w ≤ a →
      extendedMap A.immersedRegion n' a ''
          selectedWitnessRegion A.immersedRegion.boundary a (range (hostMark P A edge)) w=
        ball c (L+w) \ ⋃ j, interior (O j).image := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a w hw hwa
  have hL := P.radius_pos
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases hz with ⟨x,rfl⟩|⟨⟨s,t⟩,hp,rfl⟩
    · rw [extendedMap_original]
      have hx : dist x.val c ≤ L := mem_closedBall.mp x.property.1
      exact ⟨mem_ball.mpr (show dist x.val c < L+w by linarith),x.property.2⟩
    · rcases range_labels_cover P A edge s with ⟨y,rfl⟩|⟨j,y,rfl⟩
      · have dst := outer_outer_dist P A edge v hτ a y t
        refine ⟨mem_ball.mpr (by rw [dst]; linarith [hp.2]),fun hi => ?_⟩
        obtain ⟨j,hj⟩ := mem_iUnion.mp hi
        have inner := mem_ball.mp (P.image_subset_ball j (interior_subset hj))
        rw [dst] at inner
        linarith [t.property.2]
      · exact (hp.1 ⟨(j,y),rfl⟩).elim
  · rintro ⟨hp,hn⟩
    by_cases hin : dist p c ≤ L
    · exact ⟨original A.immersedRegion.boundary a ⟨p,mem_closedBall.mpr hin,hn⟩,Or.inl ⟨_,rfl⟩,
        extendedMap_original _ _ _ _⟩
    · have far : L < dist p c := lt_of_not_ge hin
      have ρpos : 0 < dist p c := hL.trans far
      have unit : ‖(dist p c)⁻¹ • (p-c)‖=1 := by
        rw [norm_smul,norm_inv,Real.norm_of_nonneg ρpos.le,←dist_eq_norm,
          inv_mul_cancel₀ ρpos.ne']
      let y : RoundBall.Boundary d := ⟨(dist p c)⁻¹ • (p-c),mem_sphere_zero_iff_norm.mpr unit⟩
      have hp' : dist p c < L+w := mem_ball.mp hp
      let t : Icc (-a) 0 := ⟨L-dist p c,by linarith,by linarith⟩
      refine ⟨outer A.immersedRegion.boundary a (outerLabel P A edge y,t),
        Or.inr ⟨(outerLabel P A edge y,t),⟨outerLabel_notMem_hostMark P A edge y,?_⟩,rfl⟩,?_⟩
      · change -w < L-dist p c
        linarith
      · rw [extendedMap_outer_outer P A edge v hτ a y t]
        change c+(L-(L-dist p c)) • ((dist p c)⁻¹ • (p-c))=p
        rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ ρpos.ne',one_smul,add_sub_cancel]

include P edge in
/-- A completion point at signed depth `t ≤ 0` is within `L - t` of the centre. -/
theorem extendedMap_dist_le :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a : ℝ}, a < R → ∀ z : Completion A.immersedRegion.boundary a,
      dist (extendedMap A.immersedRegion n' a z) c ≤ L-z.val.2 := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ a haR z
  rcases completion_cases P A edge a z with ⟨x,rfl⟩|⟨j,y,t,ht,rfl⟩|⟨y,t,ht,rfl⟩
  · rw [extendedMap_original]
    change dist x.val c ≤ L-0
    rw [sub_zero]
    exact mem_closedBall.mp x.property.1
  · have inner := mem_ball.mp (P.image_subset_ball j (outer_hole_mem P A edge v hτ haR j y t).1)
    change _ ≤ L-t.val
    linarith
  · rw [outer_outer_dist P A edge v hτ a y t]
    exact le_rfl

include P edge in
/-- The whole completion lies in the closed ball of radius `L + a`. -/
theorem range_extendedMap_subset :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a : ℝ}, 0 ≤ a → a < R →
      range (extendedMap A.immersedRegion n' a) ⊆ closedBall c (L+a) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  rintro τ n' v hτ a ha haR _ ⟨z,rfl⟩
  have h := extendedMap_dist_le P A edge v hτ haR z
  have depth : -a ≤ z.val.2 := by
    rcases z.property with h0|⟨_,band⟩
    · rw [h0]
      linarith
    · exact band.1
  rw [mem_closedBall]
  linarith

include P edge in
/-- The witness of width `w` lies in the open ball of radius `L + w`. -/
theorem image_witnessRegion_subset :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {a : ℝ}, a < R → ∀ w : ℝ, extendedMap A.immersedRegion n' a ''
        witnessRegion A.immersedRegion.boundary a w ⊆ ball c (L+w) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  rintro τ n' v hτ a haR w _ ⟨z,hz,rfl⟩
  have h := extendedMap_dist_le P A edge v hτ haR z
  have depth : -w < z.val.2 := hz
  rw [mem_ball]
  linarith

/-- **The protected outer shell.** The inward collar of the outer sphere of
depth `κ` is the round shell between the radii `L - κ` and `L`. -/
theorem image_outer_collar :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) {κ : ℝ}, κ ≤ τ → κ ≤ L →
      Subtype.val '' (v.chart '' {p : A.Boundary × EuclideanHalfSpace 1 |
        p.1 ∈ range (outerLabel P A edge) ∧ p.2.val 0 < κ})=
          closedBall c L \ closedBall c (L-κ) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ κ hκτ hκL
  ext p
  constructor
  · rintro ⟨_,⟨⟨_,t⟩,⟨⟨y,rfl⟩,ht⟩,rfl⟩,rfl⟩
    have ht' : t.val 0 < κ := ht
    have t0 : 0 ≤ t.val 0 := t.property
    rw [collar_outerLabel P A edge v hτ y t (ht'.trans_le hκτ)]
    have dst : dist (c+(L-t.val 0) • (y : Ambient d)) c=L-t.val 0 := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,mem_sphere_zero_iff_norm.mp y.property,
        mul_one,Real.norm_of_nonneg (by linarith)]
    refine ⟨mem_closedBall.mpr (by rw [dst]; linarith),fun inner => ?_⟩
    have h := mem_closedBall.mp inner
    rw [dst] at h
    linarith
  · rintro ⟨hin,hout⟩
    have h1 : dist p c ≤ L := mem_closedBall.mp hin
    have h2 : L-κ < dist p c := lt_of_not_ge fun h => hout (mem_closedBall.mpr h)
    have ρpos : 0 < dist p c := by linarith
    have unit : ‖(dist p c)⁻¹ • (p-c)‖=1 := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg ρpos.le,←dist_eq_norm,inv_mul_cancel₀ ρpos.ne']
    let y : RoundBall.Boundary d := ⟨(dist p c)⁻¹ • (p-c),mem_sphere_zero_iff_norm.mpr unit⟩
    let t : EuclideanHalfSpace 1 := WorkingCollar.inwardHalf (L-dist p c)
    have tv : t.val 0=L-dist p c := max_eq_right (by linarith)
    have small : t.val 0 < κ := by
      rw [tv]
      linarith
    refine ⟨v.chart (outerLabel P A edge y,t),⟨(outerLabel P A edge y,t),⟨⟨y,rfl⟩,small⟩,rfl⟩,?_⟩
    rw [collar_outerLabel P A edge v hτ y t (small.trans_le hκτ),tv]
    change c+(L-(L-dist p c)) • ((dist p c)⁻¹ • (p-c))=p
    rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ ρpos.ne',one_smul,add_sub_cancel]

end
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.image_subset_closedBall_sub,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.outer_shell_disjoint,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.extendedMap_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.image_visibleRegion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.image_selected_outerFixed_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.image_selected_seamFixed,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.range_extendedMap_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.image_witnessRegion_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.image_outer_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
