import ExtendibilityPaper.SectionNine.MergingTubeCutDisk
import ExtendibilityPaper.SectionNine.MergingPhysicalOverlap

/-! The ends above the two cutting disks embed in physical space.
Inside the raised cap slab, tube and annular occurrences can coincide in
space only on the seam where the material quotient already identifies them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- Below the top disk, the tube on the raised cap is strictly inside
the excised filling. At the top every remaining point is in the seam. -/
theorem tube_end_in_filling {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool)
    (hρ : 0<ρ) (hρw : ρ≤b/2/16384) {q : Boundary d} (hq : q∈cap i j)
    {n : ℝ} (lo : 0≤n) (hi : n≤b/2)
    (hit : F.outerBoundaryMap ν hs tube n q∈roundedTubeBody F i ν hs tube b c) :
    F.outerBoundaryMap ν hs tube n q∈interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) ∨
      F.outerBoundaryMap ν hs tube n q∈windowCore F i ν hs tube j b := by
  let x := F.outerBoundaryMap ν hs tube n q
  let V := seamWall F outN outTube (F.boundaryMap '' rim i j) b x
  let f := faceFunction F i j (b/2) ρ (half_pos H.hb) hρ
  have hb := H.hb
  have bs := H.hbs
  have hn : |n|<s := by rw [abs_of_nonneg lo]; linarith
  have height : F.signedNormalHeight outN outTube x=n := F.signedNormalHeight_normalTube outN outTube q n hn
  have wall : V≤0 := (le_smoothMax_right (mul_pos H.hc0 H.hb) _ _).trans (hit.2 j)
  rcases lt_or_eq_of_le hi with below|top
  · left
    have cf : Continuous f := by
      exact (contDiff_smoothDistance _ ρ hρ).continuous.add
        ((contDiff_faceCutoff F i j (b/2) ρ (half_pos hb) hρ).continuous.mul
          ((continuous_infDist_pt _).sub (contDiff_smoothDistance _ ρ hρ).continuous))
    apply interior_maximal (show {y | f y < b/2} ⊆ faceBody F i j (b/2) ρ (half_pos hb) hρ from
      fun y h => (show f y ≤ b/2 from (show f y < b/2 from h).le)) (isOpen_lt cf continuous_const)
    change f x<b/2
    by_cases upper : b/2-b/32≤n
    · have eq := (faceFunction_near_wall F i ν hs tube H.dim j hb bs hρ hρw hq
        (abs_le.mpr ⟨by linarith,by linarith⟩ : |n-b/2|≤b/32) (wall.trans (by linarith))).1
      exact eq.trans_lt below
    · have err := (abs_le.mp (abs_faceFunction_sub_le F i j (b/2) ρ (half_pos hb) hρ x)).2
      have dist : infDist x (capImage F i j)=n :=
        (infDist_normalTube_capImage F i j outN outTube hq hn).trans (abs_of_nonneg lo)
      change f x - infDist x (capImage F i j) ≤ ρ at err
      linarith
  · right
    have w := closedBall_subset_faceWindow F i ν hs tube H j hq (n:=n)
      (by rw [top,sub_self,abs_zero]; linarith) (wall.trans (by linarith))
    have inW := w (mem_closedBall_self (by linarith : 0≤b/512))
    exact ⟨inW.1,by change |F.signedNormalHeight outN outTube x-b/2|≤_; rw [height,top,sub_self,abs_zero]; linarith,
      wall.trans (by linarith)⟩

/-- The parts of the tube retained on the annular side of the cuts. -/
def raisedEndCaps (b : ℝ) : Set (Ambient d) :=
  {x | ∃ (j : Bool) (q : Boundary d), q∈cap i j ∧ ∃ n∈Icc (7*b/16) (b/2), F.outerBoundaryMap ν hs tube n q=x}

theorem isCompact_raisedEndCaps (b : ℝ) : IsCompact (raisedEndCaps F i ν hs tube b) := by
  let tubeMap := WorkingCollar.normalTube F.toImmersedRegion outN
  have ct : Continuous tubeMap := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  have repr : raisedEndCaps F i ν hs tube b = ⋃ j,tubeMap '' (cap i j ×ˢ Icc (7*b/16) (b/2)) := by
    ext x
    constructor
    · rintro ⟨j,q,hq,n,hn,eq⟩
      exact mem_iUnion.mpr ⟨j,(q,n),⟨hq,hn⟩,eq⟩
    · intro hx
      obtain ⟨j,⟨q,n⟩,⟨hq,hn⟩,eq⟩ := mem_iUnion.mp hx
      exact ⟨j,q,hq,n,hn,eq⟩
  rw [repr]
  apply isCompact_iUnion
  intro j
  have closedCap : IsClosed (cap i j) := by
    cases j <;> first | exact isClosed_le (continuous_boundary_coordinate i) continuous_const
                      | exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  exact (closedCap.isCompact.prod isCompact_Icc).image ct

omit [NeZero d] in
private theorem projection_injective_on_ends {T A K W R P : Set (Ambient d)} {r : ℝ}
    (Q : MaterialCollar.Overlap T A K W R r) (classify : ∀ x∈P, x∈T → x∈Q.annulusPiece → x∈K) :
    InjOn Q.phys (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' P)) := by
  have same {t : ↥T} (ht : t.val∈P) (y : ↥Q.annulusPiece) (eq : t.val=y.val) :
      Q.tubePoint t=Q.annulusPoint y := by
    refine Q.tubePoint_eq_annulusPoint_iff.mpr ⟨eq,classify t.val ht t.property ?_⟩
    rw [eq]; exact y.property
  rintro _ (⟨y,rfl⟩|⟨t,ht,rfl⟩) _ (⟨z,rfl⟩|⟨u,hu,rfl⟩) eq
  · exact congrArg Q.annulusPoint (Subtype.ext eq)
  · exact (same hu y eq.symm).symm
  · exact same ht z eq
  · exact congrArg Q.tubePoint (Subtype.ext eq)

variable (O I : Bool → SmoothDiskEmbedding d)
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (hρ : 0<ρ) (hρw : ρ≤b/2/16384)
    (inner : ∀ j,(I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j,(I j).image ⊆ (O j).image) (apart : Disjoint (O false).image (O true).image)
    {W R : Set (Ambient d)} (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν hs tube j b) W R r)
include H hρw inner nested apart

set_option quotPrecheck false in
local notation "ends" => (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' raisedEndCaps F i ν hs tube b))

/-- Above the two cutting disks, the physical map separates material
occurrences, including on the reentrant fillets. -/
theorem cut_ends_injOn :
    InjOn Q.phys ends := by
  apply projection_injective_on_ends
  intro x endCap ht hy
  obtain ⟨j,q,hq,n,hn,rfl⟩ := endCap
  rcases tube_end_in_filling F i ν hs tube H j hρ hρw hq (n:=n)
    (by linarith [hn.1,H.hb]) hn.2 ht with inside|core
  · rw [←inner j] at inside
    rcases hy with shell|core
    · obtain ⟨k,hk⟩ := mem_iUnion.mp shell
      by_cases same : j=k
      · subst k
        exact (hk.2 inside).elim
      · have dj : Disjoint (O j).image (O k).image := by
          cases j <;> cases k <;> first | exact (same rfl).elim | exact apart | exact apart.symm
        exact (disjoint_left.mp dj (nested j (interior_subset inside)) hk.1).elim
    · exact core.2
  · exact mem_iUnion.mpr ⟨j,core⟩

/-- The whole closed material on the annular side of the cuts is
homeomorphic to its physical image. -/
theorem cut_ends_embedded : IsClosedEmbedding (fun x : ↥ends => Q.phys x.val) := by
  have := Q.compactSpace_annulusPiece
  have := Q.compactSpace_tube
  have compact : IsCompact ends := (isCompact_range Q.continuous_annulusPoint).union
    (((isCompact_raisedEndCaps F i ν hs tube b).isClosed.preimage continuous_subtype_val).isCompact.image
      Q.continuous_tubePoint)
  have := isCompact_iff_compactSpace.mp compact
  exact (Q.continuous_phys.comp continuous_subtype_val).isClosedEmbedding
    (fun x y eq => Subtype.ext (cut_ends_injOn F i ν hs tube O I H hρ hρw inner nested apart Q
      x.property y.property eq))

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_ends_injOn
