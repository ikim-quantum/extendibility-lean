import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramNeighborhoodGluing
import ExtendibilityPaper.SectionNine.BridgeAttachmentHoleMatch

/-! The glued map of two three-disk attachments with a hole in each end.

The matching maps of the ends are corrected in the interior of each end so
that they send a prescribed hole to a prescribed hole. A corrected map no
longer preserves the norm inside the end. It still maps the closed unit ball
onto itself, and that is all the quotient assembly uses. A `BallMatch`
consists of three diffeomorphisms of the ambient space, each mapping the
closed unit ball onto itself, which induce the same change of parameter on
both sides of each face. It descends to a homeomorphism of the source
attachment onto the target attachment.

The punctured attachment is the complement in the quotient of the two open
holes. It is the middle disk together with the two annular pieces. When the
end maps send hole to hole, the glued homeomorphism maps the punctured source
onto the punctured target, each annular piece onto its counterpart and each
labeled hole boundary onto its counterpart. Its restriction is a
homeomorphism of the punctured attachments.

For arbitrary closed attaching diagrams and arbitrary holes such a matching
exists. In the seam coordinates of open face charts extending the attaching
maps it is the turn of the face parameter on both sheets of each seam, past
the rims, at all levels up to a common depth `δ`. Both sheets at these levels
lie in the punctured parts. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-! ### Maps of the closed unit ball -/

omit [NeZero m] in
/-- A norm-preserving diffeomorphism maps the closed unit ball onto itself. -/
theorem image_ball_of_norm (T : V ≃ₘ[ℝ] V) (norm : ∀ x, ‖T x‖ = ‖x‖) :
    T '' closedBall (0:V) 1 = closedBall (0:V) 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff,norm]
    exact mem_closedBall_zero_iff.mp hx
  · intro hy
    refine ⟨T.symm y,?_,T.apply_symm_apply y⟩
    rw [mem_closedBall_zero_iff,←norm (T.symm y),T.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp hy

omit [NeZero m] in
/-- The inverse of a diffeomorphism which maps the closed unit ball onto itself
does the same. -/
theorem symm_image_ball (T : V ≃ₘ[ℝ] V) (ball : T '' closedBall (0:V) 1 = closedBall (0:V) 1) :
    T.symm '' closedBall (0:V) 1 = closedBall (0:V) 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := ball.symm.subset hx
    rw [T.symm_apply_apply]
    exact hz
  · intro hy
    exact ⟨T y,ball.subset ⟨y,hy,rfl⟩,T.symm_apply_apply y⟩

/-- The action on the closed unit ball of a map which preserves it. -/
def ballRestrict (T : V → V) (maps : ∀ v ∈ closedBall (0:V) 1, T v ∈ closedBall (0:V) 1)
    (v : RoundBall.Source (m+1)) : RoundBall.Source (m+1) :=
  ⟨T v.val,maps v.val v.property⟩

/-! ### Ball-preserving matchings and the glued homeomorphism -/

/-- Matching maps of the three disks which map each closed unit ball onto
itself and induce the same change of parameter on both sides of each face.
No norm is preserved in the interior. -/
structure BallMatch (f g h k : Bool → RoundBall.Source m → S) where
  A : V ≃ₘ[ℝ] V
  C : Bool → V ≃ₘ[ℝ] V
  O : Bool → E ≃ₗᵢ[ℝ] E
  ballA : A '' closedBall (0:V) 1 = closedBall (0:V) 1
  ballC : ∀ i, C i '' closedBall (0:V) 1 = closedBall (0:V) 1
  placeA : ∀ i x, A (f i x).val = (g i (faceParameter (O i) x)).val
  placeC : ∀ i x, C i (h i x).val = (k i (faceParameter (O i) x)).val

omit [NeZero m] in
theorem BallMatch.mapsA {f g h k : Bool → RoundBall.Source m → S} (M : BallMatch f g h k) :
    ∀ v ∈ closedBall (0:V) 1, M.A v ∈ closedBall (0:V) 1 :=
  fun v hv => M.ballA.subset ⟨v,hv,rfl⟩

omit [NeZero m] in
theorem BallMatch.mapsC {f g h k : Bool → RoundBall.Source m → S} (M : BallMatch f g h k)
    (i : Bool) : ∀ v ∈ closedBall (0:V) 1, M.C i v ∈ closedBall (0:V) 1 :=
  fun v hv => (M.ballC i).subset ⟨v,hv,rfl⟩

/-- A norm-preserving matching is a ball-preserving matching. -/
def FaceMatch.toBallMatch {f g h k : Bool → RoundBall.Source m → S} (M : FaceMatch f g h k) :
    BallMatch f g h k where
  A := M.A
  C := M.B
  O := M.O
  ballA := image_ball_of_norm M.A M.normA
  ballC i := image_ball_of_norm (M.B i) (M.normB i)
  placeA := M.placeA
  placeC := M.placeB

/-- The inverse matching. -/
def BallMatch.symm {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) : BallMatch g f k h where
  A := M.A.symm
  C i := (M.C i).symm
  O i := (M.O i).symm
  ballA := symm_image_ball M.A M.ballA
  ballC i := symm_image_ball (M.C i) (M.ballC i)
  placeA i x := by
    have eq := M.placeA i (faceParameter (M.O i).symm x)
    rw [faceParameter_apply_symm] at eq
    rw [←eq,M.A.symm_apply_apply]
  placeC i x := by
    have eq := M.placeC i (faceParameter (M.O i).symm x)
    rw [faceParameter_apply_symm] at eq
    rw [←eq,(M.C i).symm_apply_apply]

/-- The matching on the disjoint union of the three disks. -/
def BallMatch.diskMap {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) : Disks m → Disks m :=
  Sum.map (ballRestrict M.A M.mapsA) (fun q => (q.1,ballRestrict (M.C q.1) (M.mapsC q.1) q.2))

omit [NeZero m] in
theorem BallMatch.continuous_diskMap {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) : Continuous M.diskMap := by
  refine Continuous.sumMap ?_ ?_
  · exact (M.A.continuous.comp continuous_subtype_val).subtype_mk _
  · rw [continuous_prod_of_discrete_left]
    intro i
    exact continuous_const.prodMk
      (((M.C i).continuous.comp continuous_subtype_val).subtype_mk _)

omit [NeZero m] in
theorem BallMatch.seam {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {a b : Disks m} (r : Seam f h a b) :
    Seam g k (M.diskMap a) (M.diskMap b) := by
  cases r with
  | glue i x =>
    have e₁ : M.diskMap (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x))) =
        Sum.inl (RoundBall.boundaryInclusion (m+1) (g i (faceParameter (M.O i) x))) :=
      congrArg Sum.inl (Subtype.ext (M.placeA i x))
    have e₂ : M.diskMap (Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x))) =
        Sum.inr (i,RoundBall.boundaryInclusion (m+1) (k i (faceParameter (M.O i) x))) :=
      congrArg Sum.inr (Prod.ext rfl (Subtype.ext (M.placeC i x)))
    rw [e₁,e₂]
    exact Seam.glue i _

/-- The glued map of the attachments. -/
def BallMatch.map {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) : Attachment f h → Attachment g k :=
  Quot.lift (fun a => Quot.mk _ (M.diskMap a)) (fun _ _ r => Quot.sound (M.seam r))

omit [NeZero m] in
theorem BallMatch.continuous_map {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) : Continuous M.map :=
  continuous_quot_lift _ (continuous_quot_mk.comp M.continuous_diskMap)

omit [NeZero m] in
theorem BallMatch.symm_diskMap {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) (a : Disks m) :
    M.symm.diskMap (M.diskMap a) = a := by
  rcases a with v | ⟨i,v⟩
  · exact congrArg Sum.inl (Subtype.ext (M.A.symm_apply_apply v.val))
  · exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext ((M.C i).symm_apply_apply v.val)))

omit [NeZero m] in
theorem BallMatch.diskMap_symm {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) (a : Disks m) :
    M.diskMap (M.symm.diskMap a) = a := by
  rcases a with v | ⟨i,v⟩
  · exact congrArg Sum.inl (Subtype.ext (M.A.apply_symm_apply v.val))
  · exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext ((M.C i).apply_symm_apply v.val)))

/-- The glued map is a homeomorphism of the source attachment onto the target
attachment. -/
def BallMatch.homeomorph {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) : Attachment f h ≃ₜ Attachment g k where
  toFun := M.map
  invFun := M.symm.map
  left_inv q := Quot.inductionOn q fun a => congrArg (Quot.mk _) (M.symm_diskMap a)
  right_inv q := Quot.inductionOn q fun a => congrArg (Quot.mk _) (M.diskMap_symm a)
  continuous_toFun := M.continuous_map
  continuous_invFun := M.symm.continuous_map

omit [NeZero m] in
/-- On the middle disk the glued map is the middle matching. -/
theorem BallMatch.homeomorph_middle {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    M.homeomorph (Attachment.middle f h v) = Attachment.middle g k (M.A v) := by
  have hA : M.A v ∈ closedBall (0:V) 1 := M.mapsA v hv
  change Quot.mk _ (Sum.inl (ballRestrict M.A M.mapsA (RoundBall.sourceRetraction (m+1) v))) =
    Quot.mk _ (Sum.inl (RoundBall.sourceRetraction (m+1) (M.A v)))
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv,RoundBall.sourceRetraction_of_mem (m+1) hA]
  rfl

omit [NeZero m] in
/-- On each end the glued map is the end matching. -/
theorem BallMatch.homeomorph_tip {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) (i : Bool) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    M.homeomorph (Attachment.tip f h i v) = Attachment.tip g k i (M.C i v) := by
  have hC : M.C i v ∈ closedBall (0:V) 1 := M.mapsC i v hv
  change Quot.mk _ (Sum.inr (i,ballRestrict (M.C i) (M.mapsC i)
      (RoundBall.sourceRetraction (m+1) v))) =
    Quot.mk _ (Sum.inr (i,RoundBall.sourceRetraction (m+1) (M.C i v)))
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv,RoundBall.sourceRetraction_of_mem (m+1) hC]
  rfl

omit [NeZero m] in
/-- The glued map on a subset of one end. -/
theorem BallMatch.image_tip {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) (i : Bool) {W : Set V} (sub : W ⊆ closedBall (0:V) 1) :
    M.homeomorph '' (Attachment.tip f h i '' W) = Attachment.tip g k i '' (M.C i '' W) := by
  ext y
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨M.C i v,⟨v,hv,rfl⟩,(M.homeomorph_tip i (sub hv)).symm⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨Attachment.tip f h i v,⟨v,hv,rfl⟩,M.homeomorph_tip i (sub hv)⟩

/-! ### Points of the quotient -/

/-- The norm of a point of one of the three disks. -/
def Disks.radius : Disks m → ℝ := Sum.elim (fun v => ‖v.val‖) (fun q => ‖q.2.val‖)

omit [NeZero m] in
theorem Seam.radius {f h : Bool → RoundBall.Source m → S} {a b : Disks m} (r : Seam f h a b) :
    Disks.radius a = 1 ∧ Disks.radius b = 1 := by
  cases r with
  | glue i x =>
    exact ⟨mem_sphere_zero_iff_norm.mp (f i x).property,
      mem_sphere_zero_iff_norm.mp (h i x).property⟩

omit [NeZero m] in
theorem Seam.eqvGen_radius {f h : Bool → RoundBall.Source m → S} {a b : Disks m}
    (gen : Relation.EqvGen (Seam f h) a b) :
    a = b ∨ (Disks.radius a = 1 ∧ Disks.radius b = 1) := by
  induction gen with
  | rel x y r => exact Or.inr r.radius
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with e | ⟨p,q⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨q,p⟩
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with e | ⟨p,q⟩
    · rw [e]
      exact ih₂
    · rcases ih₂ with e | ⟨_,q'⟩
      · rw [←e]
        exact Or.inr ⟨p,q⟩
      · exact Or.inr ⟨p,q'⟩

omit [NeZero m] in
/-- A point in the interior of one of the three balls is glued to no other
point. -/
theorem Attachment.eq_of_radius_lt {f h : Bool → RoundBall.Source m → S} {a b : Disks m}
    (eq : Quot.mk (Seam f h) a = Quot.mk (Seam f h) b) (ha : Disks.radius a < 1) : a = b := by
  rcases Seam.eqvGen_radius (Quot.eqvGen_exact eq) with e | ⟨p,_⟩
  · exact e
  · linarith

omit [NeZero m] in
/-- Every point of the attachment lies on the middle disk or on an end. -/
theorem Attachment.exists_rep {f h : Bool → RoundBall.Source m → S} (q : Attachment f h) :
    (∃ v ∈ closedBall (0:V) 1, q = Attachment.middle f h v) ∨
      ∃ i, ∃ v ∈ closedBall (0:V) 1, q = Attachment.tip f h i v := by
  refine Quot.inductionOn q fun a => ?_
  rcases a with v | ⟨i,v⟩
  · exact Or.inl ⟨v.val,v.property,by
      unfold Attachment.middle
      rw [RoundBall.sourceRetraction_coe]⟩
  · exact Or.inr ⟨i,v.val,v.property,by
      unfold Attachment.tip
      rw [RoundBall.sourceRetraction_coe]⟩

omit [NeZero m] in
/-- An interior point of an end is a point of no other end and of no other
position in its own end. -/
theorem Attachment.tip_eq_of_norm_lt {f h : Bool → RoundBall.Source m → S} {i j : Bool} {v w : V}
    (hv : v ∈ closedBall (0:V) 1) (hw : ‖w‖ < 1)
    (eq : Attachment.tip f h j w = Attachment.tip f h i v) : j = i ∧ w = v := by
  have hw' : w ∈ closedBall (0:V) 1 := mem_closedBall_zero_iff.mpr hw.le
  unfold Attachment.tip at eq
  rw [RoundBall.sourceRetraction_of_mem (m+1) hw',RoundBall.sourceRetraction_of_mem (m+1) hv] at eq
  have e := Sum.inr.inj (Attachment.eq_of_radius_lt eq
    (show Disks.radius (Sum.inr (j,(⟨w,hw'⟩ : RoundBall.Source (m+1)))) < 1 from hw))
  exact ⟨congrArg Prod.fst e,congrArg (fun q => q.2.val) e⟩

omit [NeZero m] in
/-- An interior point of an end is not on the middle disk. -/
theorem Attachment.tip_ne_middle_of_norm_lt {f h : Bool → RoundBall.Source m → S} {j : Bool}
    {v w : V} (hw : ‖w‖ < 1) : Attachment.tip f h j w ≠ Attachment.middle f h v := by
  intro eq
  have hw' : w ∈ closedBall (0:V) 1 := mem_closedBall_zero_iff.mpr hw.le
  unfold Attachment.tip Attachment.middle at eq
  rw [RoundBall.sourceRetraction_of_mem (m+1) hw'] at eq
  exact Sum.inr_ne_inl (Attachment.eq_of_radius_lt eq
    (show Disks.radius (Sum.inr (j,(⟨w,hw'⟩ : RoundBall.Source (m+1)))) < 1 from hw))

/-! ### The punctured attachment -/

/-- The open hole of end `i` in the attachment. -/
def Attachment.hole (f h : Bool → RoundBall.Source m → S) (i : Bool)
    (X : SmoothDiskEmbedding (m+1)) : Set (Attachment f h) :=
  Attachment.tip f h i '' interior X.image

/-- The labeled boundary of the hole of end `i`. -/
def Attachment.holeBoundary (f h : Bool → RoundBall.Source m → S) (i : Bool)
    (X : SmoothDiskEmbedding (m+1)) : Set (Attachment f h) :=
  Attachment.tip f h i '' frontier X.image

/-- The annular piece of end `i`. -/
def Attachment.annulus (f h : Bool → RoundBall.Source m → S) (i : Bool)
    (X : SmoothDiskEmbedding (m+1)) : Set (Attachment f h) :=
  Attachment.tip f h i '' (closedBall (0:V) 1 \ interior X.image)

/-- The attachment with both open holes removed. -/
def Attachment.punctured (f h : Bool → RoundBall.Source m → S)
    (X : Bool → SmoothDiskEmbedding (m+1)) : Set (Attachment f h) :=
  {q | ∀ i, q ∉ Attachment.hole f h i (X i)}

omit [NeZero m] in
theorem interior_hole_norm_lt {X : SmoothDiskEmbedding (m+1)} (inside : X.image ⊆ ball (0:V) 1)
    {w : V} (hw : w ∈ interior X.image) : ‖w‖ < 1 :=
  mem_ball_zero_iff.mp (inside (interior_subset hw))

omit [NeZero m] in
/-- The middle disk lies in the punctured attachment. -/
theorem Attachment.middle_mem_punctured {f h : Bool → RoundBall.Source m → S}
    {X : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) (v : V) :
    Attachment.middle f h v ∈ Attachment.punctured f h X := by
  rintro i ⟨w,hw,eq⟩
  exact Attachment.tip_ne_middle_of_norm_lt (interior_hole_norm_lt (inside i) hw) eq

omit [NeZero m] in
/-- A point of an end is in the punctured attachment exactly when it is not in
the open hole of that end. -/
theorem Attachment.tip_mem_punctured_iff {f h : Bool → RoundBall.Source m → S}
    {X : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) {i : Bool}
    {v : V} (hv : v ∈ closedBall (0:V) 1) :
    Attachment.tip f h i v ∈ Attachment.punctured f h X ↔ v ∉ interior (X i).image := by
  constructor
  · intro mem hole
    exact mem i ⟨v,hole,rfl⟩
  · rintro out j ⟨w,hw,eq⟩
    obtain ⟨rfl,rfl⟩ := Attachment.tip_eq_of_norm_lt hv (interior_hole_norm_lt (inside j) hw) eq
    exact out hw

omit [NeZero m] in
/-- The punctured attachment is the middle disk together with the two annular
pieces. -/
theorem Attachment.punctured_eq {f h : Bool → RoundBall.Source m → S}
    {X : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    Attachment.punctured f h X = Attachment.middle f h '' closedBall (0:V) 1 ∪
      ⋃ i, Attachment.annulus f h i (X i) := by
  ext q
  constructor
  · intro mem
    rcases Attachment.exists_rep q with ⟨v,hv,rfl⟩ | ⟨i,v,hv,rfl⟩
    · exact Or.inl ⟨v,hv,rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i,v,⟨hv,
        (Attachment.tip_mem_punctured_iff inside hv).mp mem⟩,rfl⟩)
  · rintro (⟨v,-,rfl⟩ | mem)
    · exact Attachment.middle_mem_punctured inside v
    · obtain ⟨i,v,⟨hv,out⟩,rfl⟩ := mem_iUnion.mp mem
      exact (Attachment.tip_mem_punctured_iff inside hv).mpr out

/-! ### The glued map on the punctured attachment -/

omit [NeZero m] in
theorem image_interior_hole (T : V ≃ₘ[ℝ] V) {X Y : SmoothDiskEmbedding (m+1)}
    (holes : T '' X.image = Y.image) : T '' interior X.image = interior Y.image := by
  change T.toHomeomorph '' interior X.image = _
  rw [T.toHomeomorph.image_interior]
  exact congrArg interior holes

omit [NeZero m] in
theorem image_frontier_hole (T : V ≃ₘ[ℝ] V) {X Y : SmoothDiskEmbedding (m+1)}
    (holes : T '' X.image = Y.image) : T '' frontier X.image = frontier Y.image := by
  change T.toHomeomorph '' frontier X.image = _
  rw [T.toHomeomorph.image_frontier]
  exact congrArg frontier holes

omit [NeZero m] in
/-- The glued map sends each open hole onto its counterpart. -/
theorem BallMatch.image_hole {f g h k : Bool → RoundBall.Source m → S} (M : BallMatch f g h k)
    {X Y : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (i : Bool) :
    M.homeomorph '' Attachment.hole f h i (X i) = Attachment.hole g k i (Y i) := by
  unfold Attachment.hole
  rw [M.image_tip i (interior_subset.trans ((inside i).trans ball_subset_closedBall)),
    image_interior_hole (M.C i) (holes i)]

omit [NeZero m] in
/-- The glued map sends each labeled hole boundary onto its counterpart. -/
theorem BallMatch.image_holeBoundary {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {X Y : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (i : Bool) :
    M.homeomorph '' Attachment.holeBoundary f h i (X i) =
      Attachment.holeBoundary g k i (Y i) := by
  unfold Attachment.holeBoundary
  rw [M.image_tip i ((X i).isClosed_image.frontier_subset.trans
      ((inside i).trans ball_subset_closedBall)),
    image_frontier_hole (M.C i) (holes i)]

omit [NeZero m] in
/-- The glued map sends each annular piece onto its counterpart. -/
theorem BallMatch.image_annulus {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {X Y : Bool → SmoothDiskEmbedding (m+1)}
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (i : Bool) :
    M.homeomorph '' Attachment.annulus f h i (X i) = Attachment.annulus g k i (Y i) := by
  unfold Attachment.annulus
  have cInj : Injective (M.C i : V → V) := (M.C i).injective
  rw [M.image_tip i sdiff_subset,image_sdiff cInj,M.ballC i,
    image_interior_hole (M.C i) (holes i)]

omit [NeZero m] in
/-- A point is in the punctured source exactly when its image is in the
punctured target. -/
theorem BallMatch.mem_punctured_iff {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {X Y : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (q : Attachment f h) :
    q ∈ Attachment.punctured f h X ↔ M.homeomorph q ∈ Attachment.punctured g k Y := by
  constructor
  · intro mem i hit
    rw [←M.image_hole inside holes i] at hit
    obtain ⟨q',hq',eq⟩ := hit
    rw [M.homeomorph.injective eq] at hq'
    exact mem i hq'
  · intro mem i hit
    refine mem i ?_
    rw [←M.image_hole inside holes i]
    exact ⟨q,hit,rfl⟩

omit [NeZero m] in
/-- The glued homeomorphism maps the punctured source onto the punctured
target. -/
theorem BallMatch.image_punctured {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {X Y : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) :
    M.homeomorph '' Attachment.punctured f h X = Attachment.punctured g k Y := by
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (M.mem_punctured_iff inside holes q).mp hq
  · intro hy
    refine ⟨M.homeomorph.symm y,?_,M.homeomorph.apply_symm_apply y⟩
    rw [M.mem_punctured_iff inside holes,M.homeomorph.apply_symm_apply]
    exact hy

/-- The restriction of the glued homeomorphism to the punctured attachments. -/
def BallMatch.puncturedHomeomorph {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {X Y : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) :
    ↥(Attachment.punctured f h X) ≃ₜ ↥(Attachment.punctured g k Y) :=
  M.homeomorph.subtype (M.mem_punctured_iff inside holes)

omit [NeZero m] in
theorem BallMatch.puncturedHomeomorph_val {f g h k : Bool → RoundBall.Source m → S}
    (M : BallMatch f g h k) {X Y : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (q : ↥(Attachment.punctured f h X)) :
    (M.puncturedHomeomorph inside holes q).val = M.homeomorph q.val := rfl

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.homeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.homeomorph_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.homeomorph_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.FaceMatch.toBallMatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Attachment.punctured_eq,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.image_hole,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.image_holeBoundary,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.image_annulus,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.image_punctured,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.puncturedHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.puncturedHomeomorph_val] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.image_punctured
