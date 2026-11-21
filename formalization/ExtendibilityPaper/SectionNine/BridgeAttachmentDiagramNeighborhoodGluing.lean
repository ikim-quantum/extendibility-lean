import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramNeighborhoodChart

/-! The glued map of two three-disk attachments, read in seam coordinates.

Seam coordinates at a face are `ℝ × Ambient m`. A point `(t,x)` with `t ≤ 0`
is the point of the middle disk at radius `1 + t` over the label `x` of the
middle face chart. A point with `t ≥ 0` is the point of the end at radius
`1 - t` over the label `x` of the end face chart. The two sheets meet along
the closed face at `t = 0`. They are separate past the rim.

The matching maps of `match_open_attachment_diagrams` act on both sheets as
the same linear isometry `(t,x) ↦ (t,O x)`, for `|t| ≤ 1/4` and for every
label in the closed ball of radius `1 + ε`. So in every pair of realizations
whose seam charts are expressed through the collars of the prescribed face
charts, a map which is the middle matching on the middle piece and the end
matching on the end piece is this linear map in the seam charts. It is then
smooth on every open set on which the seam charts are charts.

The three-disk attachment itself is the quotient of the three closed unit
balls by the two attaching maps. The matching maps descend to a
homeomorphism of the source attachment onto the target attachment. It is the
middle matching on the middle disk and the end matching on each end, and on
both sheets of each seam it is the linear isometry above past the rims. -/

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

/-! ### Seam coordinates -/

/-- The sheet of the middle disk over a face chart: level `t ≤ 0` is the
radius `1 + t`. -/
def innerCollar (F : E → S) (p : P) : V := (1+p.1) • (F p.2).val

/-- The sheet of an end over its face chart, read from the other side of the
seam: level `t ≥ 0` is the radius `1 - t`. -/
def outerCollar (H : E → S) (p : P) : V := (1-p.1) • (H p.2).val

/-- An orthogonal change of the face parameter at every level. -/
def seamTurn (O : E ≃ₗᵢ[ℝ] E) (p : P) : P := (p.1,O p.2)

omit [NeZero m] in
theorem contDiff_seamTurn (O : E ≃ₗᵢ[ℝ] E) : ContDiff ℝ ∞ (seamTurn O) :=
  contDiff_fst.prodMk (O.contDiff.comp contDiff_snd)

omit [NeZero m] in
theorem seamTurn_symm (O : E ≃ₗᵢ[ℝ] E) (p : P) : seamTurn O.symm (seamTurn O p) = p :=
  Prod.ext rfl (O.symm_apply_apply p.2)

omit [NeZero m] in
theorem norm_innerCollar (F : E → S) {p : P} (hp : -1 ≤ p.1) : ‖innerCollar F p‖ = 1+p.1 := by
  rw [innerCollar,norm_smul,Real.norm_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp (F p.2).property,mul_one]

omit [NeZero m] in
theorem norm_outerCollar (H : E → S) {p : P} (hp : p.1 ≤ 1) : ‖outerCollar H p‖ = 1-p.1 := by
  rw [outerCollar,norm_smul,Real.norm_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp (H p.2).property,mul_one]

omit [NeZero m] in
/-- The collar equalities in seam coordinates: both matching maps are the
same turn of the face parameter, on their own sheets. -/
theorem seam_form_of_collar_match {F G H K : E → S} {A B : V → V} {O : E ≃ₗᵢ[ℝ] E} {s : ℝ}
    (place : ∀ x ∈ closedBall (0:E) s, ∀ r : ℝ, 3/4 ≤ r →
      A (r • (F x).val) = r • (G (O x)).val ∧ B (r • (H x).val) = r • (K (O x)).val)
    {p : P} (hp : p.2 ∈ closedBall (0:E) s) :
    (-1/4 ≤ p.1 → A (innerCollar F p) = innerCollar G (seamTurn O p)) ∧
    (p.1 ≤ 1/4 → B (outerCollar H p) = outerCollar K (seamTurn O p)) :=
  ⟨fun ht => (place p.2 hp (1+p.1) (by linarith)).1,
    fun ht => (place p.2 hp (1-p.1) (by linarith)).2⟩

/-! ### A glued map in realized seam charts -/

omit [NeZero m] in
/-- Realizations of the source and target attachments place the middle disk by
`μ`, `μ'` and one end by `ν`, `ν'`. The seam charts `σ`, `σ'` are the inner
collars on `Wi`, `Wi'` and the outer collars on `Wo`, `Wo'`. A map which is
the middle matching on the middle piece and the end matching on the end is
the turn of the face parameter in the seam charts, on either sheet and for
all labels within the matched radius. -/
theorem glued_map_in_seam_charts {X Y : Type*} {F G H K : E → S} {A B : V → V}
    {O : E ≃ₗᵢ[ℝ] E} {s : ℝ}
    (place : ∀ x ∈ closedBall (0:E) s, ∀ r : ℝ, 3/4 ≤ r →
      A (r • (F x).val) = r • (G (O x)).val ∧ B (r • (H x).val) = r • (K (O x)).val)
    {μ ν : V → X} {μ' ν' : V → Y} {Φ : X → Y}
    (middle : ∀ v ∈ closedBall (0:V) 1, Φ (μ v) = μ' (A v))
    (tip : ∀ v ∈ closedBall (0:V) 1, Φ (ν v) = ν' (B v))
    {σ : P → X} {σ' : P → Y} {Wi Wo Wi' Wo' : Set P}
    (low : ∀ p ∈ Wi, σ p = μ (innerCollar F p))
    (high : ∀ p ∈ Wo, σ p = ν (outerCollar H p))
    (low' : ∀ p ∈ Wi', σ' p = μ' (innerCollar G p))
    (high' : ∀ p ∈ Wo', σ' p = ν' (outerCollar K p))
    {p : P} (hp : p.2 ∈ closedBall (0:E) s) :
    (p ∈ Wi → seamTurn O p ∈ Wi' → -1/4 ≤ p.1 → p.1 ≤ 0 → Φ (σ p) = σ' (seamTurn O p)) ∧
    (p ∈ Wo → seamTurn O p ∈ Wo' → 0 ≤ p.1 → p.1 ≤ 1/4 → Φ (σ p) = σ' (seamTurn O p)) := by
  have form := seam_form_of_collar_match place hp
  constructor
  · intro h₁ h₂ lo hi
    have ball : innerCollar F p ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_innerCollar F (by linarith)]
      linarith
    rw [low p h₁,middle _ ball,form.1 lo,low' _ h₂]
  · intro h₁ h₂ lo hi
    have ball : outerCollar H p ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_outerCollar H (by linarith)]
      linarith
    rw [high p h₁,tip _ ball,form.2 hi,high' _ h₂]

omit [NeZero m] in
/-- A map which is the turn of the face parameter between two seam charts is
smooth on the image of every open set of seam coordinates on which the
conjugation holds. -/
theorem contDiffOn_of_seam_conjugation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (σ : OpenPartialHomeomorph P X)
    (smooth_symm : ContDiffOn ℝ ∞ σ.symm σ.target) {σ' : P → Y} {N N' : Set P}
    (hN : IsOpen N) (sub : N ⊆ σ.source) (smooth' : ContDiffOn ℝ ∞ σ' N')
    (O : E ≃ₗᵢ[ℝ] E) (turn : ∀ p ∈ N, seamTurn O p ∈ N') {Φ : X → Y}
    (conj : ∀ p ∈ N, Φ (σ p) = σ' (seamTurn O p)) :
    IsOpen (σ '' N) ∧ ContDiffOn ℝ ∞ Φ (σ '' N) := by
  refine ⟨σ.isOpen_image_of_subset_source hN sub,?_⟩
  have back : ContDiffOn ℝ ∞ σ.symm (σ '' N) := smooth_symm.mono (by
    rintro _ ⟨p,hp,rfl⟩
    exact σ.map_source (sub hp))
  have comp : ContDiffOn ℝ ∞ (σ' ∘ (seamTurn O ∘ σ.symm)) (σ '' N) :=
    smooth'.comp ((contDiff_seamTurn O).comp_contDiffOn back) (by
      rintro _ ⟨p,hp,rfl⟩
      change seamTurn O (σ.symm (σ p)) ∈ N'
      rw [σ.left_inv (sub hp)]
      exact turn p hp)
  refine comp.congr ?_
  rintro _ ⟨p,hp,rfl⟩
  change Φ (σ p) = σ' (seamTurn O (σ.symm (σ p)))
  rw [σ.left_inv (sub hp)]
  exact conj p hp

/-! ### The attachment quotient -/

/-- The three disks: the middle one, and one end for each label. -/
abbrev Disks (m : ℕ) : Type := RoundBall.Source (m+1) ⊕ (Bool × RoundBall.Source (m+1))

/-- The point of the middle face with parameter `x` is glued to the point of
the end face with the same parameter. -/
inductive Seam (f h : Bool → RoundBall.Source m → S) : Disks m → Disks m → Prop
  | glue (i : Bool) (x : RoundBall.Source m) :
      Seam f h (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x)))
        (Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x)))

/-- The three-disk attachment with its quotient topology. -/
abbrev Attachment (f h : Bool → RoundBall.Source m → S) : Type := Quot (Seam f h)

/-- The middle disk in the attachment. -/
def Attachment.middle (f h : Bool → RoundBall.Source m → S) (v : V) : Attachment f h :=
  Quot.mk _ (Sum.inl (RoundBall.sourceRetraction (m+1) v))

/-- An end in the attachment. -/
def Attachment.tip (f h : Bool → RoundBall.Source m → S) (i : Bool) (v : V) : Attachment f h :=
  Quot.mk _ (Sum.inr (i,RoundBall.sourceRetraction (m+1) v))

omit [NeZero m] in
/-- The two sides of a face are glued. -/
theorem Attachment.middle_face (f h : Bool → RoundBall.Source m → S) (i : Bool)
    (x : RoundBall.Source m) :
    Attachment.middle f h (f i x).val = Attachment.tip f h i (h i x).val := by
  have e₁ : RoundBall.sourceRetraction (m+1) (f i x).val =
      RoundBall.boundaryInclusion (m+1) (f i x) :=
    RoundBall.sourceRetraction_coe (m+1) (RoundBall.boundaryInclusion (m+1) (f i x))
  have e₂ : RoundBall.sourceRetraction (m+1) (h i x).val =
      RoundBall.boundaryInclusion (m+1) (h i x) :=
    RoundBall.sourceRetraction_coe (m+1) (RoundBall.boundaryInclusion (m+1) (h i x))
  unfold Attachment.middle Attachment.tip
  rw [e₁,e₂]
  exact Quot.sound (Seam.glue i x)

/-- The action of a norm-preserving map on the closed unit ball. -/
def ballMap (T : V → V) (norm : ∀ x, ‖T x‖ = ‖x‖) (v : RoundBall.Source (m+1)) :
    RoundBall.Source (m+1) :=
  ⟨T v.val,by
    rw [mem_closedBall_zero_iff,norm]
    exact mem_closedBall_zero_iff.mp v.property⟩

omit [NeZero m] in
theorem faceParameter_apply_symm (O : E ≃ₗᵢ[ℝ] E) (x : RoundBall.Source m) :
    faceParameter O (faceParameter O.symm x) = x :=
  Subtype.ext (O.apply_symm_apply x.val)

/-- Matching maps of the three disks which induce the same change of
parameter on both sides of each face. Only the faces themselves enter. -/
structure FaceMatch (f g h k : Bool → RoundBall.Source m → S) where
  A : V ≃ₘ[ℝ] V
  B : Bool → V ≃ₘ[ℝ] V
  O : Bool → E ≃ₗᵢ[ℝ] E
  normA : ∀ x, ‖A x‖ = ‖x‖
  normB : ∀ i x, ‖B i x‖ = ‖x‖
  placeA : ∀ i x, A (f i x).val = (g i (faceParameter (O i) x)).val
  placeB : ∀ i x, B i (h i x).val = (k i (faceParameter (O i) x)).val

/-- The inverse matching. -/
def FaceMatch.symm {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) : FaceMatch g f k h where
  A := M.A.symm
  B i := (M.B i).symm
  O i := (M.O i).symm
  normA x := by rw [←M.normA (M.A.symm x),M.A.apply_symm_apply]
  normB i x := by rw [←M.normB i ((M.B i).symm x),(M.B i).apply_symm_apply]
  placeA i x := by
    have eq := M.placeA i (faceParameter (M.O i).symm x)
    rw [faceParameter_apply_symm] at eq
    rw [←eq,M.A.symm_apply_apply]
  placeB i x := by
    have eq := M.placeB i (faceParameter (M.O i).symm x)
    rw [faceParameter_apply_symm] at eq
    rw [←eq,(M.B i).symm_apply_apply]

/-- The matching on the disjoint union of the three disks. -/
def FaceMatch.diskMap {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) : Disks m → Disks m :=
  Sum.map (ballMap M.A M.normA) (fun q => (q.1,ballMap (M.B q.1) (M.normB q.1) q.2))

omit [NeZero m] in
theorem FaceMatch.continuous_diskMap {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) : Continuous M.diskMap := by
  refine Continuous.sumMap ?_ ?_
  · exact (M.A.continuous.comp continuous_subtype_val).subtype_mk _
  · rw [continuous_prod_of_discrete_left]
    intro i
    exact continuous_const.prodMk
      (((M.B i).continuous.comp continuous_subtype_val).subtype_mk _)

omit [NeZero m] in
theorem FaceMatch.seam {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) {a b : Disks m} (r : Seam f h a b) :
    Seam g k (M.diskMap a) (M.diskMap b) := by
  cases r with
  | glue i x =>
    have e₁ : M.diskMap (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x))) =
        Sum.inl (RoundBall.boundaryInclusion (m+1) (g i (faceParameter (M.O i) x))) :=
      congrArg Sum.inl (Subtype.ext (M.placeA i x))
    have e₂ : M.diskMap (Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x))) =
        Sum.inr (i,RoundBall.boundaryInclusion (m+1) (k i (faceParameter (M.O i) x))) :=
      congrArg Sum.inr (Prod.ext rfl (Subtype.ext (M.placeB i x)))
    rw [e₁,e₂]
    exact Seam.glue i _

/-- The glued map of the attachments. -/
def FaceMatch.map {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) : Attachment f h → Attachment g k :=
  Quot.lift (fun a => Quot.mk _ (M.diskMap a)) (fun _ _ r => Quot.sound (M.seam r))

omit [NeZero m] in
theorem FaceMatch.continuous_map {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) : Continuous M.map :=
  continuous_quot_lift _ (continuous_quot_mk.comp M.continuous_diskMap)

omit [NeZero m] in
theorem FaceMatch.symm_diskMap {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) (a : Disks m) :
    M.symm.diskMap (M.diskMap a) = a := by
  rcases a with v | ⟨i,v⟩
  · exact congrArg Sum.inl (Subtype.ext (M.A.symm_apply_apply v.val))
  · exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext ((M.B i).symm_apply_apply v.val)))

omit [NeZero m] in
theorem FaceMatch.diskMap_symm {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) (a : Disks m) :
    M.diskMap (M.symm.diskMap a) = a := by
  rcases a with v | ⟨i,v⟩
  · exact congrArg Sum.inl (Subtype.ext (M.A.apply_symm_apply v.val))
  · exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext ((M.B i).apply_symm_apply v.val)))

/-- The glued map is a homeomorphism of the source attachment onto the target
attachment. -/
def FaceMatch.homeomorph {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) : Attachment f h ≃ₜ Attachment g k where
  toFun := M.map
  invFun := M.symm.map
  left_inv q := Quot.inductionOn q fun a => congrArg (Quot.mk _) (M.symm_diskMap a)
  right_inv q := Quot.inductionOn q fun a => congrArg (Quot.mk _) (M.diskMap_symm a)
  continuous_toFun := M.continuous_map
  continuous_invFun := M.symm.continuous_map

omit [NeZero m] in
/-- On the middle disk the glued map is the middle matching. -/
theorem FaceMatch.homeomorph_middle {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    M.homeomorph (Attachment.middle f h v) = Attachment.middle g k (M.A v) := by
  have hA : M.A v ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,M.normA]
    exact mem_closedBall_zero_iff.mp hv
  change Quot.mk _ (Sum.inl (ballMap M.A M.normA (RoundBall.sourceRetraction (m+1) v))) =
    Quot.mk _ (Sum.inl (RoundBall.sourceRetraction (m+1) (M.A v)))
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv,RoundBall.sourceRetraction_of_mem (m+1) hA]
  rfl

omit [NeZero m] in
/-- On each end the glued map is the end matching. -/
theorem FaceMatch.homeomorph_tip {f g h k : Bool → RoundBall.Source m → S}
    (M : FaceMatch f g h k) (i : Bool) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    M.homeomorph (Attachment.tip f h i v) = Attachment.tip g k i (M.B i v) := by
  have hB : M.B i v ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,M.normB]
    exact mem_closedBall_zero_iff.mp hv
  change Quot.mk _ (Sum.inr (i,ballMap (M.B i) (M.normB i)
      (RoundBall.sourceRetraction (m+1) v))) =
    Quot.mk _ (Sum.inr (i,RoundBall.sourceRetraction (m+1) (M.B i v)))
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv,RoundBall.sourceRetraction_of_mem (m+1) hB]
  rfl

/-- Prescribed open face charts. The attaching maps are their restrictions to
the closed unit disk. The glued homeomorphism of the two attachments is the
turn `(t,x) ↦ (t,O i x)` in the seam coordinates of the prescribed charts
themselves, on both sheets of each seam, for `|t| ≤ 1/4` and all labels in
the closed ball of radius `1 + ε`. -/
theorem attachment_homeomorph_of_open_charts
    (F G H K : Bool → E → S)
    (chart : ∀ u ∈ [F,G,H,K], ∀ i, ∃ U, OpenFaceChartOn (u i) U)
    (apartF : Disjoint (F false '' closedBall (0:E) 1) (F true '' closedBall (0:E) 1))
    (apartG : Disjoint (G false '' closedBall (0:E) 1) (G true '' closedBall (0:E) 1)) :
    ∃ (ε : ℝ) (M : FaceMatch (fun i (x : RoundBall.Source m) => F i x.val)
        (fun i (x : RoundBall.Source m) => G i x.val)
        (fun i (x : RoundBall.Source m) => H i x.val)
        (fun i (x : RoundBall.Source m) => K i x.val)),
      0 < ε ∧
      (∀ v ∈ closedBall (0:V) 1,
        M.homeomorph (Attachment.middle _ _ v) = Attachment.middle _ _ (M.A v)) ∧
      (∀ i, ∀ v ∈ closedBall (0:V) 1,
        M.homeomorph (Attachment.tip _ _ i v) = Attachment.tip _ _ i (M.B i v)) ∧
      ∀ i (p : P), p.2 ∈ closedBall (0:E) (1+ε) →
        (-1/4 ≤ p.1 → p.1 ≤ 0 →
          M.homeomorph (Attachment.middle _ _ (innerCollar (F i) p)) =
            Attachment.middle _ _ (innerCollar (G i) (seamTurn (M.O i) p))) ∧
        (0 ≤ p.1 → p.1 ≤ 1/4 →
          M.homeomorph (Attachment.tip _ _ i (outerCollar (H i) p)) =
            Attachment.tip _ _ i (outerCollar (K i) (seamTurn (M.O i) p))) := by
  obtain ⟨ε,A,B,O,hε,normA,normB,-,-,-,place⟩ :=
    match_open_attachment_diagrams F G H K chart apartF apartG
  have unit (x : RoundBall.Source m) : x.val ∈ closedBall (0:E) (1+ε) :=
    closedBall_subset_closedBall (by linarith) x.property
  let M : FaceMatch (fun i (x : RoundBall.Source m) => F i x.val)
      (fun i (x : RoundBall.Source m) => G i x.val)
      (fun i (x : RoundBall.Source m) => H i x.val)
      (fun i (x : RoundBall.Source m) => K i x.val) := {
    A := A
    B := B
    O := O
    normA := normA
    normB := normB
    placeA := fun i x => by
      have eq := (place i x.val (unit x) 1 (by norm_num)).1
      rw [one_smul,one_smul] at eq
      exact eq
    placeB := fun i x => by
      have eq := (place i x.val (unit x) 1 (by norm_num)).2
      rw [one_smul,one_smul] at eq
      exact eq }
  refine ⟨ε,M,hε,fun v hv => M.homeomorph_middle hv,fun i v hv => M.homeomorph_tip i hv,?_⟩
  intro i p hp
  have form := seam_form_of_collar_match (place i) hp
  constructor
  · intro lo hi
    have ball : innerCollar (F i) p ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_innerCollar (F i) (by linarith)]
      linarith
    rw [M.homeomorph_middle ball]
    exact congrArg (Attachment.middle _ _) (form.1 lo)
  · intro lo hi
    have ball : outerCollar (H i) p ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_outerCollar (H i) (by linarith)]
      linarith
    rw [M.homeomorph_tip i ball]
    exact congrArg (Attachment.tip _ _ i) (form.2 hi)

/-- Two arbitrary three-disk attachments, with no relative framing
condition. The matching maps glue to a homeomorphism of the source attachment
onto the target attachment. It is a norm-preserving diffeomorphism on each of
the three disks. In the seam coordinates of open face charts extending the
four attaching maps, it is the turn `(t,x) ↦ (t,O i x)` of the face parameter
on both sheets of each seam, for `|t| ≤ 1/4` and all labels in the closed
ball of radius `1 + ε`. -/
theorem attachment_homeomorph_past_rims
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true))) :
    ∃ (F G H K : Bool → E → S) (ε : ℝ) (M : FaceMatch f g h k),
      0 < ε ∧
      (∀ i (x : RoundBall.Source m), F i x.val = f i x ∧ G i x.val = g i x ∧
        H i x.val = h i x ∧ K i x.val = k i x) ∧
      (∀ u ∈ [F,G,H,K], ∀ i, ∃ U, OpenFaceChartOn (u i) U) ∧
      (∀ v ∈ closedBall (0:V) 1,
        M.homeomorph (Attachment.middle f h v) = Attachment.middle g k (M.A v)) ∧
      (∀ i, ∀ v ∈ closedBall (0:V) 1,
        M.homeomorph (Attachment.tip f h i v) = Attachment.tip g k i (M.B i v)) ∧
      ∀ i (p : P), p.2 ∈ closedBall (0:E) (1+ε) →
        (-1/4 ≤ p.1 → p.1 ≤ 0 →
          M.homeomorph (Attachment.middle f h (innerCollar (F i) p)) =
            Attachment.middle g k (innerCollar (G i) (seamTurn (M.O i) p))) ∧
        (0 ≤ p.1 → p.1 ≤ 1/4 →
          M.homeomorph (Attachment.tip f h i (outerCollar (H i) p)) =
            Attachment.tip g k i (outerCollar (K i) (seamTurn (M.O i) p))) := by
  obtain ⟨F,G,H,K,ε,A,B,O,hε,ext,charts,normA,normB,-,-,-,place⟩ :=
    match_attachment_diagrams_past_rims f g h k smooth inj reg apartf apartg
  have unit (x : RoundBall.Source m) : x.val ∈ closedBall (0:E) (1+ε) :=
    closedBall_subset_closedBall (by linarith) x.property
  let M : FaceMatch f g h k := {
    A := A
    B := B
    O := O
    normA := normA
    normB := normB
    placeA := fun i x => by
      have eq := (place i x.val (unit x) 1 (by norm_num)).1
      rw [one_smul,one_smul,(ext i x).1] at eq
      rw [eq]
      exact congrArg Subtype.val ((ext i (faceParameter (O i) x)).2.1)
    placeB := fun i x => by
      have eq := (place i x.val (unit x) 1 (by norm_num)).2
      rw [one_smul,one_smul,(ext i x).2.2.1] at eq
      rw [eq]
      exact congrArg Subtype.val ((ext i (faceParameter (O i) x)).2.2.2) }
  refine ⟨F,G,H,K,ε,M,hε,ext,charts,fun v hv => M.homeomorph_middle hv,
    fun i v hv => M.homeomorph_tip i hv,?_⟩
  intro i p hp
  have form := seam_form_of_collar_match (place i) hp
  constructor
  · intro lo hi
    have ball : innerCollar (F i) p ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_innerCollar (F i) (by linarith)]
      linarith
    rw [M.homeomorph_middle ball]
    exact congrArg (Attachment.middle g k) (form.1 lo)
  · intro lo hi
    have ball : outerCollar (H i) p ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_outerCollar (H i) (by linarith)]
      linarith
    rw [M.homeomorph_tip i ball]
    exact congrArg (Attachment.tip g k i) (form.2 hi)

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.seam_form_of_collar_match,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.glued_map_in_seam_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiffOn_of_seam_conjugation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Attachment.middle_face,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.FaceMatch.homeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.FaceMatch.homeomorph_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.FaceMatch.homeomorph_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_homeomorph_of_open_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_homeomorph_past_rims] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_homeomorph_past_rims
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_homeomorph_of_open_charts
