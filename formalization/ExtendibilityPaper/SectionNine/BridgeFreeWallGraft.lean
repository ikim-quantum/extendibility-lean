import ExtendibilityPaper.SectionNine.BridgeCapRoundingComparison
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Grafting a model body onto a domain along a flat boundary disk.

The ambient space is a product `Y × ℝ` with height coordinate `τ`. A set `X`
has a flat supporting patch when, over the ball of radius two and for
heights in `(-1,4)`, it is the lower half space `τ ≤ 0`. The model is the
dome: the points over the unit ball between height zero and an explicit
bump of height three. The graft is the union of `X` and the dome. They meet
exactly along the base disk of the dome, and the graft is a subgraph in the
box, so the junction is smooth whenever the boundary of `X` is.

The graft is the image of `X` under a diffeomorphism of the ambient space
which keeps every vertical line, and is the identity off the box
`‖y‖ < 1`, `-1/2 < τ < 7/2`. The same holds after the dome is moved by any
ambient diffeomorphism which fixes `X` pointwise, which places the model
anywhere in the complement of `X` along the same base disk. Hence a
parametrization of the graft by the closed unit ball gives one of `X`. Only
this implication is stated.

A set which is a subgraph `τ ≤ w y` over the ball of radius two is brought
to a flat supporting patch by the vertical shear by `w`.

Nothing is assumed about `X` away from the patch: it need not be bounded,
connected, or a topological ball. The bridge structure of the model inside
the dome, its marked annuli and its physical immersion, are not constructed
here. Any marks placed in the core cylinder of the dome lie in the interior
of the graft.

Audit and file by Claude Fable 5.2. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (Y) in
/-- The bump which is one on the ball of radius one half and vanishes off
the unit ball. -/
def domeBump : ContDiffBump (0:Y) := ⟨1 / 2,1,by norm_num,by norm_num⟩

/-- The height of the model dome. -/
def domeHeight (y : Y) : ℝ := 3 * domeBump Y y

theorem contDiff_domeHeight : ContDiff ℝ ∞ (domeHeight (Y:=Y)) :=
  contDiff_const.mul (domeBump Y).contDiff

theorem domeHeight_nonneg (y : Y) : 0 ≤ domeHeight y :=
  mul_nonneg (by norm_num) (domeBump Y).nonneg

theorem domeHeight_le (y : Y) : domeHeight y ≤ 3 := by
  have := (domeBump Y).le_one (x:=y)
  unfold domeHeight
  linarith

theorem domeHeight_of_far {y : Y} (far : 1 ≤ ‖y‖) : domeHeight y = 0 := by
  have zero : domeBump Y y = 0 := (domeBump Y).zero_of_le_dist (by
    rw [dist_zero_right]
    exact far)
  rw [domeHeight,zero,mul_zero]

theorem domeHeight_of_near {y : Y} (near : ‖y‖ ≤ 1 / 2) : domeHeight y = 3 := by
  have one : domeBump Y y = 1 := (domeBump Y).one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right]
    exact near)
  rw [domeHeight,one,mul_one]

/-- The model dome. -/
def dome : Set (Y × ℝ) := {q | ‖q.1‖ ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ domeHeight q.1}

/-- A flat supporting patch: over the ball of radius two and for heights in
`(-1,4)` the set is the lower half space. -/
def FlatPatch (X : Set (Y × ℝ)) : Prop :=
  ∀ (y : Y) (τ : ℝ), ‖y‖ < 2 → -1 < τ → τ < 4 → ((y,τ) ∈ X ↔ τ ≤ 0)

/-- In the box the graft is the subgraph of the dome height. -/
theorem graft_iff_subgraph {X : Set (Y × ℝ)} (flat : FlatPatch X) {y : Y} {τ : ℝ}
    (hy : ‖y‖ < 2) (lo : -1 < τ) (hi : τ < 4) : (y,τ) ∈ X ∪ dome ↔ τ ≤ domeHeight y := by
  constructor
  · rintro (h|h)
    · exact ((flat y τ hy lo hi).mp h).trans (domeHeight_nonneg y)
    · exact h.2.2
  · intro h
    by_cases neg : τ ≤ 0
    · exact Or.inl ((flat y τ hy lo hi).mpr neg)
    · refine Or.inr ⟨?_,(not_le.mp neg).le,h⟩
      by_contra far
      rw [domeHeight_of_far (not_le.mp far).le] at h
      exact neg h

/-- The dome meets a set with a flat supporting patch exactly in its base
disk. -/
theorem dome_inter {X : Set (Y × ℝ)} (flat : FlatPatch X) :
    X ∩ dome = {q : Y × ℝ | ‖q.1‖ ≤ 1 ∧ q.2 = 0} := by
  ext ⟨y,τ⟩
  constructor
  · rintro ⟨hX,hy,lo,hi⟩
    have hy' : ‖y‖ ≤ 1 := hy
    have lo' : 0 ≤ τ := lo
    have hi' : τ ≤ domeHeight y := hi
    have top := domeHeight_le y
    exact ⟨hy',le_antisymm ((flat y τ (by linarith) (by linarith) (by linarith)).mp hX) lo'⟩
  · rintro ⟨hy,zero⟩
    have hy' : ‖y‖ ≤ 1 := hy
    have zero' : τ = 0 := zero
    subst zero'
    exact ⟨(flat y 0 (by linarith) (by norm_num) (by norm_num)).mpr le_rfl,hy',le_rfl,
      domeHeight_nonneg y⟩

/-- The core cylinder of the dome lies in the interior of the graft. -/
theorem dome_core_subset_interior (X : Set (Y × ℝ)) :
    {q : Y × ℝ | ‖q.1‖ < 1 / 2 ∧ 0 < q.2 ∧ q.2 < 3} ⊆ interior (X ∪ dome) := by
  apply interior_maximal
  · rintro ⟨y,τ⟩ ⟨hy,lo,hi⟩
    have hy' : ‖y‖ < 1 / 2 := hy
    have lo' : 0 < τ := lo
    have hi' : τ < 3 := hi
    refine Or.inr ⟨by linarith,lo'.le,?_⟩
    change τ ≤ domeHeight y
    rw [domeHeight_of_near hy'.le]
    exact hi'.le
  · exact (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

/-- The graft of the dome. A set with a flat supporting patch is mapped
onto its union with the dome by a diffeomorphism of the ambient space which
keeps every vertical line and is the identity off the box. -/
theorem exists_dome_graft {X : Set (Y × ℝ)} (flat : FlatPatch X) :
    ∃ H : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ), (∀ q, (H q).1 = q.1) ∧
      (∀ q : Y × ℝ, (1 ≤ ‖q.1‖ ∨ q.2 ≤ -(1 / 2) ∨ 7 / 2 ≤ q.2) → H q = q) ∧
      H '' X = X ∪ dome := by
  have bounded : ∀ y : Y, |domeHeight y - 0| ≤ 3 := by
    intro y
    rw [sub_zero,abs_of_nonneg (domeHeight_nonneg y)]
    exact domeHeight_le y
  obtain ⟨D,dfst,-,dcut,dfix⟩ := compare_seam_graphs (X:=Y) (fun _ => (0:ℝ)) domeHeight
    contDiff_const contDiff_domeHeight 3 bounded (w:=1 / 2) (by norm_num)
  have fixed : ∀ q : Y × ℝ, (1 ≤ ‖q.1‖ ∨ q.2 ≤ -(1 / 2) ∨ 7 / 2 ≤ q.2) → D q = q := by
    rintro ⟨y,τ⟩ h
    apply dfix
    rcases h with far|low|high
    · left
      exact (domeHeight_of_far far).symm
    · right; left
      have low' : τ ≤ -(1 / 2) := low
      rw [min_eq_left (domeHeight_nonneg y)]
      linarith
    · right; right
      have high' : 7 / 2 ≤ τ := high
      rw [max_eq_right (domeHeight_nonneg y)]
      linarith [domeHeight_le y]
  have member : ∀ q : Y × ℝ, D q ∈ X ∪ dome ↔ q ∈ X := by
    rintro ⟨y,τ⟩
    by_cases still : 1 ≤ ‖y‖ ∨ τ ≤ -(1 / 2) ∨ 7 / 2 ≤ τ
    · rw [fixed (y,τ) still]
      refine ⟨?_,Or.inl⟩
      rintro (h|⟨hy,lo,hi⟩)
      · exact h
      · have hy' : ‖y‖ ≤ 1 := hy
        have lo' : 0 ≤ τ := lo
        have hi' : τ ≤ domeHeight y := hi
        have top := domeHeight_le y
        rcases still with far|low|high
        · rw [domeHeight_of_far far] at hi'
          exact (flat y τ (by linarith) (by linarith) (by linarith)).mpr hi'
        · linarith
        · linarith
    · have near : ‖y‖ < 1 := by
        by_contra h
        exact still (Or.inl (not_lt.mp h))
      have lo : -(1 / 2) < τ := by
        by_contra h
        exact still (Or.inr (Or.inl (not_lt.mp h)))
      have hi : τ < 7 / 2 := by
        by_contra h
        exact still (Or.inr (Or.inr (not_lt.mp h)))
      have first : (D (y,τ)).1 = y := dfst y τ
      have form : D (y,τ) = (y,(D (y,τ)).2) := Prod.ext first rfl
      have moved : ¬ (1 ≤ ‖(D (y,τ)).1‖ ∨ (D (y,τ)).2 ≤ -(1 / 2) ∨ 7 / 2 ≤ (D (y,τ)).2) := by
        intro h
        have again : D (D (y,τ)) = D (y,τ) := fixed _ h
        have same : D (y,τ) = (y,τ) := D.injective again
        rw [same] at h
        exact still h
      have lo' : -(1 / 2) < (D (y,τ)).2 := by
        by_contra h
        exact moved (Or.inr (Or.inl (not_lt.mp h)))
      have hi' : (D (y,τ)).2 < 7 / 2 := by
        by_contra h
        exact moved (Or.inr (Or.inr (not_lt.mp h)))
      rw [form,graft_iff_subgraph flat (by linarith) (by linarith) (by linarith),
        flat y τ (by linarith) (by linarith) (by linarith)]
      exact (dcut y τ).1
  refine ⟨D,fun q => dfst q.1 q.2,fixed,?_⟩
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (member p).mpr hp
  · intro hq
    exact ⟨D.symm q,(member _).mp (by rw [D.apply_symm_apply]; exact hq),D.apply_symm_apply q⟩

/-- The graft of a moved dome. The dome is moved by an ambient
diffeomorphism which fixes `X` pointwise. The union of `X` and the moved
dome is the image of `X` under an ambient diffeomorphism. -/
theorem exists_moved_dome_graft {X : Set (Y × ℝ)} (flat : FlatPatch X)
    (Θ : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ)) (fixX : ∀ q ∈ X, Θ q = q) :
    ∃ H : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ), H '' X = X ∪ Θ '' dome := by
  obtain ⟨H,-,-,image⟩ := exists_dome_graft flat
  refine ⟨H.trans Θ,?_⟩
  have keep : Θ '' X = X := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [fixX p hp]
      exact hp
    · intro hq
      exact ⟨q,hq,fixX q hq⟩
  change (Θ ∘ H) '' X = X ∪ Θ '' dome
  rw [image_comp,image,image_union,keep]

/-- A parametrization of the graft by the closed unit ball gives one of
`X`. The dome may be moved by any ambient diffeomorphism fixing `X`. -/
theorem disk_of_graft_disk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set (Y × ℝ)} (flat : FlatPatch X) (Θ : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ))
    (fixX : ∀ q ∈ X, Θ q = q) (Z : V ≃ₘ[ℝ] (Y × ℝ))
    (disk : Z '' closedBall 0 1 = X ∪ Θ '' dome) :
    ∃ Z' : V ≃ₘ[ℝ] (Y × ℝ), Z' '' closedBall 0 1 = X := by
  obtain ⟨H,image⟩ := exists_moved_dome_graft flat Θ fixX
  refine ⟨Z.trans H.symm,?_⟩
  change (H.symm ∘ Z) '' closedBall 0 1 = X
  rw [image_comp,disk,←image]
  exact H.toEquiv.symm_image_image X

/-- The graft in an ambient space identified with the product by a global
chart `J`. -/
theorem disk_of_chart_graft_disk {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : (Y × ℝ) ≃ₘ[ℝ] E) {X : Set E}
    (flat : FlatPatch (J ⁻¹' X)) (Θ : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ))
    (fixX : ∀ q ∈ J ⁻¹' X, Θ q = q) (Z : V ≃ₘ[ℝ] E)
    (disk : Z '' closedBall 0 1 = X ∪ J '' (Θ '' dome)) :
    ∃ Z' : V ≃ₘ[ℝ] E, Z' '' closedBall 0 1 = X := by
  have back : J.symm '' (X ∪ J '' (Θ '' dome)) = J ⁻¹' X ∪ Θ '' dome := by
    rw [image_union]
    congr 1
    · exact J.toEquiv.symm.image_eq_preimage_symm X
    · exact J.toEquiv.symm_image_image _
  obtain ⟨Z₀,body⟩ := disk_of_graft_disk flat Θ fixX (Z.trans J.symm) (by
    change (J.symm ∘ Z) '' closedBall 0 1 = _
    rw [image_comp,disk,back])
  refine ⟨Z₀.trans J,?_⟩
  change (J ∘ Z₀) '' closedBall 0 1 = X
  rw [image_comp,body]
  exact image_preimage_eq X J.surjective

/-- The two marks of the model: closed product balls of radius one quarter
on the axis of the dome, at heights one and two. -/
def graftMark (Y : Type*) [NormedAddCommGroup Y] (i : Bool) : Set (Y × ℝ) :=
  closedBall ((0:Y),if i then (2:ℝ) else 1) (1 / 4)

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem mem_graftMark {i : Bool} {q : Y × ℝ} :
    q ∈ graftMark Y i ↔ ‖q.1‖ ≤ 1 / 4 ∧ |q.2 - (if i then (2:ℝ) else 1)| ≤ 1 / 4 := by
  rw [graftMark,mem_closedBall,Prod.dist_eq,max_le_iff,dist_zero_right,Real.dist_eq]

/-- Both marks lie in the interior of the graft. -/
theorem graftMark_subset_interior (X : Set (Y × ℝ)) (i : Bool) :
    graftMark Y i ⊆ interior (X ∪ dome) := by
  intro q hq
  obtain ⟨hy,hτ⟩ := mem_graftMark.mp hq
  obtain ⟨lo,hi⟩ := abs_le.mp hτ
  apply dome_core_subset_interior X
  refine ⟨by linarith,?_,?_⟩ <;> cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] at lo hi <;>
    linarith

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The two marks are disjoint. -/
theorem graftMark_disjoint : Disjoint (graftMark Y false) (graftMark Y true) := by
  rw [disjoint_left]
  intro q h0 h1
  have a := (abs_le.mp (mem_graftMark.mp h0).2).2
  have b := (abs_le.mp (mem_graftMark.mp h1).2).1
  simp only [Bool.false_eq_true,ite_false,ite_true] at a b
  linarith

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The marks do not meet a set with a flat supporting patch. -/
theorem graftMark_disjoint_base {X : Set (Y × ℝ)} (flat : FlatPatch X) (i : Bool) :
    Disjoint (graftMark Y i) X := by
  rw [disjoint_left]
  rintro ⟨y,τ⟩ hq hX
  obtain ⟨hy,hτ⟩ := mem_graftMark.mp hq
  obtain ⟨lo,hi⟩ := abs_le.mp hτ
  have hy' : ‖y‖ ≤ 1 / 4 := hy
  have height : 3 / 4 ≤ τ ∧ τ ≤ 9 / 4 := by
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] at lo hi <;>
      exact ⟨by linarith,by linarith⟩
  have := (flat y τ (by linarith) (by linarith) (by linarith)).mp hX
  linarith

/-- The grafted material. With the two marks removed, the graft is the
image, under the diffeomorphism of `exists_dome_graft`, of `X` with two
sets removed from its interior. The marks are untouched in the graft: they
are removed after the diffeomorphism. -/
theorem exists_dome_graft_material {X : Set (Y × ℝ)} (flat : FlatPatch X) :
    ∃ H : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ),
      (∀ q : Y × ℝ, (1 ≤ ‖q.1‖ ∨ q.2 ≤ -(1 / 2) ∨ 7 / 2 ≤ q.2) → H q = q) ∧
      H '' X = X ∪ dome ∧
      (∀ i, H ⁻¹' graftMark Y i ⊆ interior X) ∧
      H '' (X \ (H ⁻¹' graftMark Y false ∪ H ⁻¹' graftMark Y true)) =
        (X ∪ dome) \ (graftMark Y false ∪ graftMark Y true) := by
  obtain ⟨H,-,fixed,image⟩ := exists_dome_graft flat
  refine ⟨H,fixed,image,?_,?_⟩
  · intro i
    have pre : H ⁻¹' (X ∪ dome) = X := by
      rw [←image]
      exact H.injective.preimage_image X
    have inner : H ⁻¹' interior (X ∪ dome) = interior X := by
      have h := H.toHomeomorph.preimage_interior (X ∪ dome)
      change H ⁻¹' interior (X ∪ dome) = interior (H ⁻¹' (X ∪ dome)) at h
      rw [h,pre]
    rw [←inner]
    exact preimage_mono (graftMark_subset_interior X i)
  · ext q
    constructor
    · rintro ⟨p,⟨hp,hn⟩,rfl⟩
      have mem : H p ∈ X ∪ dome := by
        rw [←image]
        exact ⟨p,hp,rfl⟩
      refine ⟨mem,?_⟩
      rintro (h|h)
      · exact hn (Or.inl h)
      · exact hn (Or.inr h)
    · rintro ⟨hq,hn⟩
      rw [←image] at hq
      obtain ⟨p,hp,rfl⟩ := hq
      exact ⟨p,⟨hp,fun h => hn (h.elim Or.inl Or.inr)⟩,rfl⟩

/-- The vertical shear by a smooth function. -/
def wallShear (w : Y → ℝ) (sw : ContDiff ℝ ∞ w) : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ) where
  toFun q := (q.1,q.2 - w q.1)
  invFun q := (q.1,q.2 + w q.1)
  left_inv q := by
    refine Prod.ext rfl ?_
    change q.2 - w q.1 + w q.1 = q.2
    ring
  right_inv q := by
    refine Prod.ext rfl ?_
    change q.2 + w q.1 - w q.1 = q.2
    ring
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.sub (sw.comp contDiff_fst))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.add (sw.comp contDiff_fst))).contMDiff

omit [FiniteDimensional ℝ Y] in
theorem wallShear_apply (w : Y → ℝ) (sw : ContDiff ℝ ∞ w) (q : Y × ℝ) :
    wallShear w sw q = (q.1,q.2 - w q.1) := rfl

omit [FiniteDimensional ℝ Y] in
/-- Straightening of a graph patch. A set which, over the ball of radius
two and for heights in `(-2,5)`, is the subgraph of a smooth function
bounded by one there, has a flat supporting patch after the vertical shear
by that function. -/
theorem flatPatch_wallShear {X : Set (Y × ℝ)} {w : Y → ℝ} (sw : ContDiff ℝ ∞ w)
    (bound : ∀ y, ‖y‖ < 2 → |w y| ≤ 1)
    (graph : ∀ (y : Y) (τ : ℝ), ‖y‖ < 2 → -2 < τ → τ < 5 → ((y,τ) ∈ X ↔ τ ≤ w y)) :
    FlatPatch (wallShear w sw '' X) := by
  intro y τ hy lo hi
  obtain ⟨b1,b2⟩ := abs_le.mp (bound y hy)
  have key : (y,τ) ∈ wallShear w sw '' X ↔ (y,τ + w y) ∈ X := by
    constructor
    · rintro ⟨⟨y',τ'⟩,hp,eq⟩
      rw [wallShear_apply] at eq
      have ey : y' = y := congrArg Prod.fst eq
      have eτ : τ' - w y' = τ := congrArg Prod.snd eq
      subst ey
      have back : τ + w y' = τ' := by linarith
      rw [back]
      exact hp
    · intro h
      refine ⟨(y,τ + w y),h,?_⟩
      rw [wallShear_apply]
      refine Prod.ext rfl ?_
      change τ + w y - w y = τ
      ring
  rw [key,graph y (τ + w y) hy (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- The graft onto a graph patch. The set `X` is a subgraph over the ball
of radius two. After the shear the dome, moved by any ambient
diffeomorphism fixing the sheared set, is attached. If the result is
parametrized by the closed unit ball, so is `X`. -/
theorem disk_of_graph_patch_graft_disk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set (Y × ℝ)} {w : Y → ℝ} (sw : ContDiff ℝ ∞ w) (bound : ∀ y, ‖y‖ < 2 → |w y| ≤ 1)
    (graph : ∀ (y : Y) (τ : ℝ), ‖y‖ < 2 → -2 < τ → τ < 5 → ((y,τ) ∈ X ↔ τ ≤ w y))
    (Θ : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ)) (fixX : ∀ q ∈ wallShear w sw '' X, Θ q = q)
    (Z : V ≃ₘ[ℝ] (Y × ℝ))
    (disk : Z '' closedBall 0 1 = wallShear w sw '' X ∪ Θ '' dome) :
    ∃ Z' : V ≃ₘ[ℝ] (Y × ℝ), Z' '' closedBall 0 1 = X := by
  obtain ⟨Z₁,body⟩ := disk_of_graft_disk (flatPatch_wallShear sw bound graph) Θ fixX Z disk
  refine ⟨Z₁.trans (wallShear w sw).symm,?_⟩
  change ((wallShear w sw).symm ∘ Z₁) '' closedBall 0 1 = X
  rw [image_comp,body]
  exact (wallShear w sw).toEquiv.symm_image_image X

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.exists_dome_graft,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.dome_inter,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.disk_of_graft_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.flatPatch_wallShear,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.disk_of_chart_graft_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.exists_dome_graft_material,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.disk_of_graph_patch_graft_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FreeWallGraft.disk_of_graph_patch_graft_disk
