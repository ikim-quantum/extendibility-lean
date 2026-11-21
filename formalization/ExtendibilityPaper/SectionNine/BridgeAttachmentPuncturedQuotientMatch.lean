import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotient

/-! The punctured attachments of two arbitrary closed attaching diagrams with
arbitrary holes are homeomorphic, with labels.

The matching maps of the closed diagrams are taken past the rims in open face
charts. Each end map is then corrected by `match_interior_hole` so that it
sends the source hole of its end onto the target hole. The correction leaves
the map unchanged outside a smaller ball, so the three maps still induce the
same change of parameter on both sides of each face, and each end map still
maps the closed unit ball onto itself. They form a `BallMatch`.

One depth `δ` serves every conclusion: both end maps are uncorrected at
radius at least `1 - δ`, and all four holes lie in the open ball of that
radius. So the two sheets of each seam at levels up to `δ` lie in the
punctured attachments, and there the glued homeomorphism is the turn of the
face parameter, for all labels in the closed ball of radius `1 + ε`. -/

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

omit [NeZero m] in
/-- A compact subset of the open unit ball lies in a smaller open ball. -/
theorem exists_radius_of_subset_ball {K : Set V} (hc : IsCompact K) (inside : K ⊆ ball (0:V) 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ K ⊆ ball (0:V) t := by
  by_cases ne : K.Nonempty
  · obtain ⟨q,hq,largest⟩ := hc.exists_isMaxOn ne continuous_norm.continuousOn
    have small := mem_ball_zero_iff.mp (inside hq)
    refine ⟨(‖q‖+1)/2,by positivity,by linarith,fun x hx => mem_ball_zero_iff.mpr ?_⟩
    exact (largest hx).trans_lt (by linarith)
  · exact ⟨1/2,by norm_num,by norm_num,fun _ hx => (ne ⟨_,hx⟩).elim⟩

omit [NeZero m] in
/-- An end is its annular piece together with its hole. -/
theorem ball_eq_annulus_union_hole {X : SmoothDiskEmbedding (m+1)}
    (inside : X.image ⊆ ball (0:V) 1) :
    closedBall (0:V) 1 = (closedBall (0:V) 1 \ interior X.image) ∪ X.image := by
  ext v
  constructor
  · intro hv
    by_cases hin : v ∈ interior X.image
    · exact Or.inr (interior_subset hin)
    · exact Or.inl ⟨hv,hin⟩
  · rintro (⟨hv,-⟩ | hv)
    · exact hv
    · exact ball_subset_closedBall (inside hv)

/-- Closed attaching diagrams with prescribed open face charts `Fc`, `Gc`,
`Hc`, `Kc` extending the four attaching maps, and an arbitrary smooth hole
strictly inside each of the four ends. There is a ball-preserving matching
`M` such that:

* the middle map preserves the norm and each end map sends its source hole
  onto its target hole;
* the glued homeomorphism `M.homeomorph` maps the punctured source onto the
  punctured target, each annular piece onto its counterpart and each labeled
  hole boundary onto its counterpart;
* at radius at least `1 - δ` and for labels in the closed ball of radius
  `1 + ε` both maps are the radial product of the turn `M.O i`;
* on both sheets of each seam, at levels up to `δ`, the glued homeomorphism
  is the turn `(t,x) ↦ (t,M.O i x)` in the seam coordinates of the prescribed
  charts.

All four holes lie in the open ball of radius `1 - δ`, so the sheets at these
levels are in the punctured attachments. The two faces of each middle disk
are still disjoint in their charts at radius `1 + ε`. -/
theorem punctured_attachment_homeomorph_of_open_charts
    (f g h k : Bool → RoundBall.Source m → S) (Fc Gc Hc Kc : Bool → E → S)
    (ext : ∀ i (x : RoundBall.Source m), Fc i x.val = f i x ∧ Gc i x.val = g i x ∧
      Hc i x.val = h i x ∧ Kc i x.val = k i x)
    (charts : ∀ u ∈ [Fc,Gc,Hc,Kc], ∀ i, ∃ U, OpenFaceChartOn (u i) U)
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true)))
    (X Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ (ε δ : ℝ) (M : BallMatch f g h k),
      0 < ε ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      (∀ x, ‖M.A x‖ = ‖x‖) ∧
      (∀ i, (X i).image ⊆ ball (0:V) (1-δ) ∧ (Y i).image ⊆ ball (0:V) (1-δ)) ∧
      (∀ i, M.C i '' (X i).image = (Y i).image) ∧
      M.homeomorph '' Attachment.punctured f h X = Attachment.punctured g k Y ∧
      (∀ i, M.homeomorph '' Attachment.annulus f h i (X i) =
        Attachment.annulus g k i (Y i)) ∧
      (∀ i, M.homeomorph '' Attachment.holeBoundary f h i (X i) =
        Attachment.holeBoundary g k i (Y i)) ∧
      Disjoint (Fc false '' closedBall (0:E) (1+ε)) (Fc true '' closedBall (0:E) (1+ε)) ∧
      Disjoint (Gc false '' closedBall (0:E) (1+ε)) (Gc true '' closedBall (0:E) (1+ε)) ∧
      (∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 1-δ ≤ r →
        M.A (r • (Fc i x).val) = r • (Gc i (M.O i x)).val ∧
        M.C i (r • (Hc i x).val) = r • (Kc i (M.O i x)).val) ∧
      ∀ i (p : P), p.2 ∈ closedBall (0:E) (1+ε) →
        (-δ ≤ p.1 → p.1 ≤ 0 →
          M.homeomorph (Attachment.middle f h (innerCollar (Fc i) p)) =
            Attachment.middle g k (innerCollar (Gc i) (seamTurn (M.O i) p))) ∧
        (0 ≤ p.1 → p.1 ≤ δ →
          M.homeomorph (Attachment.tip f h i (outerCollar (Hc i) p)) =
            Attachment.tip g k i (outerCollar (Kc i) (seamTurn (M.O i) p))) := by
  have image {u : RoundBall.Source m → S} {W : E → S}
      (e : ∀ x : RoundBall.Source m, W x.val = u x) : W '' closedBall (0:E) 1 ⊆ range u := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(e ⟨x,hx⟩).symm⟩
  obtain ⟨ε,A,B,O,hε,normA,normB,-,disjF,disjG,place⟩ :=
    match_open_attachment_diagrams Fc Gc Hc Kc charts
      (apartf.mono (image fun x => (ext false x).1) (image fun x => (ext true x).1))
      (apartg.mono (image fun x => (ext false x).2.1) (image fun x => (ext true x).2.1))
  choose C u _ usmall agree holes annulus _ using fun i =>
    match_interior_hole (X i) (Y i) (insideX i) (insideY i) (B i) (normB i)
  choose a _ asmall aX using fun i =>
    exists_radius_of_subset_ball (X i).isCompact_image (insideX i)
  choose b _ bsmall bY using fun i =>
    exists_radius_of_subset_ball (Y i).isCompact_image (insideY i)
  obtain ⟨t,ht⟩ : ∃ t : ℝ, t = max (3/4) (max (max (u false) (u true))
      (max (max (a false) (a true)) (max (b false) (b true)))) := ⟨_,rfl⟩
  have t34 : 3/4 ≤ t := ht ▸ le_max_left _ _
  have t1 : t < 1 := ht ▸ max_lt (by norm_num) (max_lt (max_lt (usmall false) (usmall true))
    (max_lt (max_lt (asmall false) (asmall true)) (max_lt (bsmall false) (bsmall true))))
  have tu (i : Bool) : u i ≤ t := by
    rw [ht]
    cases i
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have ta (i : Bool) : a i ≤ t := by
    rw [ht]
    cases i
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  have tb (i : Bool) : b i ≤ t := by
    rw [ht]
    cases i
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = 1-t := ⟨_,rfl⟩
  have unit (x : RoundBall.Source m) : x.val ∈ closedBall (0:E) (1+ε) :=
    closedBall_subset_closedBall (by linarith) x.property
  have ballC (i : Bool) : C i '' closedBall (0:V) 1 = closedBall (0:V) 1 := by
    calc C i '' closedBall (0:V) 1
        = C i '' ((closedBall (0:V) 1 \ interior (X i).image) ∪ (X i).image) :=
          congrArg (fun W => C i '' W) (ball_eq_annulus_union_hole (insideX i))
      _ = (closedBall (0:V) 1 \ interior (Y i).image) ∪ (Y i).image := by
          rw [image_union,annulus i,holes i]
      _ = closedBall (0:V) 1 := (ball_eq_annulus_union_hole (insideY i)).symm
  -- Both matchings at every level which the corrections leave alone.
  have both (i : Bool) (x : E) (hx : x ∈ closedBall (0:E) (1+ε)) (r : ℝ) (hr : t ≤ r) :
      A (r • (Fc i x).val) = r • (Gc i (O i x)).val ∧
        C i (r • (Hc i x).val) = r • (Kc i (O i x)).val := by
    obtain ⟨left,right⟩ := place i x hx r (t34.trans hr)
    refine ⟨left,(agree i _ ?_).trans right⟩
    rw [norm_smul,Real.norm_of_nonneg (by linarith),
      mem_sphere_zero_iff_norm.mp (Hc i x).property,mul_one]
    exact (tu i).trans hr
  let M : BallMatch f g h k := {
    A := A
    C := C
    O := O
    ballA := image_ball_of_norm A normA
    ballC := ballC
    placeA := fun i x => by
      have eq := (both i x.val (unit x) 1 t1.le).1
      rw [one_smul,one_smul,(ext i x).1] at eq
      rw [eq]
      exact congrArg Subtype.val ((ext i (faceParameter (O i) x)).2.1)
    placeC := fun i x => by
      have eq := (both i x.val (unit x) 1 t1.le).2
      rw [one_smul,one_smul,(ext i x).2.2.1] at eq
      rw [eq]
      exact congrArg Subtype.val ((ext i (faceParameter (O i) x)).2.2.2) }
  have holesM : ∀ i, M.C i '' (X i).image = (Y i).image := holes
  refine ⟨ε,δ,M,hε,by linarith,by linarith,normA,?_,holesM,
    M.image_punctured insideX holesM,fun i => M.image_annulus holesM i,
    fun i => M.image_holeBoundary insideX holesM i,disjF,disjG,?_,?_⟩
  · exact fun i => ⟨(aX i).trans (ball_subset_ball (by linarith [ta i])),
      (bY i).trans (ball_subset_ball (by linarith [tb i]))⟩
  · exact fun i x hx r hr => both i x hx r (by linarith)
  · intro i p hp
    constructor
    · intro lo hi
      have ball : innerCollar (Fc i) p ∈ closedBall (0:V) 1 := by
        rw [mem_closedBall_zero_iff,norm_innerCollar (Fc i) (by linarith)]
        linarith
      rw [M.homeomorph_middle ball]
      exact congrArg (Attachment.middle g k) (both i p.2 hp (1+p.1) (by linarith)).1
    · intro lo hi
      have ball : outerCollar (Hc i) p ∈ closedBall (0:V) 1 := by
        rw [mem_closedBall_zero_iff,norm_outerCollar (Hc i) (by linarith)]
        linarith
      rw [M.homeomorph_tip i ball]
      exact congrArg (Attachment.tip g k i) (both i p.2 hp (1-p.1) (by linarith)).2

/-- Two arbitrary closed attaching diagrams, with no relative framing
condition, and an arbitrary smooth hole strictly inside each of the four
ends. Open face charts `Fc`, `Gc`, `Hc`, `Kc` extending the four attaching
maps exist, and the conclusions of
`punctured_attachment_homeomorph_of_open_charts` hold in them: the glued
homeomorphism of a ball-preserving matching `M` maps the punctured source
onto the punctured target with its annular pieces and labeled hole
boundaries, and on both sheets of each seam it is the turn of the face
parameter past the rims, at levels up to `δ`. The restriction of
`M.homeomorph` to the punctured attachments is `M.puncturedHomeomorph`. -/
theorem punctured_attachment_homeomorph
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true)))
    (X Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ (Fc Gc Hc Kc : Bool → E → S) (ε δ : ℝ) (M : BallMatch f g h k),
      0 < ε ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      (∀ i (x : RoundBall.Source m), Fc i x.val = f i x ∧ Gc i x.val = g i x ∧
        Hc i x.val = h i x ∧ Kc i x.val = k i x) ∧
      (∀ u ∈ [Fc,Gc,Hc,Kc], ∀ i, ∃ U, OpenFaceChartOn (u i) U) ∧
      (∀ x, ‖M.A x‖ = ‖x‖) ∧
      (∀ i, (X i).image ⊆ ball (0:V) (1-δ) ∧ (Y i).image ⊆ ball (0:V) (1-δ)) ∧
      (∀ i, M.C i '' (X i).image = (Y i).image) ∧
      M.homeomorph '' Attachment.punctured f h X = Attachment.punctured g k Y ∧
      (∀ i, M.homeomorph '' Attachment.annulus f h i (X i) =
        Attachment.annulus g k i (Y i)) ∧
      (∀ i, M.homeomorph '' Attachment.holeBoundary f h i (X i) =
        Attachment.holeBoundary g k i (Y i)) ∧
      (∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 1-δ ≤ r →
        M.A (r • (Fc i x).val) = r • (Gc i (M.O i x)).val ∧
        M.C i (r • (Hc i x).val) = r • (Kc i (M.O i x)).val) ∧
      ∀ i (p : P), p.2 ∈ closedBall (0:E) (1+ε) →
        (-δ ≤ p.1 → p.1 ≤ 0 →
          M.homeomorph (Attachment.middle f h (innerCollar (Fc i) p)) =
            Attachment.middle g k (innerCollar (Gc i) (seamTurn (M.O i) p))) ∧
        (0 ≤ p.1 → p.1 ≤ δ →
          M.homeomorph (Attachment.tip f h i (outerCollar (Hc i) p)) =
            Attachment.tip g k i (outerCollar (Kc i) (seamTurn (M.O i) p))) := by
  choose Fc _ cF extF using fun i =>
    exists_open_face_chart (f i) (smooth f (by simp) i) (inj f (by simp) i) (reg f (by simp) i)
  choose Gc _ cG extG using fun i =>
    exists_open_face_chart (g i) (smooth g (by simp) i) (inj g (by simp) i) (reg g (by simp) i)
  choose Hc _ cH extH using fun i =>
    exists_open_face_chart (h i) (smooth h (by simp) i) (inj h (by simp) i) (reg h (by simp) i)
  choose Kc _ cK extK using fun i =>
    exists_open_face_chart (k i) (smooth k (by simp) i) (inj k (by simp) i) (reg k (by simp) i)
  have ext : ∀ i (x : RoundBall.Source m), Fc i x.val = f i x ∧ Gc i x.val = g i x ∧
      Hc i x.val = h i x ∧ Kc i x.val = k i x :=
    fun i x => ⟨extF i x,extG i x,extH i x,extK i x⟩
  have charts : ∀ u ∈ [Fc,Gc,Hc,Kc], ∀ i, ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨_,cF i⟩
    · exact ⟨_,cG i⟩
    · exact ⟨_,cH i⟩
    · exact ⟨_,cK i⟩
  obtain ⟨ε,δ,M,hε,hδ,hq,normA,inside,holes,punct,ann,bdry,-,-,vec,sheets⟩ :=
    punctured_attachment_homeomorph_of_open_charts f g h k Fc Gc Hc Kc ext charts apartf apartg
      X Y insideX insideY
  exact ⟨Fc,Gc,Hc,Kc,ε,δ,M,hε,hδ,hq,ext,charts,normA,inside,holes,punct,ann,bdry,vec,sheets⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_homeomorph_of_open_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_homeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_homeomorph
