import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotientMatch
import ExtendibilityPaper.SectionNine.BridgeAttachmentLocalRim

/-! The glued map of two punctured attachments in the rim charts of
`BridgeAttachmentLocalRim`.

The end maps of a punctured matching are corrected in the interior of each
end, so they are the turn of the face parameter only at levels up to a depth
`δ`, which is smaller than `1/4` in general. The first theorem is the turn in
the rim charts under hypotheses on the two collars at levels up to the depth
of the rim data alone.

Each closed attaching disk is the restriction of an open partial
homeomorphism of the parameter space into the sphere which is an open face
chart on its source. With these as charts, two arbitrary closed attaching
diagrams with arbitrary holes have rim data at every face of the source and
of the target, of the same width and depth, such that in the rim charts the
glued homeomorphism of the punctured matching is the turn of the rim direction
times the identity of the half-plane. The sources of the rim charts lie in the
punctured attachments. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue Slit foldPoint)
open LocalRim
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "T" => RoundBall.Boundary m
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- A map of attachments which is the turn of the face parameter on both
collars, at levels up to the depth of the rim data, is the turn of the rim
direction in the rim charts. The normal half-plane coordinate is unchanged,
at the rim as well. -/
theorem rimChart_turn_of_depth {f h g k : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) (D' : RimData g k i) (hε : D'.ε = D.ε) (hδ : D'.δ = D.δ)
    (O : E ≃ₗᵢ[ℝ] E) {Φ : Attachment f h → Attachment g k}
    (middle : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → -D.δ ≤ p.1 → p.1 ≤ 0 →
      Φ (Attachment.middle f h (innerCollar D.F p)) =
        Attachment.middle g k (innerCollar D'.F (seamTurn O p)))
    (tip : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → 0 ≤ p.1 → p.1 ≤ D.δ →
      Φ (Attachment.tip f h i (outerCollar D.H p)) =
        Attachment.tip g k i (outerCollar D'.H (seamTurn O p))) :
    (∀ y ∈ D.rimChart.target, (turn O y.1,y.2) ∈ D'.rimChart.target ∧
      Φ (D.rimChart.symm y) = D'.rimChart.symm (turn O y.1,y.2)) ∧
    (∀ q ∈ D.rimChart.source, Φ q ∈ D'.rimChart.source ∧
      D'.rimChart (Φ q) = (turn O (D.rimChart q).1,(D.rimChart q).2)) := by
  have same : D'.rimChart.target = {y | foldPoint y.2 ∈ window D.ε D.δ} := by
    change {y : T × Half | foldPoint y.2 ∈ window D'.ε D'.δ} = _
    rw [hε,hδ]
  have first : ∀ y ∈ D.rimChart.target, (turn O y.1,y.2) ∈ D'.rimChart.target ∧
      Φ (D.rimChart.symm y) = D'.rimChart.symm (turn O y.1,y.2) := by
    intro y hy
    have win : foldPoint y.2 ∈ window D.ε D.δ := hy
    have lvl : (foldPoint y.2).2.val < D.δ := win.2
    have lvl0 : 0 ≤ (foldPoint y.2).2.val := (foldPoint y.2).2.property
    have inb : (1+(foldPoint y.2).1) • y.1.val ∈ ball (0:E) (1+D.ε) :=
      annulus_subset_ball D.ε (polar_mem_annulus D.ε_lt y.1 win).2
    have lin : O ((1+(foldPoint y.2).1) • y.1.val) = (1+(foldPoint y.2).1) • (turn O y.1).val :=
      map_smul O _ _
    have lo : -D.δ ≤ -(foldPoint y.2).2.val := by linarith
    have hi : -(foldPoint y.2).2.val ≤ 0 := by linarith
    refine ⟨by rw [same]; exact win,?_⟩
    change Φ (D.invFun y) = D'.invFun (turn O y.1,y.2)
    by_cases s : 0 ≤ y.2.1
    · rw [D.invFun_of_nonneg s,D'.invFun_of_nonneg (y := (turn O y.1,y.2)) s,
        sheetVec_eq_innerCollar,sheetVec_eq_innerCollar,
        middle (-(foldPoint y.2).2.val,(1+(foldPoint y.2).1) • y.1.val) inb lo hi]
      change _ = Attachment.middle g k (innerCollar D'.F
        (-(foldPoint y.2).2.val,(1+(foldPoint y.2).1) • (turn O y.1).val))
      rw [←lin]
      rfl
    · rw [D.invFun_of_neg s,D'.invFun_of_neg (y := (turn O y.1,y.2)) s,
        sheetVec_eq_outerCollar,sheetVec_eq_outerCollar,
        tip ((foldPoint y.2).2.val,(1+(foldPoint y.2).1) • y.1.val) inb lvl0 lvl.le]
      change _ = Attachment.tip g k i (outerCollar D'.H
        ((foldPoint y.2).2.val,(1+(foldPoint y.2).1) • (turn O y.1).val))
      rw [←lin]
      rfl
  refine ⟨first,fun q hq => ?_⟩
  obtain ⟨there,eq⟩ := first (D.rimChart q) (D.rimChart.map_source hq)
  rw [D.rimChart.left_inv hq] at eq
  rw [eq]
  exact ⟨D'.rimChart.map_target there,D'.rimChart.right_inv there⟩

/-- Every closed attaching disk on the sphere is the restriction of an open
partial homeomorphism which is an open face chart on its source. -/
theorem exists_open_face_homeomorph (f : RoundBall.Source m → S)
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) :
    ∃ c : OpenPartialHomeomorph E S, OpenFaceChartOn c c.source ∧
      ∀ x : RoundBall.Source m, c x.val = f x := by
  obtain ⟨e,D,-,all,inside,se,si,coord⟩ := attaching_disk_chart f smooth inj regular
  obtain ⟨u,Bu,su,sv,agrees⟩ := chart_of_disk_embedding D
  have tgt (y : E) : y ∈ e.target := all ▸ mem_univ y
  have sF : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e.symm ∘ u) u.source :=
    si.comp su.contMDiffOn (fun y _ => tgt (u y))
  have src : (u.trans e.symm).source = u.source := by
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,all,preimage_univ,
      inter_univ]
  have chart : OpenFaceChartOn (e.symm ∘ u) u.source := by
    refine ⟨u.open_source,Bu,sF,?_,?_⟩
    · intro x hx y hy eq
      have eq' : e (e.symm (u x)) = e (e.symm (u y)) := congrArg e eq
      rw [e.right_inv (tgt _),e.right_inv (tgt _)] at eq'
      exact u.injOn hx hy eq'
    · intro x hx
      have hF : MDifferentiableAt (𝓡 m) (𝓡 m) (e.symm ∘ u) x :=
        (sF.contMDiffAt (u.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have he : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e ((e.symm ∘ u) x) :=
        se.contMDiffAt (e.open_source.mem_nhds (e.map_target (tgt (u x))))
      have hu : ContMDiffAt (𝓡 m) (𝓡 m) ∞ u.symm (e ((e.symm ∘ u) x)) := by
        change ContMDiffAt (𝓡 m) (𝓡 m) ∞ u.symm (e (e.symm (u x)))
        rw [e.right_inv (tgt (u x))]
        exact sv.contMDiffOn.contMDiffAt (u.open_target.mem_nhds (u.map_source hx))
      have hG : MDifferentiableAt (𝓡 m) (𝓡 m) (u.symm ∘ e) ((e.symm ∘ u) x) :=
        (hu.comp _ he).mdifferentiableAt (by simp)
      have comp := mfderiv_comp x hG hF
      have ev : (u.symm ∘ e) ∘ (e.symm ∘ u) =ᶠ[𝓝 x] id := by
        filter_upwards [u.open_source.mem_nhds hx] with y hy
        change u.symm (e (e.symm (u y))) = y
        rw [e.right_inv (tgt (u y)),u.left_inv hy]
      rw [ev.mfderiv_eq,mfderiv_id] at comp
      have left : LeftInverse (mfderiv (𝓡 m) (𝓡 m) (u.symm ∘ e) ((e.symm ∘ u) x))
          (mfderiv (𝓡 m) (𝓡 m) (e.symm ∘ u) x) :=
        fun v => (DFunLike.congr_fun comp v).symm
      exact left.injective
  refine ⟨u.trans e.symm,?_,?_⟩
  · rw [src]
    exact chart
  · intro x
    change e.symm (u x.val) = f x
    rw [agrees x.property,D.ambientMap_coe,coord,e.left_inv (inside ⟨x,rfl⟩)]

/-- The sources of rim charts whose depth is at most the clearance of the
holes lie in the punctured attachment. -/
theorem LocalRim.RimData.source_subset_punctured {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {X : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ j, (X j).image ⊆ ball (0:V) (1-D.δ)) :
    D.rimChart.source ⊆ Attachment.punctured f h X := by
  have unit (j : Bool) : (X j).image ⊆ ball (0:V) 1 :=
    (inside j).trans (ball_subset_ball (by linarith [D.δ_pos]))
  intro q
  refine Quot.inductionOn q fun a ha => ?_
  have hpre : a ∈ D.pre := ha
  rcases a with v | ⟨j,v⟩
  · have e : Quot.mk (Seam f h) (Sum.inl v) = Attachment.middle f h v.val :=
      (middle_eq_mk f h v.property).symm
    rw [e]
    exact Attachment.middle_mem_punctured unit v.val
  · have e : Quot.mk (Seam f h) (Sum.inr (j,v)) = Attachment.tip f h j v.val :=
      (tip_eq_mk f h j v.property).symm
    have big : 1 - D.δ < ‖v.val‖ := hpre.2.1
    rw [e]
    refine (Attachment.tip_mem_punctured_iff unit v.property).mpr fun hin => ?_
    have small := mem_ball_zero_iff.mp (inside j (interior_subset hin))
    linarith

/-- Two arbitrary closed attaching diagrams, with no relative framing
condition, and an arbitrary smooth hole strictly inside each of the four
ends. There are a ball-preserving matching `M` and rim data `D i`, `D' i` at
every face of the source and of the target such that:

* the glued homeomorphism `M.homeomorph` maps the punctured source onto the
  punctured target, each annular piece onto its counterpart and each labeled
  hole boundary onto its counterpart;
* the sources of all rim charts lie in the punctured attachments;
* in the rim charts `M.homeomorph` is `(θ,z) ↦ (turn (M.O i) θ,z)`: it turns
  the rim direction and fixes the half-plane coordinate, on both sheets and
  at the rim. -/
theorem punctured_attachment_rim_charts
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true)))
    (X Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ (M : BallMatch f g h k) (D : ∀ i, RimData f h i) (D' : ∀ i, RimData g k i),
      (∀ x, ‖M.A x‖ = ‖x‖) ∧
      (∀ i, M.C i '' (X i).image = (Y i).image) ∧
      M.homeomorph '' Attachment.punctured f h X = Attachment.punctured g k Y ∧
      (∀ i, M.homeomorph '' Attachment.annulus f h i (X i) =
        Attachment.annulus g k i (Y i)) ∧
      (∀ i, M.homeomorph '' Attachment.holeBoundary f h i (X i) =
        Attachment.holeBoundary g k i (Y i)) ∧
      (∀ i, (D i).rimChart.source ⊆ Attachment.punctured f h X ∧
        (D' i).rimChart.source ⊆ Attachment.punctured g k Y) ∧
      ∀ i,
        (∀ y ∈ (D i).rimChart.target, (turn (M.O i) y.1,y.2) ∈ (D' i).rimChart.target ∧
          M.homeomorph ((D i).rimChart.symm y) =
            (D' i).rimChart.symm (turn (M.O i) y.1,y.2)) ∧
        (∀ q ∈ (D i).rimChart.source, M.homeomorph q ∈ (D' i).rimChart.source ∧
          (D' i).rimChart (M.homeomorph q) =
            (turn (M.O i) ((D i).rimChart q).1,((D i).rimChart q).2)) := by
  choose cF hcF extF using fun i =>
    exists_open_face_homeomorph (f i) (smooth f (by simp) i) (inj f (by simp) i)
      (reg f (by simp) i)
  choose cG hcG extG using fun i =>
    exists_open_face_homeomorph (g i) (smooth g (by simp) i) (inj g (by simp) i)
      (reg g (by simp) i)
  choose cH hcH extH using fun i =>
    exists_open_face_homeomorph (h i) (smooth h (by simp) i) (inj h (by simp) i)
      (reg h (by simp) i)
  choose cK hcK extK using fun i =>
    exists_open_face_homeomorph (k i) (smooth k (by simp) i) (inj k (by simp) i)
      (reg k (by simp) i)
  have ext : ∀ i (x : RoundBall.Source m), (cF i : E → S) x.val = f i x ∧
      (cG i : E → S) x.val = g i x ∧ (cH i : E → S) x.val = h i x ∧
      (cK i : E → S) x.val = k i x :=
    fun i x => ⟨extF i x,extG i x,extH i x,extK i x⟩
  have charts : ∀ u ∈ [fun i => (cF i : E → S),fun i => (cG i : E → S),
      fun i => (cH i : E → S),fun i => (cK i : E → S)], ∀ i, ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨_,hcF i⟩
    · exact ⟨_,hcG i⟩
    · exact ⟨_,hcH i⟩
    · exact ⟨_,hcK i⟩
  obtain ⟨ε,δ,M,hε,hδ,hq,normA,inside,holes,punct,ann,bdry,disjF,disjG,-,sheets⟩ :=
    punctured_attachment_homeomorph_of_open_charts f g h k (fun i => (cF i : E → S))
      (fun i => (cG i : E → S)) (fun i => (cH i : E → S)) (fun i => (cK i : E → S))
      ext charts apartf apartg X Y insideX insideY
  choose sF psF inF using fun i => (hcF i).exists_scale
  choose sG psG inG using fun i => (hcG i).exists_scale
  choose sH psH inH using fun i => (hcH i).exists_scale
  choose sK psK inK using fun i => (hcK i).exists_scale
  have two (s : Bool → ℝ) (i : Bool) : min (s false) (s true) ≤ s i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have twoPos (s : Bool → ℝ) (pos : ∀ i, 0 < s i) : 0 < min (s false) (s true) :=
    lt_min (pos false) (pos true)
  obtain ⟨η,hη⟩ : ∃ η : ℝ, η = min (min (1/2) ε)
      (min (min (min (sF false) (sF true)) (min (sG false) (sG true)))
        (min (min (sH false) (sH true)) (min (sK false) (sK true)))) := ⟨_,rfl⟩
  have ηpos : 0 < η := hη ▸ lt_min (lt_min (by norm_num) hε)
    (lt_min (lt_min (twoPos sF psF) (twoPos sG psG)) (lt_min (twoPos sH psH) (twoPos sK psK)))
  have ηhalf : η ≤ 1/2 := hη ▸ (min_le_left _ _).trans (min_le_left _ _)
  have ηε : η ≤ ε := hη ▸ (min_le_left _ _).trans (min_le_right _ _)
  have ηF (i : Bool) : η ≤ sF i :=
    hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (two sF i)))
  have ηG (i : Bool) : η ≤ sG i :=
    hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (two sG i)))
  have ηH (i : Bool) : η ≤ sH i :=
    hη ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (two sH i)))
  have ηK (i : Bool) : η ≤ sK i :=
    hη ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (two sK i)))
  have ballIn {s : ℝ} (le : η ≤ s) : ball (0:E) (1+η) ⊆ closedBall (0:E) (1+s) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have unit (x : RoundBall.Source m) : x.val ∈ closedBall (0:E) (1+ε) :=
    closedBall_subset_closedBall (by linarith) x.property
  have apartF (i : Bool) : Disjoint ((cF i : E → S) '' ball (0:E) (1+η)) (range (f (!i))) := by
    have img (j : Bool) : (cF j : E → S) '' ball (0:E) (1+η) ⊆
        (cF j : E → S) '' closedBall (0:E) (1+ε) := image_mono (ballIn ηε)
    have rng (j : Bool) : range (f j) ⊆ (cF j : E → S) '' closedBall (0:E) (1+ε) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,unit x,extF j x⟩
    cases i
    · exact disjF.mono (img false) (rng true)
    · exact disjF.symm.mono (img true) (rng false)
  have apartG (i : Bool) : Disjoint ((cG i : E → S) '' ball (0:E) (1+η)) (range (g (!i))) := by
    have img (j : Bool) : (cG j : E → S) '' ball (0:E) (1+η) ⊆
        (cG j : E → S) '' closedBall (0:E) (1+ε) := image_mono (ballIn ηε)
    have rng (j : Bool) : range (g j) ⊆ (cG j : E → S) '' closedBall (0:E) (1+ε) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,unit x,extG j x⟩
    cases i
    · exact disjG.mono (img false) (rng true)
    · exact disjG.symm.mono (img true) (rng false)
  let D : ∀ i, RimData f h i := fun i => {
    F := cF i
    H := cH i
    ε := η
    δ := δ
    ε_pos := ηpos
    ε_lt := by linarith
    δ_pos := hδ
    δ_lt := by linarith
    sourceF := (ballIn (ηF i)).trans (inF i)
    sourceH := (ballIn (ηH i)).trans (inH i)
    faceF := extF i
    faceH := extH i
    apart := apartF i }
  let D' : ∀ i, RimData g k i := fun i => {
    F := cG i
    H := cK i
    ε := η
    δ := δ
    ε_pos := ηpos
    ε_lt := by linarith
    δ_pos := hδ
    δ_lt := by linarith
    sourceF := (ballIn (ηG i)).trans (inG i)
    sourceH := (ballIn (ηK i)).trans (inK i)
    faceF := extG i
    faceH := extK i
    apart := apartG i }
  refine ⟨M,D,D',normA,holes,punct,ann,bdry,fun i => ⟨?_,?_⟩,fun i => ?_⟩
  · exact (D i).source_subset_punctured (fun j => (inside j).1)
  · exact (D' i).source_subset_punctured (fun j => (inside j).2)
  · exact rimChart_turn_of_depth (D i) (D' i) rfl rfl (M.O i)
      (fun p hp lo hi => (sheets i p (ballIn ηε hp)).1 lo hi)
      (fun p hp lo hi => (sheets i p (ballIn ηε hp)).2 lo hi)

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimChart_turn_of_depth,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_open_face_homeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.source_subset_punctured,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_rim_charts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_rim_charts
