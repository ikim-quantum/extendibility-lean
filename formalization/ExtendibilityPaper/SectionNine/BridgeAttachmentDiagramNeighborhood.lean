import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramMatch

/-! Matching of attaching maps past the rims, for prescribed open face charts.

An *open face chart* is a smooth injective immersion into the unit sphere of
an open set of the parameter space which contains the closed unit disk. The
attaching disk is the image of the closed unit disk. The chart also labels
the points of the sphere just outside the rim.

Four families of open face charts are prescribed: `f` and `g` on the source
and target middle disks, `h` and `k` on the source and target ends. On the
closed unit disks the two faces of each middle disk are disjoint. By
compactness there is one scale `1 + ε` at which all eight charts are still
defined and both pairs are still disjoint. Their restrictions to the closed
ball of that radius, read on the closed unit disk through the dilation, are
closed attaching disks, to which `match_attachment_diagrams` applies.
Evaluating its formulas at `(1+ε)⁻¹ • x` gives the equalities with the
original labels on the whole closed ball of radius `1 + ε`. The open ball of
that radius is an open neighborhood of each closed attaching disk, rim
included, and the orthogonal changes of parameter preserve it. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- A smooth injective immersion into the sphere of an open neighborhood `U`
of the closed unit disk. -/
structure OpenFaceChartOn (F : E → S) (U : Set E) : Prop where
  isOpen : IsOpen U
  disk : closedBall (0:E) 1 ⊆ U
  smooth : ContMDiffOn (𝓡 m) (𝓡 m) ∞ F U
  injOn : InjOn F U
  regular : ∀ x ∈ U, Injective (mfderiv (𝓡 m) (𝓡 m) F x)

/-- The closed attaching disk obtained from a chart on the closed ball of
radius `s`, parametrized by the closed unit disk through the dilation. -/
def closedFace (F : E → S) (s : ℝ) (x : RoundBall.Source m) : S :=
  F (RoundBall.physicalMap m 0 s x)

theorem closedFace_apply (F : E → S) (s : ℝ) (x : RoundBall.Source m) :
    closedFace F s x = F (s • x.val) :=
  congrArg F (zero_add _)

/-- The inverse dilation of a point of the closed ball of radius `s`. -/
def unscale {s : ℝ} (hs : 0 < s) (y : E) (hy : y ∈ closedBall (0:E) s) : RoundBall.Source m :=
  ⟨s⁻¹ • y,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,
      inv_mul_le_iff₀ hs,mul_one]
    exact mem_closedBall_zero_iff.mp hy⟩

theorem closedFace_unscale (F : E → S) {s : ℝ} (hs : 0 < s) (y : E)
    (hy : y ∈ closedBall (0:E) s) : closedFace F s (unscale hs y hy) = F y := by
  rw [closedFace_apply]
  change F (s • s⁻¹ • y) = F y
  rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

theorem closedFace_faceParameter_unscale (F : E → S) (O : E ≃ₗᵢ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (y : E) (hy : y ∈ closedBall (0:E) s) :
    closedFace F s (faceParameter O (unscale hs y hy)) = F (O y) := by
  rw [closedFace_apply]
  change F (s • O (s⁻¹ • y)) = F (O y)
  rw [map_smul,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

omit [NeZero m] in
theorem scaled_mem {s : ℝ} (hs : 0 < s) (x : RoundBall.Source m) :
    s • x.val ∈ closedBall (0:E) s := by
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hs.le]
  exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp x.property)

theorem range_closedFace_subset (F : E → S) {s : ℝ} (hs : 0 < s) :
    range (closedFace F s) ⊆ F '' closedBall (0:E) s := by
  rintro _ ⟨x,rfl⟩
  exact ⟨s • x.val,scaled_mem hs x,(closedFace_apply F s x).symm⟩

/-- The restriction of an open face chart to a closed ball inside its domain is
a closed attaching disk: smooth up to the boundary, injective, and immersive at
every point of the closed unit disk, rim included. -/
theorem OpenFaceChartOn.closedFace_data {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) {s : ℝ} (hs : 0 < s)
    (inside : closedBall (0:E) s ⊆ U) :
    ContMDiff (𝓡∂ m) (𝓡 m) ∞ (closedFace F s) ∧ Injective (closedFace F s) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (closedFace F s) x) := by
  have mem (x : RoundBall.Source m) : RoundBall.physicalMap m 0 s x ∈ U := by
    change (0:E) + s • x.val ∈ U
    rw [zero_add]
    exact inside (scaled_mem hs x)
  have sm : ContMDiff (𝓡∂ m) (𝓡 m) ∞ (F ∘ RoundBall.physicalMap m 0 s) :=
    c.smooth.comp_contMDiff (RoundBall.physicalMap m 0 s).contMDiff mem
  refine ⟨sm,?_,?_⟩
  · intro x y eq
    exact RoundBall.physicalMap_injective m 0 s hs (c.injOn (mem x) (mem y) eq)
  · intro x
    have hF : MDifferentiableAt (𝓡 m) (𝓡 m) F (RoundBall.physicalMap m 0 s x) :=
      (c.smooth.contMDiffAt (c.isOpen.mem_nhds (mem x))).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt (𝓡∂ m) (𝓡 m) (RoundBall.physicalMap m 0 s) x :=
      (RoundBall.physicalMap m 0 s).contMDiff.mdifferentiableAt (by simp)
    have comp := mfderiv_comp x hF hd
    change mfderiv (𝓡∂ m) (𝓡 m) (closedFace F s) x = _ at comp
    rw [comp]
    intro v w eq
    exact (RoundBall.immersion m 0 s hs).differential_injective x (c.regular _ (mem x) eq)

omit [NeZero m] in
/-- An open neighborhood of the closed unit disk contains a larger closed
ball. -/
theorem exists_closedBall_subset_of_isOpen {W : Set E} (hW : IsOpen W) (h : closedBall (0:E) 1 ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall (0:E) (1+δ) ⊆ W := by
  obtain ⟨δ,hδ,larger⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open hW h
  rw [cthickening_closedBall hδ.le zero_le_one] at larger
  exact ⟨δ,hδ,by simpa [add_comm] using larger⟩

omit [NeZero m] in
theorem OpenFaceChartOn.exists_scale {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall (0:E) (1+δ) ⊆ U :=
  exists_closedBall_subset_of_isOpen c.isOpen c.disk

omit [NeZero m] in
/-- Two open face charts with disjoint closed attaching disks stay disjoint on
a common larger closed ball. -/
theorem OpenFaceChartOn.exists_disjoint_scale {F₀ F₁ : E → S} {U₀ U₁ : Set E} (c₀ : OpenFaceChartOn F₀ U₀)
    (c₁ : OpenFaceChartOn F₁ U₁)
    (apart : Disjoint (F₀ '' closedBall (0:E) 1) (F₁ '' closedBall (0:E) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall (0:E) (1+δ) ⊆ U₀ ∧ closedBall (0:E) (1+δ) ⊆ U₁ ∧
      Disjoint (F₀ '' closedBall (0:E) (1+δ)) (F₁ '' closedBall (0:E) (1+δ)) := by
  have k₀ : IsCompact (F₀ '' closedBall (0:E) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c₀.smooth.continuousOn.mono c₀.disk)
  have k₁ : IsCompact (F₁ '' closedBall (0:E) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c₁.smooth.continuousOn.mono c₁.disk)
  obtain ⟨N₀,N₁,o₀,o₁,sub₀,sub₁,disj⟩ := SeparatedNhds.of_isCompact_isCompact k₀ k₁ apart
  obtain ⟨δ₀,hδ₀,in₀⟩ := exists_closedBall_subset_of_isOpen
    (c₀.smooth.continuousOn.isOpen_inter_preimage c₀.isOpen o₀)
    (fun x hx => ⟨c₀.disk hx,sub₀ ⟨x,hx,rfl⟩⟩)
  obtain ⟨δ₁,hδ₁,in₁⟩ := exists_closedBall_subset_of_isOpen
    (c₁.smooth.continuousOn.isOpen_inter_preimage c₁.isOpen o₁)
    (fun x hx => ⟨c₁.disk hx,sub₁ ⟨x,hx,rfl⟩⟩)
  have le₀ : closedBall (0:E) (1+min δ₀ δ₁) ⊆ closedBall (0:E) (1+δ₀) :=
    closedBall_subset_closedBall (by linarith [min_le_left δ₀ δ₁])
  have le₁ : closedBall (0:E) (1+min δ₀ δ₁) ⊆ closedBall (0:E) (1+δ₁) :=
    closedBall_subset_closedBall (by linarith [min_le_right δ₀ δ₁])
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,fun x hx => (in₀ (le₀ hx)).1,fun x hx => (in₁ (le₁ hx)).1,?_⟩
  refine disj.mono ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (in₀ (le₀ hx)).2
  · rintro _ ⟨x,hx,rfl⟩
    exact (in₁ (le₁ hx)).2

/-- Four families of prescribed open face charts, with no relative framing
condition. A norm-preserving map of the middle disk and one of each end match
the labels of all charts on the closed ball of radius `1 + ε`, at every radial
level of the outer collars. The open ball of that radius is an open
neighborhood of each whole closed attaching disk. At that radius all eight
charts are still embeddings and the two faces of each middle disk are still
disjoint. -/
theorem match_open_attachment_diagrams
    (f g h k : Bool → E → S)
    (chart : ∀ u ∈ [f,g,h,k], ∀ i, ∃ U, OpenFaceChartOn (u i) U)
    (apartf : Disjoint (f false '' closedBall (0:E) 1) (f true '' closedBall (0:E) 1))
    (apartg : Disjoint (g false '' closedBall (0:E) 1) (g true '' closedBall (0:E) 1)) :
    ∃ (ε : ℝ) (A : V ≃ₘ[ℝ] V) (B : Bool → V ≃ₘ[ℝ] V) (O : Bool → E ≃ₗᵢ[ℝ] E),
      0 < ε ∧ (∀ x, ‖A x‖ = ‖x‖) ∧ (∀ i x, ‖B i x‖ = ‖x‖) ∧
      (∀ u ∈ [f,g,h,k], ∀ i, InjOn (u i) (closedBall (0:E) (1+ε)) ∧
        ∀ x ∈ closedBall (0:E) (1+ε), ContMDiffAt (𝓡 m) (𝓡 m) ∞ (u i) x ∧
          Injective (mfderiv (𝓡 m) (𝓡 m) (u i) x)) ∧
      Disjoint (f false '' closedBall (0:E) (1+ε)) (f true '' closedBall (0:E) (1+ε)) ∧
      Disjoint (g false '' closedBall (0:E) (1+ε)) (g true '' closedBall (0:E) (1+ε)) ∧
      ∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 3/4 ≤ r →
        A (r • (f i x).val) = r • (g i (O i x)).val ∧
        B i (r • (h i x).val) = r • (k i (O i x)).val := by
  choose Uf cf using chart f (by simp)
  choose Ug cg using chart g (by simp)
  choose Uh ch using chart h (by simp)
  choose Uk ck using chart k (by simp)
  obtain ⟨δf,hδf,inf₀,inf₁,disjf⟩ :=
    OpenFaceChartOn.exists_disjoint_scale (cf false) (cf true) apartf
  obtain ⟨δg,hδg,ing₀,ing₁,disjg⟩ :=
    OpenFaceChartOn.exists_disjoint_scale (cg false) (cg true) apartg
  choose δh hδh inh using fun i => (ch i).exists_scale
  choose δk hδk ink using fun i => (ck i).exists_scale
  let ε : ℝ := min (min δf δg) (min (min (δh false) (δh true)) (min (δk false) (δk true)))
  have hε : 0 < ε := lt_min (lt_min hδf hδg)
    (lt_min (lt_min (hδh false) (hδh true)) (lt_min (hδk false) (hδk true)))
  have εf : ε ≤ δf := (min_le_left _ _).trans (min_le_left _ _)
  have εg : ε ≤ δg := (min_le_left _ _).trans (min_le_right _ _)
  have εh (i : Bool) : ε ≤ δh i := by
    cases i
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have εk (i : Bool) : ε ≤ δk i := by
    cases i
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : (0:ℝ) < 1+ε := by linarith
  have sub {δ : ℝ} (le : ε ≤ δ) : closedBall (0:E) (1+ε) ⊆ closedBall (0:E) (1+δ) :=
    closedBall_subset_closedBall (by linarith)
  have inF (i : Bool) : closedBall (0:E) (1+ε) ⊆ Uf i := by
    cases i
    · exact (sub εf).trans inf₀
    · exact (sub εf).trans inf₁
  have inG (i : Bool) : closedBall (0:E) (1+ε) ⊆ Ug i := by
    cases i
    · exact (sub εg).trans ing₀
    · exact (sub εg).trans ing₁
  have inH (i : Bool) : closedBall (0:E) (1+ε) ⊆ Uh i := (sub (εh i)).trans (inh i)
  have inK (i : Bool) : closedBall (0:E) (1+ε) ⊆ Uk i := (sub (εk i)).trans (ink i)
  have disjF : Disjoint (f false '' closedBall (0:E) (1+ε)) (f true '' closedBall (0:E) (1+ε)) :=
    disjf.mono (image_mono (sub εf)) (image_mono (sub εf))
  have disjG : Disjoint (g false '' closedBall (0:E) (1+ε)) (g true '' closedBall (0:E) (1+ε)) :=
    disjg.mono (image_mono (sub εg)) (image_mono (sub εg))
  have embedded {u : Bool → E → S} {W : Bool → Set E} (c : ∀ i, OpenFaceChartOn (u i) (W i))
      (inside : ∀ i, closedBall (0:E) (1+ε) ⊆ W i) (i : Bool) :
      InjOn (u i) (closedBall (0:E) (1+ε)) ∧
        ∀ x ∈ closedBall (0:E) (1+ε), ContMDiffAt (𝓡 m) (𝓡 m) ∞ (u i) x ∧
          Injective (mfderiv (𝓡 m) (𝓡 m) (u i) x) :=
    ⟨(c i).injOn.mono (inside i),fun x hx =>
      ⟨(c i).smooth.contMDiffAt ((c i).isOpen.mem_nhds (inside i hx)),
        (c i).regular x (inside i hx)⟩⟩
  let f' (i : Bool) := closedFace (f i) (1+ε)
  let g' (i : Bool) := closedFace (g i) (1+ε)
  let h' (i : Bool) := closedFace (h i) (1+ε)
  let k' (i : Bool) := closedFace (k i) (1+ε)
  have data : ∀ u ∈ [f',g',h',k'], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i) ∧ Injective (u i) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x) := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact (cf i).closedFace_data hs (inF i)
    · exact (cg i).closedFace_data hs (inG i)
    · exact (ch i).closedFace_data hs (inH i)
    · exact (ck i).closedFace_data hs (inK i)
  obtain ⟨A,B,O,normA,normB,place⟩ := match_attachment_diagrams f' g' h' k'
    (fun u hu i => (data u hu i).1) (fun u hu i => (data u hu i).2.1)
    (fun u hu i => (data u hu i).2.2)
    (disjF.mono (range_closedFace_subset _ hs) (range_closedFace_subset _ hs))
    (disjG.mono (range_closedFace_subset _ hs) (range_closedFace_subset _ hs))
  refine ⟨ε,A,B,O,hε,normA,normB,?_,disjF,disjG,?_⟩
  · intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact embedded cf inF i
    · exact embedded cg inG i
    · exact embedded ch inH i
    · exact embedded ck inK i
  · intro i x hx r hr
    have eq := place i (unscale hs x hx) r hr
    change A (r • (closedFace (f i) (1+ε) (unscale hs x hx)).val) =
        r • (closedFace (g i) (1+ε) (faceParameter (O i) (unscale hs x hx))).val ∧
      B i (r • (closedFace (h i) (1+ε) (unscale hs x hx)).val) =
        r • (closedFace (k i) (1+ε) (faceParameter (O i) (unscale hs x hx))).val at eq
    rw [closedFace_unscale,closedFace_unscale,closedFace_faceParameter_unscale,
      closedFace_faceParameter_unscale] at eq
    exact eq

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.OpenFaceChartOn.closedFace_data,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.OpenFaceChartOn.exists_disjoint_scale,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_open_attachment_diagrams] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_open_attachment_diagrams
