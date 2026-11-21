import ExtendibilityPaper.SectionNine.BridgeCapOriginalSqueezeSheets
import ExtendibilityPaper.SectionNine.BridgeCapStandardEnd

/-! A product band of the rim from the collar chart and the inner disk.

The collar chart of the tube is only assumed to put the closed attaching
face on the inner sphere and to enter the cap on the material side. Past
the rim it need not follow the inner sphere. The two-sided defining
function of the inner disk, read in the collar chart, has positive normal
slope along the whole closed face. The face level repair changes the
collar coordinates outside the closed unit cylinder only and puts the
inner sphere on the zero level. The repaired chart agrees with the given
one at every point over the closed unit disk, flattens the inner disk on
its whole source, and by compactness its source contains a product band
of the rim whose image lies in the outer disk, and a collar of positive
depth over the closed unit disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]

/-- The repaired collar chart of one end. It agrees with the given chart
over the closed unit disk, at every depth, flattens the inner disk on its
source, and contains a collar of the closed face and a product band of
the rim. -/
theorem exists_band_chart (F G : SmoothDiskEmbedding (m+1)) (nested : G.image⊆interior F.image)
    (c : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (cover : {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (face : ∀ x∈closedBall (0:Ambient m) 1, c (0,x)∈frontier G.image)
    (side : ∀ x∈closedBall (0:Ambient m) 1, ∀ᶠ t in 𝓝[>] (0:ℝ), c (t,x)∉interior G.image) :
    ∃ (b : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) (B η : ℝ),
      ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      (∀ t x, x∈closedBall (0:Ambient m) 1 → b (t,x)=c (t,x)) ∧
      (∀ p∈b.source, p.2∈closedBall (0:Ambient m) 1 → p∈c.source) ∧
      {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ b.source ∧
      0<η ∧ Ioo (-η) η ×ˢ closedBall (0:Ambient m) 1 ⊆ b.source ∧
      0<B ∧ 2*B<1 ∧ rimBand m (2*B) ⊆ b.source ∧
      (∀ p∈b.source, (b p∈G.image ↔ p.1≤0)) ∧
      b '' rimBand m (2*B) ⊆ F.image := by
  obtain ⟨e,se,sie,dom,_,_,inner,sign⟩ := reversed_annulus_chart F G nested
  let a := c.trans e
  have closed : IsClosed G.image := (isCompact_range G.map.contMDiff.continuous).isClosed
  have within : frontier G.image ⊆ F.image \ interior G.image := by
    intro z hz
    exact ⟨interior_subset (nested (closed.closure_eq ▸ hz.1)),hz.2⟩
  have ca : {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ a.source := by
    rintro ⟨t,x⟩ h; have ht : t=0 := h.1; subst t
    exact ⟨cover h,dom (within (face x h.2))⟩
  have sa : ContDiffOn ℝ ∞ a a.source := se.comp (sc.mono (fun _ h => h.1)) (fun _ h => h.2)
  have sia : ContDiffOn ℝ ∞ a.symm a.target :=
    sic.comp (sie.mono (fun _ h => h.1)) (fun _ h => h.2)
  have unit {z : Ambient (m+1)} (hz : z∈frontier G.image) : ‖e z‖=1 :=
    mem_sphere_zero_iff_norm.mp (inner ▸ (mem_image_of_mem e hz))
  have sideA (x : Ambient m) (hx : x∈closedBall 0 1) : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖a (t,x)‖≤1 := by
    have hit : ∀ᶠ t in 𝓝 (0:ℝ), (t,x)∈a.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (a.open_source.mem_nhds (ca ⟨rfl,hx⟩))
    filter_upwards [side x hx,hit.filter_mono nhdsWithin_le_nhds] with t free valid
    by_cases h : c (t,x)∈G.image
    · exact (unit ⟨subset_closure h,free⟩).le
    · exact ((sign _ valid.2).mpr h).le
  have onFace (x : Ambient m) (hx : x∈closedBall 0 1) : ‖a (0,x)‖=1 := unit (face x hx)
  have orientation := closed_face_orientation a ca sa sia onFace sideA
  let D (p : ℝ × Ambient m) : ℝ := 1-‖a p‖^2
  have sd : ContDiffOn ℝ ∞ D a.source :=
    contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn sa)
  obtain ⟨R,W,oW,faceW,into,fixed,level⟩ := repair_face_level a.open_source ca sd
    (fun x hx => by simp [D,onFace x hx]) orientation
  let j := R.toHomeomorph.transOpenPartialHomeomorph c
  let b := j.restrOpen W oW
  have val (p : ℝ × Ambient m) : b p=c (R p) := rfl
  have inW {p : ℝ × Ambient m} (hp : p∈W) : R p∈c.source ∧ c (R p)∈e.source := into hp
  have srcW : b.source=W := by
    change j.source ∩ W=W
    exact inter_eq_right.mpr fun p hp => (inW hp).1
  have agree (t : ℝ) (x : Ambient m) (hx : x∈closedBall (0:Ambient m) 1) : b (t,x)=c (t,x) := by
    rw [val,fixed t x hx]
  have flat (p : ℝ × Ambient m) (hp : p∈b.source) : b p∈G.image ↔ p.1≤0 := by
    rw [srcW] at hp
    have pos := (level p hp).2
    have out : 0<D (R p) ↔ b p∉G.image := by
      rw [val,←sign _ (inW hp).2]
      change 0<1-‖e (c (R p))‖^2 ↔ ‖e (c (R p))‖<1
      rw [sub_pos,sq_lt_one_iff₀ (norm_nonneg _)]
    rw [←not_iff_not,←out,pos,not_le]
  have faceB : {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ b.source := srcW ▸ faceW
  -- A collar of positive depth over the closed unit disk.
  obtain ⟨u,v,ou,_,hu,hv,inside⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
    (isCompact_closedBall (0:Ambient m) 1) oW faceW
  obtain ⟨η,ηpos,ball⟩ := Metric.isOpen_iff.mp ou 0 (hu rfl)
  have collar : Ioo (-η) η ×ˢ closedBall (0:Ambient m) 1 ⊆ b.source := by
    rw [srcW]
    intro p hp
    refine inside ⟨ball ?_,hv hp.2⟩
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
    exact hp.1
  -- A product band of the rim with image in the outer disk.
  have rimIn : rimBand m 0 ⊆ b.source ∩ b ⁻¹' interior F.image := by
    intro p hp
    have rim := rimBand_zero_subset hp
    have unitBall : p.2∈closedBall (0:Ambient m) 1 := sphere_subset_closedBall rim.2
    have zero : p.1=0 := rim.1
    refine ⟨faceB ⟨rim.1,unitBall⟩,?_⟩
    change b (p.1,p.2)∈interior F.image
    rw [agree p.1 p.2 unitBall,zero]
    exact nested (closed.frontier_subset (face p.2 unitBall))
  obtain ⟨r,rpos,band⟩ := exists_rimBand_subset (b.isOpen_inter_preimage isOpen_interior) rimIn
  have half : 2*(min r (1/4)/2)=min r (1/4) := by ring
  refine ⟨b,min r (1/4)/2,η,?_,?_,agree,?_,faceB,ηpos,collar,
    half_pos (lt_min rpos (by norm_num)),?_,?_,flat,?_⟩
  · exact sc.comp R.contDiff.contDiffOn fun p hp => hp.1
  · exact R.symm.contDiff.comp_contDiffOn (sic.mono fun y hy => hy.1)
  · intro p hp hx
    rw [srcW] at hp
    have h := (inW hp).1
    rwa [show R p=p from fixed p.1 p.2 hx] at h
  · rw [half]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · rw [half]; exact fun p hp => (band (rimBand_mono (min_le_left _ _) hp)).1
  · rw [half]
    rintro _ ⟨p,hp,rfl⟩
    exact interior_subset (band (rimBand_mono (min_le_left _ _) hp)).2

/-- From the usual collar chart hypotheses at both ends there are repaired
collar charts, agreeing with the given ones over the closed unit disk, a
collar depth and a band radius, such that the repaired charts flatten the
inner disks on the product bands of the rims, and such that every original
bridge with added fillets in these bands has material sheets. The band
conditions of the bridge refer to the repaired charts. -/
theorem band_chart_material_sheets [NeZero m] [T2Space M] [CompactSpace M]
    {F G : Bool → SmoothDiskEmbedding (m+1)}
    {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
    (nested : ∀ i, (G i).image⊆interior (F i).image)
    (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
    (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)
    (face : ∀ i x, x∈closedBall (0:Ambient m) 1 → c i (0,x)∈frontier (G i).image)
    (side : ∀ i x, x∈closedBall (0:Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image)
    (f : ImmersedRegion (m+1) M N) :
    ∃ (b : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) (B η : ℝ),
      0<B ∧ 2*B<1 ∧ 0<η ∧
      (∀ i t x, x∈closedBall (0:Ambient m) 1 → b i (t,x)=c i (t,x)) ∧
      (∀ i, Ioo (-η) η ×ˢ closedBall (0:Ambient m) 1 ⊆ (b i).source) ∧
      (∀ i, rimBand m (2*B) ⊆ (b i).source) ∧
      (∀ i, ∀ p∈rimBand m (2*B), (b i p∈(G i).image ↔ p.1≤0)) ∧
      (∀ i, b i '' rimBand m (2*B) ⊆ (F i).image) ∧
      ∀ Q : BandFillet F G b f,
        ∃ (c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
          (S' : StandardAttachment F G c') (L : MaterialSheets S' f), S'.Round ∧
          (∀ i, Q.ann i ∪ Q.fil i ⊆ L.cap i) ∧ Q.tube ⊆ L.tube ∧ (∀ i, Q.fil i ⊆ L.tube) ∧
          ∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube := by
  choose b B η sb sib agree _ faceB ηpos collar Bpos Blt band flat inside using fun i =>
    exists_band_chart (F i) (G i) (nested i) (c i) (cover i) (sc i) (sic i) (face i) (side i)
  have small (i : Bool) : 2*min (B false) (B true)≤2*B i := by
    cases i
    · linarith [min_le_left (B false) (B true)]
    · linarith [min_le_right (B false) (B true)]
  have depth (i : Bool) : min (η false) (η true)≤η i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨b,min (B false) (B true),min (η false) (η true),lt_min (Bpos false) (Bpos true),
    lt_of_le_of_lt (small false) (Blt false),lt_min (ηpos false) (ηpos true),agree,?_,?_,?_,?_,?_⟩
  · exact fun i p hp => collar i ⟨⟨by linarith [hp.1.1,depth i],by linarith [hp.1.2,depth i]⟩,hp.2⟩
  · exact fun i => (rimBand_mono (small i)).trans (band i)
  · exact fun i p hp => flat i p (band i (rimBand_mono (small i) hp))
  · exact fun i => (image_mono (rimBand_mono (small i))).trans (inside i)
  · intro Q
    exact squeeze_material_sheets nested faceB sb sib
      (fun i x hx => by rw [agree i 0 x hx]; exact face i x hx)
      (fun i x hx => by
        filter_upwards [side i x hx] with t ht
        rw [agree i t x hx]; exact ht) Q

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_band_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.band_chart_material_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
