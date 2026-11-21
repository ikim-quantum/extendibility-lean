import ExtendibilityPaper.SectionNine.BridgeCapOriginalSqueezeAmbient
import ExtendibilityPaper.SectionNine.BridgeCapOriginalFilletReparametrize
import ExtendibilityPaper.SectionNine.BridgeCapPrescribedCollarChart

/-! Material sheets for an added fillet of fixed size in a product band.

The collar chart `c i` of the tube at each end flattens the inner disk on
the band of radius `2 * B` around the rim, and the band lies in the outer
disk. The added fillet lies in the chart image of the band of radius `B`,
on either side of the inner sphere, and it meets the tube wall only inside
that band. No condition relates the fillet to the standard attachment.

The ambient squeeze toward the rim preserves both physical disks. The
standard attachment is pulled back along it, the new collar chart is the
old one followed by the inverse squeeze, and the tube coordinate is
changed near the two ends by the same squeeze in collar coordinates. The
source, the immersion and all pieces are unchanged. For a small enough
squeeze factor the fillet lies in the rim zone of the pulled back
attachment, and the fillet construction gives material sheets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

section Tube
variable {B k : ℝ} (hB : 0<B) (hB2 : 2*B<1) (hk : 0<k) (hk1 : k≤1)

/-- The squeeze at the end `i` in the tube coordinate. -/
def endSqueeze (i : Bool) : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m) :=
  (portCoordinates (portSign i) (by rw [pow_two]; exact portSign_mul_self i)).symm.trans
    ((rimSqueeze hB hk hk1 hB2).trans
      (portCoordinates (portSign i) (by rw [pow_two]; exact portSign_mul_self i)))

theorem endSqueeze_apply (i : Bool) (q : ℝ × Ambient m) :
    endSqueeze hB hB2 hk hk1 i q=
      (portSign i*(1+(rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2)).1),
        (rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2)).2) := rfl

theorem endSqueeze_fixed (i : Bool) {q : ℝ × Ambient m} (h : portSign i*q.1≤0) :
    endSqueeze hB hB2 hk hk1 i q=q := by
  have far : (portSign i*q.1-1,q.2)∉rimBand m (2*B) := by
    intro hp
    have bound := (abs_le.mp ((abs_fst_le_rimCoord (portSign i*q.1-1,q.2)).trans hp)).1
    change -(2*B)≤portSign i*q.1-1 at bound
    linarith
  rw [endSqueeze_apply,rimSqueeze_fixed hB hk hk1 hB2 far]
  apply Prod.ext
  · change portSign i*(1+(portSign i*q.1-1))=q.1
    rw [show portSign i*(1+(portSign i*q.1-1))=portSign i*portSign i*q.1 by ring,
      portSign_mul_self,one_mul]
  · rfl

/-- At a point on the side of the end `i`, the squeezed point in collar
coordinates is the squeeze of the collar coordinates of the point. -/
theorem endSqueeze_collar (i : Bool) (q : ℝ × Ambient m) :
    (portSign i*(endSqueeze hB hB2 hk hk1 i q).1-1,(endSqueeze hB hB2 hk hk1 i q).2)=
      rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2) := by
  rw [endSqueeze_apply]
  apply Prod.ext
  · change portSign i*(portSign i*(1+(rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2)).1))-1=_
    rw [←mul_assoc,portSign_mul_self,one_mul,add_sub_cancel_left]
  · rfl

theorem endSqueeze_side (i : Bool) {q : ℝ × Ambient m} (h : 0<portSign i*q.1) :
    0<portSign i*(endSqueeze hB hB2 hk hk1 i q).1 := by
  obtain ⟨μ,lo,hi,eq,_⟩ := rimSqueeze_coordinates hB hk hk1 hB2 (portSign i*q.1-1,q.2)
  have collar := congrArg Prod.fst (endSqueeze_collar hB hB2 hk hk1 i q)
  change portSign i*(endSqueeze hB hB2 hk hk1 i q).1-1=
    (rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2)).1 at collar
  rw [eq] at collar
  change portSign i*(endSqueeze hB hB2 hk hk1 i q).1-1=μ*(portSign i*q.1-1) at collar
  have pos : 0<μ := hk.trans_le lo
  nlinarith [mul_pos pos h]

/-- The squeeze of the tube coordinate at both ends. -/
def tubeSqueeze : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m) :=
  (endSqueeze hB hB2 hk hk1 false).trans (endSqueeze hB hB2 hk hk1 true)

theorem tubeSqueeze_apply (q : ℝ × Ambient m) :
    tubeSqueeze hB hB2 hk hk1 q=
      endSqueeze hB hB2 hk hk1 true (endSqueeze hB hB2 hk hk1 false q) := rfl

theorem tubeSqueeze_side (i : Bool) {q : ℝ × Ambient m} (h : 0<portSign i*q.1) :
    tubeSqueeze hB hB2 hk hk1 q=endSqueeze hB hB2 hk hk1 i q := by
  rw [tubeSqueeze_apply]
  cases i
  · have side := endSqueeze_side hB hB2 hk hk1 false h
    rw [portSign_false] at side
    exact endSqueeze_fixed hB hB2 hk hk1 true (by rw [portSign_true]; linarith)
  · rw [portSign_true] at h
    rw [endSqueeze_fixed hB hB2 hk hk1 false (by rw [portSign_false]; linarith)]

theorem tubeSqueeze_center {q : ℝ × Ambient m} (h : q.1=0) : tubeSqueeze hB hB2 hk hk1 q=q := by
  rw [tubeSqueeze_apply,endSqueeze_fixed hB hB2 hk hk1 false (by rw [h,mul_zero]),
    endSqueeze_fixed hB hB2 hk hk1 true (by rw [h,mul_zero])]

/-- The squeeze does not move a point to the other half of the tube. -/
theorem tubeSqueeze_side_of (i : Bool) {q : ℝ × Ambient m}
    (h : 0<portSign i*(tubeSqueeze hB hB2 hk hk1 q).1) : 0<portSign i*q.1 := by
  by_contra not
  rcases (not_lt.mp not).lt_or_eq with neg|zero
  · have other : 0<portSign (!i)*q.1 := by
      cases i
      · rw [portSign_false] at neg; change 0<portSign true*q.1; rw [portSign_true]; linarith
      · rw [portSign_true] at neg; change 0<portSign false*q.1; rw [portSign_false]; linarith
    have moved := endSqueeze_side hB hB2 hk hk1 (!i) other
    rw [←tubeSqueeze_side hB hB2 hk hk1 (!i) other] at moved
    cases i
    · rw [portSign_false] at h; change 0<portSign true*_ at moved; rw [portSign_true] at moved
      linarith
    · rw [portSign_true] at h; change 0<portSign false*_ at moved; rw [portSign_false] at moved
      linarith
  · have center : q.1=0 := by
      cases i
      · rw [portSign_false] at zero; linarith
      · rw [portSign_true] at zero; linarith
    rw [tubeSqueeze_center hB hB2 hk hk1 center,center,mul_zero] at h
    exact lt_irrefl _ h

theorem tubeSqueeze_collar (i : Bool) {q : ℝ × Ambient m} (h : 0<portSign i*q.1) :
    (portSign i*(tubeSqueeze hB hB2 hk hk1 q).1-1,(tubeSqueeze hB hB2 hk hk1 q).2)=
      rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2) := by
  rw [tubeSqueeze_side hB hB2 hk hk1 i h]
  exact endSqueeze_collar hB hB2 hk hk1 i q

/-- The squeeze preserves the open cylinder of the tube coordinate. -/
theorem tubeSqueeze_cylinder {q : ℝ × Ambient m}
    (hq : q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) :
    tubeSqueeze hB hB2 hk hk1 q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 := by
  have one (i : Bool) (h : 0<portSign i*q.1) :
      portSign i*(tubeSqueeze hB hB2 hk hk1 q).1∈Ioo (0:ℝ) 1 ∧
        (tubeSqueeze hB hB2 hk hk1 q).2∈closedBall (0:Ambient m) 1 := by
    have collar := tubeSqueeze_collar hB hB2 hk hk1 i h
    obtain ⟨μ,lo,hi,eq,_⟩ := rimSqueeze_coordinates hB hk hk1 hB2 (portSign i*q.1-1,q.2)
    have first := congrArg Prod.fst collar
    have second := congrArg Prod.snd collar
    change portSign i*(tubeSqueeze hB hB2 hk hk1 q).1-1=
      (rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2)).1 at first
    change (tubeSqueeze hB hB2 hk hk1 q).2=
      (rimSqueeze hB hk hk1 hB2 (portSign i*q.1-1,q.2)).2 at second
    rw [eq] at first
    change portSign i*(tubeSqueeze hB hB2 hk hk1 q).1-1=μ*(portSign i*q.1-1) at first
    have below := portSign_mul_lt i hq.1
    have pos : 0<μ := hk.trans_le lo
    refine ⟨⟨by nlinarith [mul_pos pos h],by nlinarith [mul_pos pos (sub_pos.mpr below)]⟩,?_⟩
    rw [second]
    exact (rimSqueeze_snd_ball hB hk hk1 hB2 _).mpr hq.2
  rcases lt_trichotomy q.1 0 with neg|zero|pos
  · obtain ⟨range,ball⟩ := one false (by rw [portSign_false]; linarith)
    rw [portSign_false] at range
    exact ⟨⟨by linarith [range.2],by linarith [range.1]⟩,ball⟩
  · rw [tubeSqueeze_center hB hB2 hk hk1 zero]; exact hq
  · obtain ⟨range,ball⟩ := one true (by rw [portSign_true]; linarith)
    rw [portSign_true] at range
    exact ⟨⟨by linarith [range.1],by linarith [range.2]⟩,ball⟩

end Tube

/-- The original bridge with an added fillet in a product band of the rim.
`collarDepth` is the depth of the collar of the tube on which the
immersion is the collar chart. `band` is the radius of the band around
the rim containing the fillet. The collar chart flattens the inner disk
on the band of twice that radius. -/
structure BandFillet (F G : Bool → SmoothDiskEmbedding (m+1))
    (c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (f : ImmersedRegion (m+1) M N) where
  ann : Bool → Set M
  compact_ann : ∀ i, IsCompact (ann i)
  ann_shell : ∀ i, MapsTo f.map (ann i) ((F i).image \ interior (G i).image)
  fil : Bool → Set M
  compact_fil : ∀ i, IsCompact (fil i)
  ext_disjoint : Disjoint (ann false ∪ fil false) (ann true ∪ fil true)
  ext_injective : ∀ i, InjOn f.map (ann i ∪ fil i)
  tube : Set M
  open_tube : IsOpen tube
  cover : ∀ x, (∃ i, x∈ann i ∪ fil i) ∨ x∈tube
  coord : M → ℝ × Ambient m
  smooth_coord : ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ coord tube
  regular_coord : ∀ x∈tube, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) coord x)
  coord_injective : InjOn coord tube
  cylinder : MapsTo coord tube (Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  collarDepth : ℝ
  collar_le : collarDepth ≤ 1
  collar : ∀ i, ∀ y∈tube, 1-collarDepth<portSign i*(coord y).1 →
    (portSign i*(coord y).1-1,(coord y).2)∈(c i).source ∧
      f.map y=c i (portSign i*(coord y).1-1,(coord y).2)
  fil_collar : ∀ i, ∀ x∈fil i, ∀ y∈tube, 1-collarDepth<portSign i*(coord y).1 →
    f.map x=f.map y → x=y
  ends : ∀ i, ∀ x∈ann i ∩ closure tube,
    Tendsto (fun y => (coord y).1) (𝓝[tube] x) (𝓝 (portSign i))
  band : ℝ
  band_pos : 0<band
  band_small : 2*band<collarDepth
  band_source : ∀ i, rimBand m (2*band) ⊆ (c i).source
  band_flat : ∀ i, ∀ p∈rimBand m (2*band), (c i p∈(G i).image ↔ p.1≤0)
  band_inside : ∀ i, c i '' rimBand m (2*band) ⊆ (F i).image
  fil_band : ∀ i, f.map '' fil i ⊆ c i '' rimBand m band
  fil_adjacent : ∀ i, ∀ x∈fil i ∩ closure tube, ∀ᶠ y in 𝓝 x, y∈tube →
    1-collarDepth<portSign i*(coord y).1 ∧
      (portSign i*(coord y).1-1,(coord y).2)∈rimBand m band

namespace BandFillet
variable {f : ImmersedRegion (m+1) M N} (Q : BandFillet F G c f)
  (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
  (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target) {k : ℝ} (hk : 0<k) (hk1 : k≤1)

theorem band_lt : 2*Q.band<1 := lt_of_lt_of_le Q.band_small Q.collar_le

/-- The ambient squeeze at the end `i`. -/
def ambient (i : Bool) : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1) :=
  rimAmbient (c i) (sc i) (sic i) Q.band_pos Q.band_lt hk hk1 (Q.band_source i)

theorem ambient_outer (i : Bool) : Q.ambient sc sic hk hk1 i '' (F i).image=(F i).image :=
  rimAmbient_image_superset (c i) (sc i) (sic i) Q.band_pos Q.band_lt hk hk1 (Q.band_source i)
    (Q.band_inside i)

theorem ambient_inner (i : Bool) : Q.ambient sc sic hk hk1 i '' (G i).image=(G i).image :=
  rimAmbient_image_flat (c i) (sc i) (sic i) Q.band_pos Q.band_lt hk hk1 (Q.band_source i)
    (Q.band_flat i)

/-- The collar charts after the inverse ambient squeeze. -/
def chart (i : Bool) : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)) :=
  (c i).transHomeomorph (Q.ambient sc sic hk hk1 i).symm.toHomeomorph

theorem chart_apply (i : Bool) (p : ℝ × Ambient m) :
    Q.chart sc sic hk hk1 i p=(Q.ambient sc sic hk hk1 i).symm (c i p) := rfl

/-- On the source of the collar chart, the new chart at the squeezed point
is the old chart at the point. -/
theorem chart_squeeze (i : Bool) {p : ℝ × Ambient m} (hp : p∈(c i).source) :
    Q.chart sc sic hk hk1 i (rimSqueeze Q.band_pos hk hk1 Q.band_lt p)=c i p := by
  rw [chart_apply]
  apply (Q.ambient sc sic hk hk1 i).injective
  exact ((Q.ambient sc sic hk hk1 i).apply_symm_apply _).trans
    (rimAmbient_chart (c i) (sc i) (sic i) Q.band_pos Q.band_lt hk hk1 (Q.band_source i) hp).symm

/-- The standard attachment pulled back along the ambient squeezes. -/
def attachment (S : StandardAttachment F G c) : StandardAttachment F G (Q.chart sc sic hk hk1) :=
  S.pull (Q.ambient sc sic hk hk1) (Q.ambient_outer sc sic hk hk1) (Q.ambient_inner sc sic hk hk1)
    (Q.chart sc sic hk hk1) (fun i p _ _ => (Q.ambient sc sic hk hk1 i).apply_symm_apply (c i p))

/-- The tube coordinate after the squeeze at both ends. -/
def newCoord (y : M) : ℝ × Ambient m := tubeSqueeze Q.band_pos Q.band_lt hk hk1 (Q.coord y)

/-- A fillet attachment for the pulled back standard attachment, with the
same pieces, when the squeeze factor is small enough. -/
theorem exists_attachment (S : StandardAttachment F G c) {ε₁ : ℝ} (pos₁ : 0<ε₁)
    (seam : ∀ i, Ioo (-ε₁) ε₁ ×ˢ closedBall (0:Ambient m) 1 ⊆ S.seam i)
    (small : k*Q.band<ε₁)
    (zone : ∀ i, c i '' rimBand m (k*Q.band) ⊆ S.rimZone (min ε₁ Q.collarDepth) i) :
    ∃ A : FilletAttachment (Q.attachment sc sic hk hk1 S) f,
      A.ann=Q.ann ∧ A.fil=Q.fil ∧ A.tube=Q.tube := by
  have etaPos : 0<Q.collarDepth := by linarith [Q.band_small,Q.band_pos]
  have point (i : Bool) {y : M} (side : 0<portSign i*(Q.coord y).1) :
      (portSign i*(Q.newCoord hk hk1 y).1-1,(Q.newCoord hk hk1 y).2)=
        rimSqueeze Q.band_pos hk hk1 Q.band_lt (portSign i*(Q.coord y).1-1,(Q.coord y).2) :=
    tubeSqueeze_collar Q.band_pos Q.band_lt hk hk1 i side
  -- The collar relation in the new chart and the new coordinate.
  have attach (i : Bool) {y : M} (hy : y∈Q.tube)
      (old : 1-Q.collarDepth<portSign i*(Q.coord y).1) :
      f.map y=Q.chart sc sic hk hk1 i
        (portSign i*(Q.newCoord hk hk1 y).1-1,(Q.newCoord hk hk1 y).2) := by
    obtain ⟨src,eq⟩ := Q.collar i y hy old
    rw [point i (by linarith [Q.collar_le]),Q.chart_squeeze sc sic hk hk1 i src]
    exact eq
  -- A shallow point in the new coordinate is in the given collar.
  have shallow (i : Bool) {y : M} (hy : y∈Q.tube) {ε : ℝ} (le : ε≤Q.collarDepth)
      (new : 1-ε<portSign i*(Q.newCoord hk hk1 y).1) :
      1-Q.collarDepth<portSign i*(Q.coord y).1 := by
    have side : 0<portSign i*(Q.coord y).1 :=
      tubeSqueeze_side_of Q.band_pos Q.band_lt hk hk1 i (by
        change 0<portSign i*(Q.newCoord hk hk1 y).1
        linarith [Q.collar_le])
    have first := congrArg Prod.fst (point i side)
    change portSign i*(Q.newCoord hk hk1 y).1-1=
      (rimSqueeze Q.band_pos hk hk1 Q.band_lt (portSign i*(Q.coord y).1-1,(Q.coord y).2)).1
      at first
    by_cases inBand : (portSign i*(Q.coord y).1-1,(Q.coord y).2)∈rimBand m (2*Q.band)
    · have bound := (abs_le.mp ((abs_fst_le_rimCoord _).trans inBand)).1
      change -(2*Q.band)≤portSign i*(Q.coord y).1-1 at bound
      linarith [Q.band_small]
    · rw [rimSqueeze_fixed Q.band_pos hk hk1 Q.band_lt inBand] at first
      change portSign i*(Q.newCoord hk hk1 y).1-1=portSign i*(Q.coord y).1-1 at first
      linarith
  refine ⟨{ ann := Q.ann
            compact_ann := Q.compact_ann
            ann_shell := Q.ann_shell
            fil := Q.fil
            compact_fil := Q.compact_fil
            ext_disjoint := Q.ext_disjoint
            ext_injective := Q.ext_injective
            tube := Q.tube
            open_tube := Q.open_tube
            cover := Q.cover
            coord := Q.newCoord hk hk1
            smooth_coord :=
              (tubeSqueeze Q.band_pos Q.band_lt hk hk1).contDiff.contMDiff.comp_contMDiffOn
                Q.smooth_coord
            regular_coord := fun x hx =>
              regular_after_map (e:=tubeSqueeze Q.band_pos Q.band_lt hk hk1) (g:=Q.coord)
                (((tubeSqueeze Q.band_pos Q.band_lt hk hk1).contDiff.contDiffAt).differentiableAt
                  (by simp))
                (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective
                  (tubeSqueeze Q.band_pos Q.band_lt hk hk1) (Q.coord x)).1
                ((Q.smooth_coord.contMDiffAt (Q.open_tube.mem_nhds hx)).mdifferentiableAt
                  (by simp))
                (Q.regular_coord x hx)
            coord_injective := fun a ha b hb eq =>
              Q.coord_injective ha hb ((tubeSqueeze Q.band_pos Q.band_lt hk hk1).injective eq)
            cylinder := fun y hy =>
              tubeSqueeze_cylinder Q.band_pos Q.band_lt hk hk1 (Q.cylinder hy)
            seamDepth := ε₁
            seam_depth := seam
            near_attach := ?_
            depth := min ε₁ Q.collarDepth
            depth_le := min_le_left _ _
            fil_zone := ?_
            collar_attach := fun i y hy new => attach i hy (shallow i hy (min_le_right _ _) new)
            fil_collar := fun i x hx y hy new eq =>
              Q.fil_collar i x hx y hy (shallow i hy (min_le_right _ _) new) eq },rfl,rfl,rfl⟩
  · -- Tube points near the enlarged annular pieces.
    intro i x hx
    have old : ∀ᶠ y in 𝓝 x, y∈Q.tube → 1-Q.collarDepth<portSign i*(Q.coord y).1 ∧
        ((portSign i*(Q.coord y).1-1,(Q.coord y).2)∈rimBand m Q.band ∨
          1-ε₁<portSign i*(Q.coord y).1) := by
      rcases hx.1 with ha|hf
      · have t1 : Tendsto (fun y => portSign i*(Q.coord y).1) (𝓝[Q.tube] x) (𝓝 1) := by
          have h := (tendsto_const_nhds (x:=portSign i)).mul (Q.ends i x ⟨ha,hx.2⟩)
          rwa [portSign_mul_self] at h
        apply eventually_nhdsWithin_iff.mp
        filter_upwards [t1.eventually (lt_mem_nhds (by linarith : 1-Q.collarDepth<1)),
          t1.eventually (lt_mem_nhds (by linarith : 1-ε₁<1))] with y h1 h2
        exact ⟨h1,Or.inr h2⟩
      · filter_upwards [Q.fil_adjacent i x ⟨hf,hx.2⟩] with y h inT
        exact ⟨(h inT).1,Or.inl (h inT).2⟩
    filter_upwards [old] with y h inT
    obtain ⟨collar,place⟩ := h inT
    refine ⟨?_,attach i inT collar⟩
    have side : 0<portSign i*(Q.coord y).1 := by linarith [Q.collar_le]
    have first := congrArg Prod.fst (point i side)
    change portSign i*(Q.newCoord hk hk1 y).1-1=
      (rimSqueeze Q.band_pos hk hk1 Q.band_lt (portSign i*(Q.coord y).1-1,(Q.coord y).2)).1
      at first
    rcases place with core|near
    · have thin := rimSqueeze_core_mem Q.band_pos hk hk1 Q.band_lt core
      have bound := (abs_le.mp ((abs_fst_le_rimCoord _).trans thin)).1
      linarith
    · obtain ⟨μ,lo,hi,eq,_⟩ := rimSqueeze_coordinates Q.band_pos hk hk1 Q.band_lt
        (portSign i*(Q.coord y).1-1,(Q.coord y).2)
      rw [eq] at first
      change portSign i*(Q.newCoord hk hk1 y).1-1=μ*(portSign i*(Q.coord y).1-1) at first
      have below := portSign_mul_lt i (Q.cylinder inT).1
      have pos : 0<μ := hk.trans_le lo
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_pos.mpr below).le]
  · -- The fillet lies in the rim zone of the pulled back attachment.
    intro i x hx
    obtain ⟨p,hp,eq⟩ := Q.fil_band i ⟨x,hx,rfl⟩
    change Q.ambient sc sic hk hk1 i (f.map x)∈S.rimZone (min ε₁ Q.collarDepth) i
    rw [←eq]
    exact zone i (rimAmbient_core (c i) (sc i) (sic i) Q.band_pos Q.band_lt hk hk1
      (Q.band_source i) hp)

/-- Material sheets on the given source for a fillet of fixed size in the
product band. The squeeze factor is chosen from the standard attachment.
The cap sheets contain the annular pieces and the fillet, the tube sheet
contains the tube and the fillet, and every point is a shell point of a
cap sheet or a point of the tube sheet. -/
theorem exists_sheets [T2Space M] [CompactSpace M] (S : StandardAttachment F G c)
    (round : S.Round) :
    ∃ (k : ℝ) (hk : 0<k) (hk1 : k≤1) (L : MaterialSheets (Q.attachment sc sic hk hk1 S) f),
      (Q.attachment sc sic hk hk1 S).Round ∧
      (∀ i, Q.ann i ∪ Q.fil i ⊆ L.cap i) ∧ Q.tube ⊆ L.tube ∧ (∀ i, Q.fil i ⊆ L.tube) ∧
      ∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube := by
  obtain ⟨ε₁,pos₁,_,seam⟩ := S.exists_seam_depth
  have etaPos : 0<Q.collarDepth := by linarith [Q.band_small,Q.band_pos]
  have depthPos : 0 < min ε₁ Q.collarDepth := lt_min pos₁ etaPos
  -- A band around the rim inside the rim zone, in collar coordinates.
  have thin (i : Bool) : ∃ r, 0<r ∧
      c i '' rimBand m r ⊆ S.rimZone (min ε₁ Q.collarDepth) i := by
    obtain ⟨r,pos,sub⟩ := exists_rimBand_subset
      ((c i).isOpen_inter_preimage (S.isOpen_rimZone (min ε₁ Q.collarDepth) i)) (by
        intro p hp
        have rim := rimBand_zero_subset hp
        exact ⟨Q.band_source i (rimBand_mono (by linarith [Q.band_pos]) hp),
          round.face_rimZone depthPos i
            ⟨p,⟨rim.1,sphere_subset_closedBall rim.2⟩,rfl⟩⟩)
    exact ⟨r,pos,by rintro _ ⟨p,hp,rfl⟩; exact (sub hp).2⟩
  choose r rpos rsub using thin
  let ρ := min (min (r false) (r true)) (min (ε₁/2) Q.band)
  have ρpos : 0<ρ := lt_min (lt_min (rpos false) (rpos true)) (lt_min (by linarith) Q.band_pos)
  have ρle (i : Bool) : ρ≤r i := by
    cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have ρband : ρ≤Q.band := (min_le_right _ _).trans (min_le_right _ _)
  have ρseam : ρ<ε₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hk : 0<ρ/Q.band := div_pos ρpos Q.band_pos
  have hk1 : ρ/Q.band≤1 := (div_le_one Q.band_pos).mpr ρband
  have scale : ρ/Q.band*Q.band=ρ := div_mul_cancel₀ ρ Q.band_pos.ne'
  obtain ⟨A,ea,ef,et⟩ := Q.exists_attachment sc sic hk hk1 S pos₁ seam (by rw [scale]; exact ρseam)
    (fun i => by rw [scale]; exact (image_mono (rimBand_mono (ρle i))).trans (rsub i))
  have roundS : (Q.attachment sc sic hk hk1 S).Round :=
    S.pull_round (Q.ambient sc sic hk hk1) (Q.ambient_outer sc sic hk hk1)
      (Q.ambient_inner sc sic hk hk1) _ round
  obtain ⟨L,caps,tube,filTube,_,_,pieces,_⟩ := A.exists_sheets roundS
  rw [ea,ef] at caps
  rw [et] at tube
  rw [ef] at filTube
  exact ⟨ρ/Q.band,hk,hk1,L,roundS,caps,tube,filTube,pieces⟩

end BandFillet

/-- From the two nested physical disks at each end, collar charts of the
tube which flatten the inner disks on product bands of the rims, and the
original bridge with added fillets in the bands, there are new collar
charts, a standard attachment in round normal form for them, and material
sheets on the given source. -/
theorem squeeze_material_sheets [NeZero m] [T2Space M] [CompactSpace M]
    (nested : ∀ i, (G i).image⊆interior (F i).image)
    (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
    (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)
    (face : ∀ i x, x∈closedBall (0:Ambient m) 1 → c i (0,x)∈frontier (G i).image)
    (side : ∀ i x, x∈closedBall (0:Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image)
    {f : ImmersedRegion (m+1) M N} (Q : BandFillet F G c f) :
    ∃ (c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
      (S' : StandardAttachment F G c') (L : MaterialSheets S' f), S'.Round ∧
      (∀ i, Q.ann i ∪ Q.fil i ⊆ L.cap i) ∧ Q.tube ⊆ L.tube ∧ (∀ i, Q.fil i ⊆ L.tube) ∧
      ∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube := by
  obtain ⟨S,round⟩ := standard_attachment_exists_round F G nested c cover sc sic face side
  obtain ⟨k,hk,hk1,L,roundS,h⟩ := Q.exists_sheets sc sic S round
  exact ⟨Q.chart sc sic hk hk1,Q.attachment sc sic hk hk1 S,L,roundS,h⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.tubeSqueeze_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.tubeSqueeze_cylinder,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.ambient_outer,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.ambient_inner,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.attachment,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.exists_attachment,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.exists_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.squeeze_material_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
