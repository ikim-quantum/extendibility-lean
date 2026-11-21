import ExtendibilityPaper.SectionNine.BridgeCapTransverseRounding
import ExtendibilityPaper.SectionNine.BridgeCappedSourceChart

/-! Recover the marked round source of Lemma 9.4 from a transverse
rounding of the capped attachment. The physical immersion of the bridge
can overlap itself independently of this auxiliary material embedding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ} [NeZero m]
local notation "d" => (m+1)
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- Geometric data only on the two rounding bands. The size of these bands
and the defining function are chosen independently for each realization. -/
structure TransverseSeamRounding (m : ℕ) (Ω : Set (ℝ × Ambient m)) where
  width : ℝ
  width_pos : 0<width
  width_le : width≤1/4
  compact : IsCompact Ω
  outside : ∀ t x, width≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)
  defining : (ℝ × Ambient m) → ℝ
  smooth : ∀ t x, abs (|t|-3)<2*width → ContDiffAt ℝ ∞ defining (t,x)
  section_mem : ∀ t x, abs (|t|-3)<2*width → ((t,x)∈Ω ↔ defining (t,x)≤0)
  center : ∀ t, abs (|t|-3)<2*width → defining (t,0)<0
  outward : ∀ t x, abs (|t|-3)<2*width → defining (t,x)=0 →
    0 < fderiv ℝ (fun y => defining (t,y)) x x

/-- The explicit cap-and-handle rounding satisfies the transverse criterion
for every sufficiently narrow band, including at the rounded rims. -/
theorem reference_transverse_rounding {m : ℕ} {δ : ℝ} (hd : 0<δ) (small : δ≤1/4) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m))
      (S : TransverseSeamRounding m (D '' closedBall 0 1)), S.width=δ := by
  obtain ⟨D,g,sg,pos,profile,off,_⟩ := rounded_handle_disk (m:=m) hd (by linarith)
  let h (t : ℝ) := g t*(16-t^2)
  have sh : ContDiff ℝ ∞ h := sg.mul (contDiff_const.sub (contDiff_id.pow 2))
  have ph {t : ℝ} (near : abs (|t|-3)<2*δ) : 0<h t := by
    apply mul_pos (pos _)
    have bound : |t|≤7/2 := by linarith [(abs_lt.mp near).2]
    have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤7/2)).mpr bound
    rw [sq_abs] at sq; linarith
  refine ⟨D,⟨δ,hd,small,(isCompact_closedBall _ _).image D.continuous,?_,
    fun p => ‖p.2‖^2-h p.1,?_,?_,?_,?_⟩,rfl⟩
  · intro t x far
    apply off
    rcases le_abs.mp far with l|r
    · right; linarith
    · left; linarith
  · intro t x _
    exact (((contDiff_norm_sq ℝ).comp contDiff_snd).sub (sh.comp contDiff_fst)).contDiffAt
  · intro t x _
    rw [profile,sub_nonpos]
  · intro t near
    simpa only [norm_zero,zero_pow (by norm_num : 2≠0),zero_sub,neg_lt_zero] using ph near
  · intro t x near level
    have posX : 0<‖x‖^2 := by linarith [ph near]
    change 0 < (fderiv ℝ (fun y : Ambient m => ‖y‖^2 - h t) x) x
    rw [fderiv_sub_const (f:=fun y : Ambient m => ‖y‖^2) (h t),fderiv_norm_sq_apply]
    simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)

theorem TransverseSeamRounding.disk_embedding {Ω : Set P} (S : TransverseSeamRounding m Ω)
    (coordinates : P ≃ₘ[ℝ] V) : ∃ B : SmoothDiskEmbedding d, B.image=coordinates '' Ω := by
  obtain ⟨D,H,body,_,_,_⟩ := disk_of_transverse_seam_rounding Ω S.compact S.width_pos S.width_le
    S.outside S.defining S.smooth S.section_mem S.center S.outward
  let B := (SmoothDiskEmbedding.round (0:V) 1 zero_lt_one).postcompose ((D.trans H).trans coordinates)
  refine ⟨B,?_⟩
  rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image,←body]
  exact image_comp (⇑coordinates) (⇑(D.trans H)) (closedBall 0 1)

/-- The two original outer labels persist after removing the caps and
normalizing the rounded body. No disk parametrization of that body is
supplied to this theorem. -/
theorem chart_from_transverse_rounding {Ω : Set P} (S : TransverseSeamRounding m Ω)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}
    (coordinates : P ≃ₘ[ℝ] V) (p : Point b R) (physical : Bool → SmoothDiskEmbedding d)
    (j : ImmersedRegion d M N) (injective : Injective j.map) (cap : Bool → SmoothDiskEmbedding d)
    (inside : ∀ i, (cap i).image ⊆ interior (coordinates '' Ω))
    (apart : Disjoint (cap false).image (cap true).image)
    (cut : range j.map=(coordinates '' Ω) \ (interior (cap false).image ∪ interior (cap true).image))
    (label : Bool → RoundBall.Boundary d → N) (continuous : ∀ i, Continuous (label i))
    (opens : ∀ i, IsOpen (range (label i))) (marked : ∀ i, b.inclusion '' range (label i)=j.map ⁻¹' (cap i).image)
    (face : ∀ i, range (p.f.boundaryMap ∘ label i)=frontier (physical i).image)
    (embedded : ∀ i, Injective (p.f.boundaryMap ∘ label i))
    (inward : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (label i n)-s • p.normal.map (label i n)∈(physical i).image)
    (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ k : ImmersedRegion d M N, Injective k.map ∧ range k.map=roundSource u v r ∧
      ∃ labels : OuterFaceLabels k p u v r physical, labels.label=label := by
  obtain ⟨B,eq⟩ := S.disk_embedding coordinates
  rw [←eq] at inside cut
  have hd : 2≤d := by have := NeZero.pos m; omega
  exact chart_from_capped_disk hd p physical j injective B cap inside apart cut label continuous opens marked
    face embedded inward u v hu hv sep hr small

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
