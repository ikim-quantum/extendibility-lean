import ExtendibilityPaper.SectionNine.MergingReadoutSeedLobes

/-! The merging readout seed with a tangentially offset band. The numeric
specialization `lobed_disk_standard` fixes all auxiliary constants of
`TrenchData.lobed_disk` in terms of the trench radius `m`: separation
`m/5`, covering radius `m/4`, lobe heights `9m/10 ≤ h ≤ 11m/10`, reach
`m/512`. It applies to the actual caps of the merging configuration and
the offset band, the part of the boundary sphere at distance at least
`m/5` from the caps. The resulting body contains the readout region with
the same radii and lies in the readout region with band clearance `3m/4`,
so it contains BC for `m ≤ a ≤ h`. Two properties of the offset band are
hypotheses: its reach, and that every band point is within `m/4` of it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- **Lobed trench bodies, explicit constants.** -/
theorem lobed_disk_standard (ν : F.toImmersedRegion.UnitNormal) {s R m h w σ : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (curv : F.toImmersedRegion.CurvatureBound ν s) {A G : Set (Ambient d)} (hA : IsCompact A)
    (neA : A.Nonempty) (subA : A ⊆ range F.boundaryMap) (reachA : HasReach A R)
    (hG : IsCompact G) (neG : G.Nonempty) (subG : G ⊆ range F.boundaryMap)
    (reachG : HasReach G R) (hR : 0 < R) (hRs : R ≤ s/2) (hm : 0 < m) (hmR : m ≤ R/8)
    (sep : ∀ a∈A, ∀ g∈G, m/5 ≤ dist a g)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ m/4) (hlow : 9*m/10 ≤ h)
    (hhigh : h ≤ 11*m/10) (hw : 0 < w) (hwm : w ≤ m/4096) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach ((F.image ∪ cthickening h A) \ thickening m G) (m/512) ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel ((F.image ∪ cthickening h A) \ thickening m G) w σ hσ ∧
        D.IsTameBoundary (w/128) := by
  have m2 : 0 < m^2 := by positivity
  have H : TrenchData F ν s G R m (2*m) (9*m/10) (m/64) (1/16) (m/256) :=
    { hs := hs
      tube := tube
      curv := curv
      compact := hG
      nonempty := neG
      sub := F.boundaryMap_range_eq_frontier ▸ subG
      hR := hR
      hRs := by linarith
      reachG := reachG
      hm := hm
      hmR := by linarith
      hmc := le_rfl
      hcs := by linarith
      hcm := by linarith
      h₁0 := by positivity
      hhR := by linarith
      hε := by positivity
      hεm := by linarith
      hμ := by norm_num
      hμ1 := by norm_num
      bound := by nlinarith
      hρ := by positivity
      hρμ := by linarith
      hρR := by linarith
      hρε := by nlinarith
      hρh := by nlinarith
      hρm := by nlinarith }
  have ratio : 2*(9*m/10)/s ≤ 1/4 := by
    rw [div_le_iff₀ hs]
    linarith
  have pyth : (9*m/10)^2+(m/4)^2*(1+2*(9*m/10)/s) < m^2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1+2*(9*m/10)/s ≤ 5/4) (sq_nonneg (m/4))
    nlinarith
  have prod : (h+m/64)*(m+m/64) ≤ (11*m/10+m/64)*(m+m/64) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact H.lobed_disk hA neA subA reachA (ξ:=m/5) (ξ':=m/4) (Δ:=m/10) (ρ₂:=m/512)
    (by positivity) sep cover pyth (by positivity) hlow (by linarith) (by linarith)
    (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by positivity) (by linarith)
    (by linarith) hw (by linarith) hσ hσw

variable (i : Fin d)

/-- The part of the boundary sphere at distance at least `ξ` from the caps. -/
def offsetBand (ξ : ℝ) : Set (Ambient d) :=
  range F.boundaryMap \ thickening ξ (capPair F i)

theorem isCompact_offsetBand (ξ : ℝ) : IsCompact (offsetBand F i ξ) :=
  (isCompact_range F.boundaryMap.contMDiff.continuous).diff isOpen_thickening

theorem offsetBand_separated {ξ : ℝ} {a g : Ambient d} (ha : a∈capPair F i)
    (hg : g∈offsetBand F i ξ) : ξ ≤ dist a g := by
  by_contra lt
  rw [not_le,dist_comm] at lt
  exact hg.2 (mem_thickening_iff.mpr ⟨a,ha,lt⟩)

theorem offsetBand_subset_band {ξ : ℝ} (hξ : 0 < ξ) :
    offsetBand F i ξ ⊆ F.boundaryMap '' band i := by
  rintro g ⟨hg,far⟩
  rw [←patches_cover F i] at hg
  exact hg.resolve_left fun cap => far (self_subset_thickening hξ _ cap)

/-- **The offset readout seed.** -/
theorem offset_readout_disk (ν : F.toImmersedRegion.UnitNormal) {s R m h w σ : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (curv : F.toImmersedRegion.CurvatureBound ν s) (reachA : HasReach (capPair F i) R)
    (neG : (offsetBand F i (m/5)).Nonempty) (reachG : HasReach (offsetBand F i (m/5)) R)
    (cover : ∀ q∈F.boundaryMap '' band i, infDist q (offsetBand F i (m/5)) ≤ m/4)
    (hR : 0 < R) (hRs : R ≤ s/2) (hm : 0 < m) (hmR : m ≤ R/8) (hlow : 9*m/10 ≤ h)
    (hhigh : h ≤ 11*m/10) (hw : 0 < w) (hwm : w ≤ m/4096) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach ((F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)))
        (m/512) ∧
      (∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel
          ((F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5))) w σ hσ ∧
        D.IsTameBoundary (w/128)) ∧
      readoutBody F i h m ⊆
        (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) ∧
      (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) ⊆
        readoutBody F i h (3*m/4) ∧
      ∀ a : ℝ, m ≤ a → a ≤ h → (configuration F i a).B ∪ (configuration F i a).C ⊆
        (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) := by
  have inBand := offsetBand_subset_band F i (by positivity : 0 < m/5)
  have lower : readoutBody F i h m ⊆
      (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) :=
    diff_subset_diff_right (thickening_subset_of_subset m inBand)
  obtain ⟨reach,disk⟩ := lobed_disk_standard F ν hs tube curv (isCompact_capPair F i)
    (capPair_nonempty F i) (capPair_subset_range F i) reachA (isCompact_offsetBand F i _) neG
    diff_subset reachG hR hRs hm hmR (fun a ha g hg => offsetBand_separated F i ha hg)
    (fun q hq notCap => cover q (by
      rw [←patches_cover F i] at hq
      exact hq.resolve_left notCap)) hlow hhigh hw hwm hσ hσw
  refine ⟨reach,disk,lower,?_,fun a ma ah => ?_⟩
  · rintro x ⟨hx,far⟩
    refine ⟨hx,fun near => far ?_⟩
    obtain ⟨q,hq,dq⟩ := mem_thickening_iff.mp near
    rw [mem_thickening_iff_infDist_lt neG]
    have := infDist_le_infDist_add_dist (s:=offsetBand F i (m/5)) (x:=x) (y:=q)
    linarith [cover q hq]
  · exact ((output_subset_readoutBody F i ma).trans (readoutBody_mono F i ah le_rfl)).trans lower

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.lobed_disk_standard
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.offset_readout_disk
