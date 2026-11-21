import ExtendibilityPaper.SectionNine.MergingReadoutOffsetWide
import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskSmooth

/-! Inputs of the selected-sheet theorem for the offset readout body, with
trench radius equal to the thickness `a` of the merging configuration.
For `640a ≤ s` and lobe height `a ≤ h ≤ 11a/10` the smoothed offset body
is the image of a tame disk `X` with

* `B ⊆ X.image` and `C ⊆ X.image`,
* `X.image ⊆ cthickening (w+κ) (readoutBody F i h (3a/4))`,
* `thickening (2r) X.image ⊆ Y \ thickening (a/2) Γ` when `2r+w+κ ≤ a/4`
  and `Y` contains the open `(2r+w+κ+h)`-neighborhood of the filled sphere,
* every ball of radius `R` centred in `thickening (2r) X.image` inside the
  open `(2r+w+κ+h+R)`-neighborhood of the filled sphere.

The parameter inequalities have solutions for every `a` and every
macroscopic constant. A trench radius below `a/2` is excluded: the body
then meets the open `a/2`-neighborhood of the band, outside the domain of
the retained section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- **Inputs of the selected-sheet theorem for the offset body.** -/
theorem offset_readout_inputs {s a h w κ R r ρ : ℝ} (P : Physical F i s a) (wide : 640*a ≤ s)
    (hah : a ≤ h) (hhigh : h ≤ 11*a/10) (hw : 0 < w) (hwa : w ≤ a/4096) (hκ : 0 < κ)
    (hκw : κ ≤ w/1024) (hR : 0 < R) (hRw : R ≤ w/128) (hr : 0 ≤ r) {Y : Set (Ambient d)}
    (hY : thickening ρ F.image ⊆ Y) (fit : 2*r+(w+κ)+h ≤ ρ) (margin : 2*r+(w+κ) ≤ a/4) :
    ∃ X : SmoothDiskEmbedding d,
      X.image=smoothDistanceSublevel
        ((F.image ∪ cthickening h (capPair F i)) \ thickening a (offsetBand F i (a/5))) w κ hκ ∧
      X.IsTameBoundary R ∧ (configuration F i a).B ⊆ X.image ∧
      (configuration F i a).C ⊆ X.image ∧
      X.image ⊆ cthickening (w+κ) (readoutBody F i h (3*a/4)) ∧
      thickening (2*r) X.image ⊆ Y \ thickening (a/2) (F.boundaryMap '' band i) ∧
      ∀ x∈thickening (2*r) X.image, ball x R ⊆ thickening (2*r+(w+κ)+h+R) F.image := by
  have ha := P.ha
  have hs := P.tame.1
  obtain ⟨-,-,-,⟨X,image,tame⟩,lower,upper,bc⟩ := offset_readout_disk_wide F i P ha wide
    (by linarith : 9*a/10 ≤ h) hhigh hw hwa hκ hκw
  have hS : IsCompact ((F.image ∪ cthickening h (capPair F i)) \
      thickening a (offsetBand F i (a/5))) :=
    (F.isCompact_image.union (isCompact_capPair F i).cthickening).diff isOpen_thickening
  have hne : ((F.image ∪ cthickening h (capPair F i)) \
      thickening a (offsetBand F i (a/5))).Nonempty :=
    (readoutBody_nonempty F i P.tame (by linarith : 0 ≤ h) (by linarith)).mono
      ((readoutBody_mono F i le_rfl hah).trans lower)
  have BC := bc a le_rfl hah
  have inner : (F.image ∪ cthickening h (capPair F i)) \ thickening a (offsetBand F i (a/5)) ⊆
      X.image := by
    rw [image]
    exact (self_subset_cthickening _).trans
      (cthickening_subset_smoothDistanceSublevel hS w κ hκ (by linarith))
  have outer : X.image ⊆ cthickening (w+κ) (readoutBody F i h (3*a/4)) := by
    rw [image]
    exact (smoothDistanceSublevel_subset_cthickening hS hne w κ hκ).trans
      (cthickening_subset_of_subset _ upper)
  have e0 : 0 ≤ w+κ := by linarith
  have h0 : 0 ≤ h := by linarith
  refine ⟨X,image,tame.mono hR hRw,(subset_union_left.trans BC).trans inner,
    (subset_union_right.trans BC).trans inner,outer,
    readout_room F i e0 h0 outer hY fit (by linarith),?_⟩
  intro x hx
  have step : X.image ⊆ cthickening (w+κ+h) F.image :=
    outer.trans ((cthickening_subset_of_subset _
      (readoutBody_subset_cthickening_image F i h0 (3*a/4))).trans
      (cthickening_cthickening_subset e0 h0 _))
  have mem : x∈thickening (2*r+(w+κ+h)) F.image :=
    thickening_cthickening_subset (2*r) (by linarith) _ (thickening_subset_of_subset _ step hx)
  exact (ball_subset_thickening mem R).trans
    ((thickening_thickening_subset R _ _).trans (thickening_mono (by linarith) _))

omit [NeZero d] in
/-- **The parameter inequalities have solutions.** -/
theorem exists_offset_parameters {a cmac : ℝ} (ha : 0 < a) (hc : 0 < cmac) :
    ∃ w κ R r : ℝ, 0 < w ∧ w ≤ a/4096 ∧ 0 < κ ∧ κ ≤ w/1024 ∧ 0 < R ∧ R ≤ w/128 ∧ 0 < r ∧
      r ≤ cmac*R ∧ 2*r+(w+κ) ≤ a/4 := by
  refine ⟨a/4096,a/4096/1024,a/4096/128,min (cmac*(a/4096/128)) (a/16),by positivity,le_rfl,
    by positivity,le_rfl,by positivity,le_rfl,lt_min (by positivity) (by positivity),
    min_le_left _ _,?_⟩
  have := min_le_right (cmac*(a/4096/128)) (a/16)
  linarith

/-- **A trench radius below `a/2` is excluded.** Any set containing the
body with trench radius `m < a/2` around a nonempty part `G` of the band
has no open neighborhood outside the open `a/2`-neighborhood of the band. -/
theorem small_trench_obstruction (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    {G A X Y : Set (Ambient d)} {a m h r : ℝ} (hm : 0 < m) (hms : m < s) (hma : m < a/2)
    (hr : 0 < r) {g : Ambient d} (hg : g∈G) (subG : G ⊆ F.boundaryMap '' band i)
    (hX : (F.image ∪ cthickening h A) \ thickening m G ⊆ X) :
    ¬ thickening (2*r) X ⊆ Y \ thickening (a/2) (F.boundaryMap '' band i) := by
  intro room
  obtain ⟨p,-,rfl⟩ := subG hg
  have abs : |-m| < s := by rwa [abs_neg,abs_of_pos hm]
  let x := F.normalRay (F.outwardNormal ν hs tube) p (-m)
  have inF : x∈F.image := (F.outwardNormal_mem_image_iff ν hs tube p abs).mpr (by linarith)
  have depth : infDist x (range F.boundaryMap)=m := by
    have := F.toImmersedRegion.normalTube_infDist (F.outwardNormal ν hs tube)
      (F.outwardNormal_normalTube_injOn ν hs tube) p (-m) abs
    rw [abs_neg,abs_of_pos hm] at this
    exact this
  have toG : dist x (F.boundaryMap p)=m := by
    have := F.toImmersedRegion.normalTube_dist (F.outwardNormal ν hs tube) p (-m)
    rw [abs_neg,abs_of_pos hm] at this
    exact this
  have out : x∉thickening m G := by
    intro mem
    obtain ⟨z,hz,dz⟩ := mem_thickening_iff.mp mem
    have := infDist_le_dist_of_mem (x:=x) (image_subset_range _ _ (subG hz))
    linarith
  have hxX : x∈thickening (2*r) X := self_subset_thickening (by positivity) _ (hX ⟨Or.inl inF,out⟩)
  exact (room hxX).2 (mem_thickening_iff.mpr ⟨F.boundaryMap p,subG hg,by rw [toG]; exact hma⟩)

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.offset_readout_inputs
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exists_offset_parameters
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.small_trench_obstruction
