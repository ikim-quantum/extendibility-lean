import ExtendibilityPaper.SectionNine.MergingMaterialPhysicalSupport
import ExtendibilityPaper.SectionNine.MergingOffsetSelectedReadout

/-! # Theorem 9.16 at a fixed small ratio: scales

The manuscript family `Δ_m(s)` consists of the boundary spheres of smooth
disk embeddings whose sphere is an `s`-tame embedded hypersurface, whose two
rims have reach `s`, and whose caps are at distance at least `s`. This is
`Family F i s`. Each field is the manuscript's own condition:
`IsTameBoundary s` is the curvature bound with the two-sided normal tube
injective on `(-s,s)`, and `HasReach · s` is uniqueness of nearest points in
the open `s`-neighbourhood, the manuscript's tameness of a submanifold of
codimension two. The cap and rim parameter of the readout files (`s₁` in
`offset_readout_marginal`, `s` in `ReachIsotopy.Physical`) is therefore the
manuscript's `s` itself, with no loss and no further geometric input.

The thickness condition `a ≤ s/4` of the manuscript is replaced by
`a ≤ ratio d * s` with `ratio d = 1/640`. All widths below are fixed
multiples of `a`:

| quantity | value | source |
|---|---|---|
| trench width `b` | `a/8` | `physical_standard_attachment` |
| smoothing parameter `c` | `1/256` | needs `c ≤ 1/128` |
| inner rounding `ρ` | `a/262144/(1+C_d)` | `C_d` the mollifier constant |
| outer disks `O j`, tame radius | `a/512` | `exists_cap_disk_pair` |
| inner disks `I j`, tame radius | `a/524288` | `exists_cap_annulus_face_disks` |
| buffer of `I j` in `O j` | `a/8` | |
| clearance of the two `a/4`-buffered outer disks | `s/2` | |
| overlap radius of the quotient | `a/8192` | `two_physical_windows` |
| injective material collar | `a/819200` | `physical_overlap_collar` |
| tame radius of the quotient | `a/2048000` | `tame_atlas_of_sheets` |
| readout lobe height `h` | `a` | `offset_readout_inputs` |
| readout smoothing width `w` | `a/4096` | |
| readout kernel `κ` | `a/4194304` | |
| readout disk tame radius `R` | any `R ≤ a/524288` | |
| retained-sheet band clearance | `a/2` | `buffered_retained_sheet` |
| retained-sheet buffer around `B ∪ C` | `a/4` | |

The scales used by the hypotheses are `a ≤ s/4` (cap disks, sheet),
`a/8 ≤ s/8` (tube disk), and `640a ≤ s` (offset readout). The last is the
binding one. The lower bound `a ≥ c_m r₂` enters as `524288*R ≤ a` for the
readout disk; the tame radius of the bridge quotient is `a/2048000`.

`bridge` constructs the bridge quotient with its collar, atlas and retained
sheet from `Family F i s` and `a ≤ ratio d * s` alone.
`selected_readout` is the `B`, `C` readout on the selected sheet with every
width chosen. Neither assumes a reach, a seed or a disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Filter Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall InnerCap MaterialCollar
open ImmersedConstraints FiniteEmbeddedWitness
universe u

/-- The thickness ratio. It does not depend on the sphere, and here not on
the dimension either. -/
def ratio (_d : ℕ) : ℝ := 1/640

theorem ratio_pos (d : ℕ) : 0 < ratio d := by unfold ratio; norm_num

/-- The manuscript family `Δ_m(s)` for the sphere of the disk `F` and the
cap axis `i`. -/
structure Family {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) (s : ℝ) : Prop where
  tame : F.IsTameBoundary s
  rims : ∀ j, HasReach (F.boundaryMap '' rim i j) s
  sep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q

section Scales
variable {d : ℕ} [NeZero d] {F : SmoothDiskEmbedding d} {i : Fin d} {s a : ℝ}

omit [NeZero d] in
/-- The binding scale condition, for the offset readout. -/
theorem wide (small : a ≤ ratio d * s) : 640*a ≤ s := by
  unfold ratio at small
  linarith

omit [NeZero d] in
/-- The manuscript's thickness condition follows. -/
theorem quarter (ha : 0 < a) (small : a ≤ ratio d * s) : a ≤ s/4 := by
  have := wide small
  linarith

/-- The data of the reach isotopies, at the manuscript's own `s`. -/
theorem Family.physical (fam : Family F i s) (dim : 2 ≤ d) (ha : 0 < a)
    (small : a ≤ ratio d * s) : ReachIsotopy.Physical F i s a :=
  ⟨dim,fam.tame,fam.rims,fam.sep,ha,quarter ha small⟩

/-- The data of the tube at trench width `a/8` and smoothing `1/256`. -/
theorem Family.tubeData (fam : Family F i s) (dim : 2 ≤ d)
    (ν : F.toImmersedRegion.UnitNormal) (curv : F.toImmersedRegion.CurvatureBound ν s)
    (ha : 0 < a) (small : a ≤ ratio d * s) : TubeData F i ν s (a/8) (1/256) := by
  have := wide (d:=d) small
  exact ⟨dim,curv,by positivity,by linarith,by norm_num,by norm_num,fam.sep,fam.rims⟩

/-- The injective collar depth of the bridge quotient. -/
theorem collarDepth_eq (ha : 0 < a) :
    min (a/8/65536) (1/256*(a/8)/400)=a/819200 := by
  rw [min_eq_right (by linarith)]
  ring

/-- The tame radius of the bridge quotient. -/
theorem tameRadius_eq (ha : 0 < a) :
    min (min (a/8/64/2) (a/8/65536/2)) (1/256*(a/8)/1000)=a/2048000 := by
  rw [min_eq_right (by linarith : a/8/65536/2 ≤ a/8/64/2),min_eq_right (by linarith)]
  ring

/-- The readout widths fit: with `R ≤ a/524288` and `8r < R`, the witness
neighbourhood has margin `a/4` and stays within `2a` of the filled sphere. -/
theorem readout_fit {R r : ℝ} (hr : 0 < r) (hR : 524288*R ≤ a) (hrR : 8*r < R) :
    R ≤ a/4096/128 ∧ 2*r+(a/4096+a/4096/1024) ≤ a/4 ∧ 2*r+(a/4096+a/4096/1024)+a ≤ 2*a ∧
      2*r+(a/4096+a/4096/1024)+a+R ≤ 2*a := by
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

end Scales

variable {m : ℕ} [NeZero m]

/-- **The bridge of Theorem 9.16 from the manuscript inputs at small ratio.**
For a sphere in `Δ_m(s)` and `0 < a ≤ ratio * s`, with any countable set of
spin positions, there are the outward normal, the outer and inner disks of
the two annuli, and the glued material quotient of the tube with the two
annuli, such that

* the outer faces avoid the spins, the disks are tame at `a/512` and
  `a/524288`, the inner disks have an `a/8` buffer, and the two `a/4`
  buffered outer disks are `s/2` apart;
* the quotient has an injective material collar of depth `a/819200`, smooth
  normal strips, and a tame marked atlas at radius `a/2048000`;
* it has the buffered retained sheet used by both readouts. The same two disks have the prescribed cap
  placement, the buffered seams lie in BE, the tube contains C, and the
  full material projects into BCDE. -/
theorem bridge_with_cap_placement (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1)) {s a : ℝ} (fam : Family F i s)
    (ha : 0 < a) (small : a ≤ ratio (m+1) * s) (spin : Set (Ambient (m+1)))
    (count : spin.Countable) :
    ∃ (ν : F.toImmersedRegion.UnitNormal)
      (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
      (O I : Bool → SmoothDiskEmbedding (m+1))
      (Q : MaterialCollar.Overlap (roundedTubeBody F i ν fam.tame.1 tube (a/8) (1/256))
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν fam.tame.1 tube j (a/8))
        (⋃ j,faceWindow F i ν fam.tame.1 tube j (a/8))
        (⋃ j,{z | reentrantTrench F (F.outwardNormal ν fam.tame.1 tube)
            (F.outwardNormal_normalTube_injOn ν fam.tame.1 tube) (F.boundaryMap '' rim i j)
            (a/8) (1/256) z ≤ 0} ∩ faceWindow F i ν fam.tame.1 tube j (a/8)) (a/8/1024)),
      (∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ a/8/2/16384 ∧ HasPhysicalCapPlacement F i ha hρ O I) ∧
      (∀ j, cthickening (a/8) (frontier (O j).image) ⊆ (configuration F i a).input) ∧
      (configuration F i a).C ⊆ roundedTubeBody F i ν fam.tame.1 tube (a/8) (1/256) ∧
      range Q.phys ⊆ (configuration F i a).support ∧
      F.toImmersedRegion.CurvatureBound ν s ∧
      (∀ j, Disjoint (frontier (O j).image) spin ∧ (O j).IsTameBoundary (a/512) ∧
        (I j).IsTameBoundary (a/524288) ∧ thickening (a/8) (I j).image ⊆ (O j).image) ∧
      (∀ x∈thickening (a/4) (O false).image, ∀ y∈thickening (a/4) (O true).image,
        s/2 < dist x y) ∧
      HasMaterialCollar Q (a/819200) ∧
      MaterialCollar.HasSmoothNormalStrips Q (a/819200) (a/2048000) ∧
      MaterialCollar.HasTameMarkedAtlas (O:=O) (I:=I) Q (a/2048000) ∧
      HasBufferedRetainedSheet F i ν fam.tame.1 tube (a:=a) O I Q := by
  obtain ⟨ν,curv,tube⟩ := fam.tame.2
  have C0 : (0:ℝ) ≤ mollifierSecondDerivativeConstant (m+1) := NNReal.coe_nonneg _
  have den : (0:ℝ) < 1+mollifierSecondDerivativeConstant (m+1) := by linarith
  obtain ⟨O,I,caps,-,-,-,-,-,disks,apart,-,hQ,-,-⟩ := physical_standard_attachment_with_caps F i ν fam.tame.1
    tube ha (quarter ha small) curv fam.sep fam.rims (c:=1/256) (by norm_num) (by norm_num)
    spin count (ρ:=a/262144/(1+mollifierSecondDerivativeConstant (m+1))) (by positivity)
    (by rw [div_mul_cancel₀ _ den.ne'])
  obtain ⟨Q,collar,strips,atlas,sheet⟩ := hQ (by norm_num)
  rw [collarDepth_eq ha] at collar strips
  rw [tameRadius_eq ha] at strips atlas
  have smallρ : a/262144/(1+mollifierSecondDerivativeConstant (m+1)) ≤ a/8/2/16384 := by
    apply (div_le_iff₀ den).2
    nlinarith [mul_nonneg ha.le C0]
  have physical := rounded_material_in_support F i ha _ caps ν fam.tame.1 tube (quarter ha small)
    (by norm_num : (0:ℝ)<1/256) (by norm_num) Q
  exact ⟨ν,tube,O,I,Q,⟨_,_,smallρ,caps⟩,seam_neighborhood_in_input F i ha _ caps,
    physical.1,physical.2,curv,disks,apart,collar,strips,atlas,sheet⟩

/-- **The bridge of Theorem 9.16 from the manuscript inputs at small ratio.**
For a sphere in `Δ_m(s)` and `0 < a ≤ ratio * s`, with any countable set of
spin positions, there are the outward normal, the outer and inner disks of
the two annuli, and the glued material quotient of the tube with the two
annuli, such that

* the outer faces avoid the spins, the disks are tame at `a/512` and
  `a/524288`, the inner disks have an `a/8` buffer, and the two `a/4`
  buffered outer disks are `s/2` apart;
* the quotient has an injective material collar of depth `a/819200`, smooth
  normal strips, and a tame marked atlas at radius `a/2048000`;
* it has the buffered retained sheet used by both readouts. -/
theorem bridge (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1)) {s a : ℝ} (fam : Family F i s)
    (ha : 0 < a) (small : a ≤ ratio (m+1) * s) (spin : Set (Ambient (m+1)))
    (count : spin.Countable) :
    ∃ (ν : F.toImmersedRegion.UnitNormal)
      (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
      (O I : Bool → SmoothDiskEmbedding (m+1))
      (Q : MaterialCollar.Overlap (roundedTubeBody F i ν fam.tame.1 tube (a/8) (1/256))
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν fam.tame.1 tube j (a/8))
        (⋃ j,faceWindow F i ν fam.tame.1 tube j (a/8))
        (⋃ j,{z | reentrantTrench F (F.outwardNormal ν fam.tame.1 tube)
            (F.outwardNormal_normalTube_injOn ν fam.tame.1 tube) (F.boundaryMap '' rim i j)
            (a/8) (1/256) z ≤ 0} ∩ faceWindow F i ν fam.tame.1 tube j (a/8)) (a/8/1024)),
      F.toImmersedRegion.CurvatureBound ν s ∧
      (∀ j, Disjoint (frontier (O j).image) spin ∧ (O j).IsTameBoundary (a/512) ∧
        (I j).IsTameBoundary (a/524288) ∧ thickening (a/8) (I j).image ⊆ (O j).image) ∧
      (∀ x∈thickening (a/4) (O false).image, ∀ y∈thickening (a/4) (O true).image,
        s/2 < dist x y) ∧
      HasMaterialCollar Q (a/819200) ∧
      MaterialCollar.HasSmoothNormalStrips Q (a/819200) (a/2048000) ∧
      MaterialCollar.HasTameMarkedAtlas (O:=O) (I:=I) Q (a/2048000) ∧
      HasBufferedRetainedSheet F i ν fam.tame.1 tube (a:=a) O I Q := by
  obtain ⟨ν,tube,O,I,Q,-,-,-,-,rest⟩ := bridge_with_cap_placement F i fam ha small spin count
  exact ⟨ν,tube,O,I,Q,rest⟩

/-- The statement of the `B`, `C` readout on the selected sheet of the glued
host. `Y` is the compact host, `old` its part outside the two outer disks,
and `V` the domain of the retained section. The readout disk is `X`. Every
state of the information convex set of the glued source has the reference
marginal on the selected occurrences of every subset of `X.image`. -/
def SelectedReadout {d : ℕ} [NeZero d] {T S K Wn D₀ : Set (Ambient d)} {r₀ : ℝ}
    (Q : Overlap T S K Wn D₀ r₀) (O : Bool → SmoothDiskEmbedding d) (Γ : Set (Ambient d))
    (a : ℝ) (X : SmoothDiskEmbedding d) (Y : Set (Ambient d))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis) {r R : ℝ}
    (hr : 0 < r) (hsR : r ≤ (MainScales.constants d).macroscopic*R) {U : Set (Ambient d)}
    (hU : Bornology.IsBounded U) : Prop :=
  let old := Y \ ⋃ j,interior (O j).image
  let V := Y \ thickening (a/2) Γ
  ∃ Q' : Overlap T (S ∪ old) K Wn D₀ r₀, IsExteriorGluing Q Q' (⋃ j,frontier (O j).image) ∧
  ∃ f : C(↥V,Q'.Bridge), IsEmbedding f ∧ (∀ x,Q'.phys (f x)=x.val) ∧
    (∀ (x : ↥V) (ht : x.val∈T),f x=Q'.tubePoint ⟨x.val,ht⟩) ∧
    (∀ (x : ↥V),x.val∉T → f x∈range Q'.annulusPoint) ∧
    thickening (2*r) X.image ⊆ V ∧
    ∀ (γ : (physicalSource Q' H).RegionState univ),
      γ∈informationConvexOn (physicalSource Q' H)
        (BallDataOn.ofFiniteState hU (σ.state (H.regionSites U hU))) univ univ Subset.rfl r
        (MainScales.constants_reference_le_data hr hsR) →
      ∀ J : Set (Ambient d), J⊆X.image →
        ∃ (inj : InjOn Q'.phys (f '' (Subtype.val ⁻¹' J)))
          (sub : Q'.phys '' (f '' (Subtype.val ⁻¹' J))⊆U),
          ((physicalSource Q' H).restriction (subset_univ (f '' (Subtype.val ⁻¹' J)))).mapState γ =
            (toSource (physicalSource Q' H) inj hU sub).mapState (σ.state (H.regionSites U hU))

/-- **The `B`, `C` readout at small ratio.** For a sphere in `Δ_m(s)`,
`0 < a ≤ ratio * s`, any bridge quotient with a buffered retained sheet, and
a tame scale `R` with `524288 R ≤ a`, there is a tame disk `X ⊇ B ∪ C` at
radius `R` with the selected readout in every compact host `Y` containing
the open `2a`-neighbourhood of the filled sphere. The reference region `U`
is any bounded set containing the same neighbourhood. -/
theorem selected_readout {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) {s a : ℝ}
    (fam : Family F i s) (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d * s)
    (ν : F.toImmersedRegion.UnitNormal)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    {b c : ℝ} (O I : Bool → SmoothDiskEmbedding d) {D₀ : Set (Ambient d)} {r₀ : ℝ}
    (Q : Overlap (roundedTubeBody F i ν fam.tame.1 tube b c)
      (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν fam.tame.1 tube j b)
      (⋃ j,faceWindow F i ν fam.tame.1 tube j b) D₀ r₀)
    (sheet : HasBufferedRetainedSheet F i ν fam.tame.1 tube (a:=a) O I Q)
    {Y : Set (Ambient d)} (compact : IsCompact Y) (contain : ∀ j,(O j).image⊆Y)
    (hY : thickening (2*a) F.image ⊆ Y) {R r micro : ℝ} (hR : 0 < R) (hRa : 524288*R ≤ a)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis) (hr : 0 < r)
    (hm : 0 < micro) (hmicro : micro ≤ (MainScales.constants d).microscopic*r)
    (hsR : r ≤ (MainScales.constants d).macroscopic*R)
    (admit : MicroRecipe.Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (collar : thickening (2*a) F.image ⊆ U) :
    ∃ X : SmoothDiskEmbedding d, X.IsTameBoundary R ∧ (configuration F i a).B ⊆ X.image ∧
      (configuration F i a).C ⊆ X.image ∧
      SelectedReadout Q O (F.boundaryMap '' band i) a X Y H σ hr hsR hU := by
  obtain ⟨fitR,margin,fitY,fitU⟩ := readout_fit hr hRa
    (MainScales.constants_working_width_lt hr hsR)
  obtain ⟨X,-,tame,hB,hC,read⟩ := offset_readout_marginal F i ν fam.tame.1 tube O I Q sheet
    compact contain (ρ:=2*a) hY (fam.physical dim ha small) (wide small) (h:=a) le_rfl
    (by linarith) (w:=a/4096) (by positivity) le_rfl (κ:=a/4096/1024) (by positivity) le_rfl
    hR fitR fitY margin H σ hr hm hmicro hsR admit hU
    ((thickening_mono fitU _).trans collar)
  exact ⟨X,tame,hB,hC,read⟩

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.Family.physical,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.Family.tubeData,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.collarDepth_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.tameRadius_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.readout_fit,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.bridge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.selected_readout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.bridge
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.selected_readout
