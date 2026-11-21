import ExtendibilityPaper.SectionNine.HairpinSeedGeometryShoulderMarks
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryOuterRadius

/-! The marked material finger covers an exact unbroken physical cylinder,
and its positive working and embedded-completion scales both precede length. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {L : ℝ}

private theorem mem_image_inj {X Y : Type*} {f : X→Y} (hf : Function.Injective f) {S : Set X} {x:X} :
    f x∈f '' S ↔ x∈S := by
  constructor
  · rintro ⟨u,hu,h⟩; exact hf h ▸ hu
  · exact fun h => ⟨x,h,rfl⟩

theorem coreDisk_cylinder (x : Hairpin.Ambient d) (hl : -10≤x 0) (hr : x 0≤1) :
    x∈(coreDisk d).image ↔ ‖transverse d x‖≤1/8 := by
  let q := (4:ℝ) • (x+(21/2:ℝ) • axis d)
  have hq : q 0=4*(x 0+21/2) := by simp [q,axis]; ring
  have ht : transverse d q=(4:ℝ) • transverse d x := by
    simp [q,transverse,plane,axis,smul_add,add_smul,smul_sub,smul_smul]
  let e := ambientSimilarity (-(21/2:ℝ) • axis d) (1/4:ℝ) (by norm_num) (LinearIsometryEquiv.refl ℝ _)
  have he : e q=x := by
    change -(21/2:ℝ) • axis d+(1/4:ℝ) • ((4:ℝ) • (x+(21/2:ℝ) • axis d))=x
    rw [smul_smul]; norm_num
  have hB : x∈(coreDisk d).image ↔ q∈(finger d (by norm_num : 0≤(46:ℝ))).image := by
    change x∈((finger d _).postcompose e).image ↔ _
    rw [SmoothDiskEmbedding.postcompose_image,←he,mem_image_inj (f:=fun t => e t) e.injective]
  rw [hB,finger_cylinder _ q (by rw [hq]; linarith) (by rw [hq]; linarith),ht,norm_smul]
  norm_num; constructor <;> intro h <;> linarith

theorem core_cylinder (hL : 0≤L) (x : Hairpin.Ambient d) (hl : -10≤x 0) (hr : x 0≤L+1) :
    x∈(core d hL).image ↔ ‖transverse d x‖≤1/8 := by
  let y := (stretch d hL).symm x
  have he : stretch d hL y=x := (stretch d hL).apply_symm_apply x
  have hx : x 0=y 0+HairpinSeedGeometry.shift L (y 0) := by rw [←stretch_axial hL y,he]
  have hy : -10≤y 0 ∧ y 0≤1 := by
    constructor
    · apply (axial_strict hL).le_iff_le.mp
      rw [shift_neg (by norm_num : (-10:ℝ)≤ -1/4),add_zero,←hx]; exact hl
    · apply (axial_strict hL).le_iff_le.mp
      rw [shift_pos (by norm_num : 1/4≤(1:ℝ)),←hx]; linarith
  change x∈((coreDisk d).postcompose (stretch d hL)).image ↔ _
  rw [SmoothDiskEmbedding.postcompose_image,←he,mem_image_inj (f:=fun t => stretch d hL t) (stretch d hL).injective,
    coreDisk_cylinder _ hy.1 hy.2,stretch_transverse]

theorem core_straight (ν : (coreDisk d).toImmersedRegion.UnitNormal) : StraightNeck (coreDisk d).toImmersedRegion ν := by
  let cyl : Set (Hairpin.Ambient d) := {p | ‖transverse d p‖≤1/8}
  have hl (p : Hairpin.Ambient d) (hp : |p 0|<1/2) : p∈frontier (coreDisk d).image ↔ p∈frontier cyl := by
    have hcon : Continuous (fun z : Hairpin.Ambient d => |z 0|) := by fun_prop
    have hloc : ∀ᶠ z in 𝓝 p,z∈(coreDisk d).image ↔ z∈cyl := by
      filter_upwards [hcon.continuousAt.eventually_lt_const hp] with z hz
      exact coreDisk_cylinder z (by linarith [(abs_lt.mp hz).1]) (by linarith [(abs_lt.mp hz).2])
    simp only [frontier_eq_closure_inter_closure,mem_inter_iff,mem_closure_iff_frequently]
    exact and_congr (frequently_congr hloc) (frequently_congr (hloc.mono fun _ h => not_congr h))
  intro n hn
  apply normal_axial_zero (coreDisk d) ν n
  let p := (coreDisk d).boundaryMap n
  have hp : |p 0|<1/2 := hn
  have hf : p∈frontier cyl := (hl p hp).mp ((coreDisk d).boundaryMap_range_eq_frontier ▸ mem_range_self n)
  have hcon : Continuous (fun t : ℝ => |(p+t • axis d) 0|) := by fun_prop
  have ht : ∀ᶠ t:ℝ in 𝓝 0, |(p+t • axis d) 0|<1/2 := hcon.continuousAt.eventually_lt_const (by simpa using hp)
  filter_upwards [ht] with t h
  rw [(coreDisk d).boundaryMap_range_eq_frontier]
  apply (hl _ h).mpr
  let e := Homeomorph.addRight (t • axis d)
  have he : e ⁻¹' cyl=cyl := by
    ext z
    change ‖transverse d (z+t • axis d)‖≤1/8 ↔ ‖transverse d z‖≤1/8
    simp [transverse,axis,plane,add_smul]
  change p∈e ⁻¹' frontier cyl
  rw [e.preimage_frontier,he]; exact hf

theorem exists_core_track (d : ℕ) :
    ∃ R : ℝ, 0<R ∧ ∃ ε : ℝ,0<ε ∧ ε<R ∧ ∀ ell (he : 0≤ell),
      ∃ q : unitInterval→Point (RoundBall.boundary (d+2)) R, Continuous q ∧
        (∀ t,(q t).f=(core d (mul_nonneg he (Real.smoothTransition.nonneg t.val))).toImmersedRegion) ∧
        ∀ t a, 0≤a → a≤ε → Function.Injective ((q t).completedMap a) :=
  exists_uniform_disk_track (coreDisk d) core_straight

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.core_cylinder,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_core_track] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
