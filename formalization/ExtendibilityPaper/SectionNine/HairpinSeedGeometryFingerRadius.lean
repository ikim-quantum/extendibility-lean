import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCylinder
import ExtendibilityPaper.SectionNine.RoundShellStraighteningRetraction
import ExtendibilityPaper.Geometry.SmoothDiskInnerNeighborhood
import ExtendibilityPaper.Geometry.RawFamilyNormalCollar
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! A single material radius for both rounded caps and arbitrary lengths of
straight tube, with no hypothesis on a normal or a long finger. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin TameParameterSpace
variable {d : ℕ}

private theorem local_frontier {E : Type*} [TopologicalSpace E] {s t : Set E} {x : E}
    (he : ∀ᶠ z in 𝓝 x,z∈s ↔ z∈t) : x∈frontier s ↔ x∈frontier t := by
  simp only [frontier_eq_closure_inter_closure,mem_inter_iff,mem_closure_iff_frequently]
  exact and_congr (frequently_congr he) (frequently_congr (he.mono fun _ h => not_congr h))

private def cylinder (d : ℕ) : Set (Hairpin.Ambient d) := {x | ‖transverse d x‖≤1/2}

private theorem cylinder_shift (x : Hairpin.Ambient d) (t : ℝ) :
    x+t • axis d ∈ frontier (cylinder d) ↔ x∈frontier (cylinder d) := by
  let e := Homeomorph.addRight (t • axis d)
  have he : e ⁻¹' cylinder d=cylinder d := by
    ext v
    change ‖transverse d (v+t • axis d)‖≤1/2 ↔ ‖transverse d v‖≤1/2
    have eq : transverse d (v+t • axis d)=transverse d v := by
      simp [transverse,axis,plane,add_smul]
    rw [eq]
  change x∈e ⁻¹' frontier (cylinder d) ↔ _
  rw [e.preimage_frontier,he]

private theorem local_short (x : Hairpin.Ambient d) (hx : |x 0|<1/2) :
    x∈frontier (short d).image ↔ x∈frontier (cylinder d) := by
  apply local_frontier
  have hs : Continuous (fun z : Hairpin.Ambient d => |z 0|) := by fun_prop
  filter_upwards [hs.continuousAt.eventually_lt_const hx] with z hz
  exact Retraction.materialCap_section (by norm_num) (by norm_num) (R:=fun _ => (1/2:ℝ))
    contDiff_const (fun _ => by norm_num) z hz.le

/-- A smooth embedded boundary containing the local axial line has a
transverse normal there. The material lift is obtained from its smooth
tubular retraction. -/
theorem normal_axial_zero (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
    (n : RoundBall.Boundary (d+2))
    (h : ∀ᶠ t : ℝ in 𝓝 0,F.boundaryMap n + t • axis d∈range F.boundaryMap) :
    ν.map n 0=0 := by
  obtain ⟨U,π,ho,hi,hπ,hleft⟩ := RoundShellStraightening.exists_smooth_boundary_retraction F
  let p := F.boundaryMap n
  let c := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis d)
  let line : ℝ → Hairpin.Ambient d := fun t => p+c t
  have hzero : line 0=p := by simp [line]
  have hdiff : ContDiff ℝ ∞ line := contDiff_const.add c.contDiff
  have hπp := (hπ _ (hi (mem_range_self n))).contMDiffAt (ho.mem_nhds (hi (mem_range_self n)))
  have hπ0 : MDifferentiableAt (𝓡 (d+2)) (𝓡 ((d+2)-1)) π (line 0) := by
    rw [hzero]; exact hπp.mdifferentiableAt (by simp)
  have hlift : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 ((d+2)-1)) (π ∘ line) 0 :=
    hπ0.comp 0 (hdiff.contMDiff.mdifferentiableAt (by simp))
  have heq : F.boundaryMap ∘ (π ∘ line) =ᶠ[𝓝 0] line := by
    filter_upwards [h] with t ht
    obtain ⟨m,em⟩ := ht
    change F.boundaryMap (π (line t))=line t
    change F.boundaryMap m=line t at em
    rw [←em,hleft]
  have hd := heq.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡 (d+2))
  rw [mfderiv_comp 0 (F.boundaryMap.contMDiff.mdifferentiable (by simp) _) hlift] at hd
  have hz : (π ∘ line) 0=n := by rw [Function.comp_apply,hzero,hleft]
  have hline : mfderiv 𝓘(ℝ,ℝ) (𝓡 (d+2)) line 0 (1:ℝ)=axis d := by
    rw [mfderiv_eq_fderiv]
    have hh := (c.hasFDerivAt (x:=(0:ℝ))).const_add p
    change fderiv ℝ (fun z => p+c z) 0 1=_
    rw [hh.fderiv]; simp [c]
  have hv := congrArg (fun e : ℝ →L[ℝ] Hairpin.Ambient d => e 1) hd
  change F.toImmersedRegion.boundaryDerivative ((π ∘ line) 0)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 ((d+2)-1)) (π ∘ line) 0 (1:ℝ)) = mfderiv 𝓘(ℝ,ℝ) (𝓡 (d+2)) line 0 (1:ℝ) at hv
  have horth := ν.orthogonal ((π ∘ line) 0) (mfderiv 𝓘(ℝ,ℝ) (𝓡 ((d+2)-1)) (π ∘ line) 0 (1:ℝ))
  rw [hv,hline,hz] at horth
  simpa [axis,EuclideanSpace.inner_single_left] using horth

theorem short_straight (ν : (short d).toImmersedRegion.UnitNormal) :
    StraightNeck (short d).toImmersedRegion ν := by
  intro n hn
  apply normal_axial_zero (short d) ν n
  let p := (short d).boundaryMap n
  have h : |p 0|<1/2 := hn
  have hfr : p∈frontier (short d).image := (short d).boundaryMap_range_eq_frontier ▸ mem_range_self n
  have hc := (local_short p h).mp hfr
  have hcon : Continuous (fun t : ℝ => |(p+t • axis d) 0|) := by fun_prop
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, |(p+t • axis d) 0|<1/2 :=
    hcon.continuousAt.eventually_lt_const (by simpa using h)
  filter_upwards [hopen] with t ht
  rw [(short d).boundaryMap_range_eq_frontier]
  exact (local_short _ ht).mpr ((cylinder_shift p t).mpr hc)

/-- The common radius is chosen from the single short capped disk, before
any length is specified. -/
theorem exists_finger_radius (d : ℕ) :
    ∃ R : ℝ, 0<R ∧ ∀ L (hL : 0≤L), (finger d hL).toImmersedRegion.IsTame R := by
  let f := (short d).toImmersedRegion
  let b := RoundBall.collar (d+2) 0 1 zero_lt_one
  obtain ⟨e,he,ν,hc,⟨u⟩⟩ := b.exists_isTame_of_compact_source zero_lt_one f rfl
  let R := min e (1/4:ℝ)
  have hR : 0<R := lt_min he (by norm_num)
  have hn := short_straight ν
  refine ⟨R,hR,fun L hL => ⟨hR,neckNormal f ν hn hL,neck_curvature f ν hn hL (hc.mono (min_le_left _ _)),?_⟩⟩
  exact ⟨neckCollar f ν hn hL (min_le_right _ _) (u.restrictScale (min_le_left _ _))⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.short_straight,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_finger_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

