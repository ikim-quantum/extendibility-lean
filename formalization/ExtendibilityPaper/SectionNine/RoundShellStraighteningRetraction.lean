import ExtendibilityPaper.Geometry.RawFamilyGlobalNormalEmbedding
import ExtendibilityPaper.Geometry.SmoothDiskNormalFootRegularity
import ExtendibilityPaper.Geometry.RoundBallTame

/-! Every raw smooth disk boundary admits smooth two-sided source coordinates
in an ambient neighborhood. Compactness promotes local normal-coordinate
injectivity to injectivity on a whole strip. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open Geometry
variable {d : ℕ} [NeZero d]

theorem exists_injective_normal_tube (F : SmoothDiskEmbedding d) :
    ∃ (ν : F.toImmersedRegion.UnitNormal) (r : ℝ), 0 < r ∧
      F.toImmersedRegion.CurvatureBound ν r ∧
      InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-r) r) := by
  let u := RoundBall.collar d 0 1 zero_lt_one
  let ν := u.inducedNormal zero_lt_one F.toImmersedRegion rfl
  obtain ⟨κ,hκ,hcurv⟩ := u.exists_inducedNormal_curvatureBound zero_lt_one F.toImmersedRegion rfl
  let T := WorkingCollar.normalTube F.toImmersedRegion ν
  have hcont : Continuous T :=
    (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
      (continuous_snd.smul (ν.map.contMDiff.continuous.comp continuous_fst))
  let Z := (univ : Set (RoundBall.Boundary d)) ×ˢ ({0} : Set ℝ)
  have hZ : IsCompact Z := isCompact_univ.prod isCompact_singleton
  have hi : InjOn T Z := by
    rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ h
    obtain rfl : s = 0 := hs
    obtain rfl : t = 0 := ht
    refine Prod.ext ?_ rfl
    apply F.boundaryMap_injective
    change F.boundaryMap x + (0 : ℝ) • ν.map x = F.boundaryMap y + (0 : ℝ) • ν.map y at h
    simpa using h
  obtain ⟨W,hW,hZW,hWi⟩ := hi.exists_isOpen_superset hZ (fun _ _ => hcont.continuousAt) (by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    obtain ⟨V,hV,hx,hVi⟩ := WorkingCollar.normalTube_injOn_open hcurv hκ x 0 (by simpa using hκ)
    exact ⟨V,hV.mem_nhds hx,hVi⟩)
  obtain ⟨B,V,_,hV,hB,hV₀,hprod⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hW hZW
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV₀ (mem_singleton (0:ℝ))))
  let r := min δ κ
  refine ⟨ν,r,lt_min hδ hκ,hcurv.mono (min_le_right _ _),hWi.mono ?_⟩
  rintro ⟨x,t⟩ ⟨_,ht⟩
  apply hprod
  refine ⟨hB (mem_univ x),hball ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero]
  exact (abs_lt.mpr ht).trans_le (min_le_left _ _)

/-- An actual ambient neighborhood and smooth material foot for an arbitrary
raw embedded disk. No reach bound or two-sided extension is input. -/
theorem exists_smooth_boundary_retraction (F : SmoothDiskEmbedding d) :
    ∃ (U : Set (Ambient d)) (π : Ambient d → RoundBall.Boundary d),
      IsOpen U ∧ range F.boundaryMap ⊆ U ∧ ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ π U ∧
      ∀ n, π (F.boundaryMap n) = n := by
  obtain ⟨ν,r,hr,hc,hi⟩ := exists_injective_normal_tube F
  refine ⟨thickening r (range F.boundaryMap),F.normalSourceFoot ν hi,
    isOpen_thickening,self_subset_thickening hr _,F.contMDiffOn_normalSourceFoot ν hi hc,?_⟩
  intro n
  have h := F.normalSourceFoot_normalTube ν hi n 0 (by simpa using hr)
  change F.normalSourceFoot ν hi (F.boundaryMap n + (0:ℝ) • ν.map n) = n at h
  simpa using h

end ExtendibilityPaper.SectionNine.RoundShellStraightening

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_injective_normal_tube,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_smooth_boundary_retraction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
