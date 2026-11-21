import ExtendibilityPaper.SectionTen.GlobalGroundFromWindows
import ExtendibilityPaper.SectionTen.StandardConfigurationRecovery
import ExtendibilityPaper.SectionTen.InteractionRangeInfimum

/-! The radial forms of Lemmas 10.4 and 10.5 with their full exteriors.
All ground-state existence hypotheses concern finite windows. -/
noncomputable section
universe u
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionTen
open Set Metric FiniteSystem Geometry
variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

private theorem exterior_sdiff_eq {Ω : Type*} [DecidableEq Ω] {W I : Finset Ω} (h : I ⊆ W) :
    exterior W (W \ I) = (↑I : Set Ω)ᶜ := by
  ext x
  change (x ∈ W → x ∈ W \ I) ↔ x ∉ I
  exact ⟨fun hx hi => (Finset.mem_sdiff.mp (hx (h hi))).2 hi,
    fun hx hw => Finset.mem_sdiff.mpr ⟨hw,hx⟩⟩

private theorem region_test_congr {Ω : Type u} [DecidableEq Ω]
    {H : Ω → Type u} [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
    {κ : Type*} (K : LocalHamiltonian H κ)
    {A B A' B' : Set Ω} (hA : A=A') (hB : B=B') (h : A ⊆ B) (h' : A' ⊆ B') :
    RegionLTQO K h ↔ RegionLTQO K h' := by subst A'; subst B'; rfl

/-- Given the interior and exterior LTQO tests of Lemma 10.4 on a bounded
base region, the spherical test holds. Conversely Lemma 10.5 upgrades the
far exterior test to the full exterior test. The complements here are
taken in the entire site set of the spin system. -/
theorem radial_complementary_LTQO {T : Set (Ambient (n+1))} (hT : Bornology.IsBounded T)
    (nonempty : T.Nonempty) {ℓ L : ℝ} (hℓ : 0 < ℓ) (margin : 2*ℓ < L)
    (localGround : ∀ W : Finset S.Site, ∃ ρ : QState (Basis S.siteBasis W), K.ZeroEnergy ρ)
    (hfinite : (K.expansionRadii S.position).Nonempty)
    (hrange : sInf (K.expansionRadii S.position) ≤ ℓ) :
    let X := radialSites S T hT
    let A := S.regionSites T hT
    let W := X L
    let O := W \ X (L-ℓ)
    let M := W \ X ℓ
    let C := W \ A
    let inside := radialSites_mono S hT (show L ≤ L+ℓ by linarith)
    let spherical := SphericalLTQO K
      (show O ⊆ M from Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (radialSites_mono S hT (by linarith)))
      (show M ⊆ C from Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (base_subset_radial S hT hℓ))
      (show C ⊆ W from Finset.sdiff_subset) inside
    let exteriorTest := RegionLTQO K (Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr (base_subset_radial S hT hℓ)))
    let farTest := RegionLTQO K (Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith))))
    (K.LTQO inside → exteriorTest → spherical) ∧ (spherical → farTest → exteriorTest) := by
  intro X A W O M C inside spherical exteriorTest farTest
  have aW : A ⊆ W := base_subset_radial S hT (by linarith)
  have mW : X ℓ ⊆ W := radialSites_mono S hT (by linarith)
  have oW : X (L-ℓ) ⊆ W := radialSites_mono S hT (by linarith)
  have eO := exterior_sdiff_eq oW
  have eM := exterior_sdiff_eq mW
  have eC := exterior_sdiff_eq aW
  have om : O ⊆ M := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (radialSites_mono S hT (by linarith))
  have mc : M ⊆ C := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (base_subset_radial S hT hℓ)
  have test : RegionLTQO K (exterior_mono W mc) ↔ exteriorTest :=
    region_test_congr K eM eC _ _
  obtain ⟨ψ,hp,hz⟩ := exists_pure_ground_of_finite_windows K localGround
  constructor
  · intro inner outer
    have hY : ∀ x, x ∉ W → S.position x ∉ Metric.thickening L T := by
      intro x hx near
      exact hx ((S.mem_regionSites _ _ _).mpr near)
    have hinner : ∀ y ∈ C, y ∉ O → S.position y ∈ Metric.thickening (L-ℓ) T := by
      intro y hc ho
      have hy : y ∈ X (L-ℓ) := by
        by_contra out
        exact ho (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hc).1,out⟩)
      exact (S.mem_regionSites _ _ _).mp hy
    exact radial_ltqo_to_spherical_unbounded K S.position nonempty (L := L) (ℓ := ℓ) hrange om mc
      Finset.sdiff_subset inside hY hinner
      (K.infimum_expansionRadii_isLeast S.position hfinite).1.2
      ψ hp hz inner (test.mpr outer)
  · intro hs hf
    apply test.mp
    let V := (↑(X (L-2*ℓ)) : Set S.Site)ᶜ
    have ov : exterior W O ⊆ V := by
      rw [eO]
      exact compl_subset_compl.mpr (Finset.coe_subset.mpr (radialSites_mono S hT (by linarith)))
    have vc : V ⊆ exterior W C := by
      rw [eC]
      exact compl_subset_compl.mpr (Finset.coe_subset.mpr (base_subset_radial S hT (by linarith)))
    exact sphericalLTQO_to_larger_ltqo_unbounded K om mc Finset.sdiff_subset inside ov vc ψ hp hz hs
      ((region_test_congr K eO rfl _ _).mpr hf)

end ExtendibilityPaper.SectionTen
#print axioms ExtendibilityPaper.SectionTen.radial_complementary_LTQO
