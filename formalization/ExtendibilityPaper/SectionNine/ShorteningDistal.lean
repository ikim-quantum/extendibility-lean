import ExtendibilityPaper.SectionNine.ShorteningChannel

/-! Identify the input and output supports of the distal circuit independently
of the internal host used by the Section 5 compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.MicroRecipe Hairpin Set FiniteSystem GeometricCircuitRecovery
private theorem change_sites {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)} (g : GlobalState H.siteBasis)
    {K L K' L' I : Finset H.Site} (hk : K=K') (hl : L=L') (hI : Disjoint I K) (hI' : Disjoint I L)
    (T : QChannel (Basis H.siteBasis K) (Basis H.siteBasis L))
    (hT : (T.ancilla (Basis H.siteBasis I)).mapState (jointState g hI) = jointState g hI') :
    ∃ T' : QChannel (Basis H.siteBasis K') (Basis H.siteBasis L'),
      (T'.ancilla (Basis H.siteBasis I)).mapState (jointState g (hk ▸ hI)) = jointState g (hl ▸ hI') := by
  subst K'; subst L'; exact ⟨T,hT⟩

variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0<R)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))

/-- The concrete shrinking-arm circuit sends the joint physical marginal of
the proximal sites and input distal tube to that of the same proximal sites
and output distal tube. Both supports have explicit geometric definitions. -/
theorem shortening_distal_of_step (g : GlobalState H.siteBasis) {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hg : MicroExtendible H g micro 1)
    (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (step : UnitShortening d r w p micro)
    (I : Finset H.Site) (hI : ∀ i∈I, H.position i 0 ≤ 5*w/4) :
    let S := tube d r w p (advance d) (((n:ℝ)+1)*w)
    let Z := finalTube d r w (advance d)
    let far := {x : Hairpin.Ambient d | 5*w/4 < x 0}
    ∃ (hs : Bornology.IsBounded (S∩far)) (hz : Bornology.IsBounded (Z∩far))
      (hi : Disjoint I (H.regionSites (S∩far) hs)) (ho : Disjoint I (H.regionSites (Z∩far) hz))
      (T : QChannel (H.RegionBasis (S∩far) hs) (H.RegionBasis (Z∩far) hz)),
      (T.ancilla (Basis H.siteBasis I)).mapState (jointState g hi) = jointState g ho := by
  let S := tube d r w p (advance d) (((n:ℝ)+1)*w)
  let Y := tube d r w p (advance d) (3*w)
  let Z := finalTube d r w (advance d)
  let far := {x : Hairpin.Ambient d | 5*w/4 < x 0}
  obtain ⟨C,_,hC,hgate,hZY⟩ := fixed_of_unit_shortening hn hp hw step
  have hc := advance_bounds d
  have hp₀ : 0<(p:ℝ) := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hw₀ : 0<w := by linarith
  have hS : Bornology.IsBounded S := tube_bounded hc.1.le
  have hY : Bornology.IsBounded Y := tube_bounded hc.1.le
  have hZ : Bornology.IsBounded Z := hY.subset hZY
  let hs : Bornology.IsBounded (S∩far) := hS.subset inter_subset_left
  let hz : Bornology.IsBounded (Z∩far) := hZ.subset inter_subset_left
  obtain ⟨V,hb,hside,hSfar,hZfar,T,hT⟩ := distal_recovery g hg hS hY hZY hC hgate (by linarith : 5*w/4<2*w)
  have hd : Disjoint I (H.regionSites V hb) := by
    apply Finset.disjoint_left.mpr
    intro i hi hv
    exact (not_lt_of_ge (hI _ hi)) (hside _ ((H.mem_regionSites _ _ _).mp hv))
  have eqsites (A) (ha : Bornology.IsBounded (A∩far)) (hfar : A∩far ⊆ V) :
      sites (H := H) hb A = H.regionSites (A∩far) ha := by
    ext i
    rw [GeometricCircuitRecovery.mem_sites,H.mem_regionSites]
    exact ⟨fun h => ⟨h.2,hside _ h.1⟩,fun h => ⟨hfar h,h.1⟩⟩
  have hk := eqsites S hs hSfar
  have hl := eqsites Z hz hZfar
  have hi := hd.mono_right (sites_subset hb S)
  have ho := hd.mono_right (sites_subset hb Z)
  refine ⟨hs,hz,hk ▸ hi,hl ▸ ho,?_⟩
  exact change_sites g hk hl hi ho T (hT I hd)

include hR hinj in
theorem shortening_distal (g : GlobalState H.siteBasis) {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hg : MicroExtendible H g micro 1) (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d r w p (advance d) (3*w+w/p)))
    (I : Finset H.Site) (hI : ∀ i∈I, H.position i 0 ≤ 5*w/4) :
    let S := tube d r w p (advance d) (((n:ℝ)+1)*w)
    let Z := finalTube d r w (advance d)
    let far := {x : Hairpin.Ambient d | 5*w/4 < x 0}
    ∃ (hs : Bornology.IsBounded (S∩far)) (hz : Bornology.IsBounded (Z∩far))
      (hi : Disjoint I (H.regionSites (S∩far) hs)) (ho : Disjoint I (H.regionSites (Z∩far) hz))
      (T : QChannel (H.RegionBasis (S∩far) hs) (H.RegionBasis (Z∩far) hz)),
      (T.ancilla (Basis H.siteBasis I)).mapState (jointState g hi) = jointState g ho := by
  exact shortening_distal_of_step g hn hg hp hw (unit_shortening F ν hR hinj hcurv hreach hp hw hμ hμ' complete) I hI

include hR hinj in
/-- Compile directly in prescribed physical site coordinates. The two
membership equivalences are tests on positions of spins. -/
theorem shortening_on_sites (g : GlobalState H.siteBasis) {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hg : MicroExtendible H g micro 1) (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d r w p (advance d) (3*w+w/p)))
    {I K L : Finset H.Site} (hi : Disjoint I K) (ho : Disjoint I L)
    (hI : ∀ i∈I, H.position i 0 ≤ 5*w/4)
    (hK : ∀ i, i∈K ↔ H.position i ∈ tube d r w p (advance d) (((n:ℝ)+1)*w) ∧ 5*w/4 < H.position i 0)
    (hL : ∀ i, i∈L ↔ H.position i ∈ finalTube d r w (advance d) ∧ 5*w/4 < H.position i 0) :
    ∃ T : QChannel (Basis H.siteBasis K) (Basis H.siteBasis L),
      (T.ancilla (Basis H.siteBasis I)).mapState (jointState g hi) = jointState g ho := by
  obtain ⟨hs,hz,h₁,h₂,T,hT⟩ := shortening_distal F ν hR hinj g hn hg hcurv hreach hp hw hμ hμ' complete I hI
  have ek : H.regionSites _ hs = K := Finset.ext fun i => (H.mem_regionSites _ _ i).trans (hK i).symm
  have el : H.regionSites _ hz = L := Finset.ext fun i => (H.mem_regionSites _ _ i).trans (hL i).symm
  exact change_sites g ek el h₁ h₂ T hT

end ExtendibilityPaper.SectionNine.Retraction
