import ExtendibilityPaper.SectionNine.ShorteningRecovery
import ExtendibilityPaper.Quantum.DoubledReadoutRecovery

/-! The channel Sₙ on the literal finite source and target spin sites. It
sends the given global marginal to the fixed-tube marginal and preserves
the entire input collar for every density matrix. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.MicroRecipe Hairpin Set Metric FiniteSystem GeometricCircuitRecovery

private theorem join_channel {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)] (g : GlobalState H)
    {D X Z S Y : Finset Ω} (hs : S = D ∪ X) (hy : Y = D ∪ Z) (hx : Disjoint D X) (hz : Disjoint D Z)
    (T : QChannel (Basis H X) (Basis H Z))
    (hT : (T.ancilla (Basis H D)).mapState ((QChannel.reindex (unionSplit hx)).mapState (g.state (D ∪ X))) =
        (QChannel.reindex (unionSplit hz)).mapState (g.state (D ∪ Z))) :
    ∃ Φ : QChannel (Basis H S) (Basis H Y), Φ.mapState (g.state S) = g.state Y ∧
      ∀ ρ, restrictState (show D ⊆ Y from hy ▸ Finset.subset_union_left) (Φ.mapState ρ) =
        restrictState (show D ⊆ S from hs ▸ Finset.subset_union_left) ρ := by
  subst S; subst Y
  let e := unionSplit (H := H) hz
  let f := unionSplit (H := H) hx
  let Φ := (QChannel.reindex e.symm).comp ((T.ancilla (Basis H D)).comp (QChannel.reindex f))
  refine ⟨Φ,?_,?_⟩
  · simp only [Φ,QChannel.mapState_comp]
    rw [show (T.ancilla (Basis H D)).mapState ((QChannel.reindex f).mapState _) = _ from hT]
    exact QState.ext (reindex_inverse_apply e.symm _)
  · intro ρ
    rw [restrictState_union_left hz,restrictState_union_left hx]
    simp only [Φ,QChannel.mapState_comp]
    rw [show (QChannel.reindex e).mapState ((QChannel.reindex e.symm).mapState
      ((T.ancilla _).mapState ((QChannel.reindex f).mapState ρ))) = _ from
        QState.ext (reindex_inverse_apply e _)]
    exact QState.ext (ancilla_traceRight T _)

variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0<R)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))

theorem shortening_channel_of_step (g : GlobalState H.siteBasis) {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hg : MicroExtendible H g micro 1)
    (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (step : UnitShortening d r w p micro) :
    let S := tube d r w p (advance d) (((n:ℝ)+1)*w)
    let Z := finalTube d r w (advance d)
    let D := Z ∩ {x | x 0 ≤ 5*w/4}
    ∃ (hS : Bornology.IsBounded S) (hZ : Bornology.IsBounded Z) (hD : Bornology.IsBounded D)
      (hi : D ⊆ S) (ho : D ⊆ Z) (Φ : QChannel (H.RegionBasis S hS) (H.RegionBasis Z hZ)),
      Φ.mapState (g.state (H.regionSites S hS)) = g.state (H.regionSites Z hZ) ∧
      ∀ ρ, (H.restriction hD hZ ho).mapState (Φ.mapState ρ) = (H.restriction hD hS hi).mapState ρ := by
  let S := tube d r w p (advance d) (((n:ℝ)+1)*w)
  let Y := tube d r w p (advance d) (3*w)
  let Z := finalTube d r w (advance d)
  let D := Z ∩ {x | x 0 ≤ 5*w/4}
  obtain ⟨C,_,hC,hgate,hZY⟩ := fixed_of_unit_shortening hn hp hw step
  have hc := advance_bounds d
  have hp₀ : 0<(p:ℝ) := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hw₀ : 0<w := by linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 3*w ≤ ((n:ℝ)+1)*w := by nlinarith [mul_nonneg hw₀.le (sub_nonneg.mpr hn')]
  have hi : D ⊆ S := fun x h => (front_fixed hw₀ hp₀ hl h.2).mpr h.1
  have ho : D ⊆ Z := inter_subset_left
  have hS : Bornology.IsBounded S := tube_bounded hc.1.le
  have hY : Bornology.IsBounded Y := tube_bounded hc.1.le
  have hZ : Bornology.IsBounded Z := hY.subset hZY
  have hD := hZ.subset ho
  obtain ⟨V,hb,hside,hSfar,hZfar,T,hT⟩ := distal_recovery g hg hS hY hZY hC hgate (by linarith : 5*w/4<2*w)
  let Dₛ := H.regionSites D hD
  have hd : Disjoint Dₛ (H.regionSites V hb) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    have hlo : H.position i 0 ≤ 5*w/4 := ((H.mem_regionSites _ _ _).mp h₁).2
    exact (not_lt_of_ge hlo) (hside _ ((H.mem_regionSites _ _ _).mp h₂))
  have src : H.regionSites S hS = Dₛ ∪ sites (H := H) hb S := by
    ext i
    rw [H.mem_regionSites,Finset.mem_union,GeometricCircuitRecovery.mem_sites]
    change H.position i ∈ S ↔ i ∈ H.regionSites D hD ∨ _
    rw [H.mem_regionSites]
    constructor
    · intro h
      by_cases hl' : H.position i 0 ≤ 5*w/4
      · exact Or.inl ⟨(front_fixed hw₀ hp₀ hl hl').mp h,hl'⟩
      · exact Or.inr ⟨hSfar ⟨h,lt_of_not_ge hl'⟩,h⟩
    · exact fun h => h.elim (fun h => hi h) (fun hz => hz.2)
  have dst : H.regionSites Z hZ = Dₛ ∪ sites (H := H) hb Z := by
    ext i
    rw [H.mem_regionSites,Finset.mem_union,GeometricCircuitRecovery.mem_sites]
    change H.position i ∈ Z ↔ i ∈ H.regionSites D hD ∨ _
    rw [H.mem_regionSites]
    constructor
    · intro h
      by_cases hl' : H.position i 0 ≤ 5*w/4
      · exact Or.inl ⟨h,hl'⟩
      · exact Or.inr ⟨hZfar ⟨h,lt_of_not_ge hl'⟩,h⟩
    · exact fun h => h.elim (fun h => ho h) (fun hz => hz.2)
  refine ⟨hS,hZ,hD,hi,ho,?_⟩
  exact join_channel g src dst (hd.mono_right (sites_subset hb S)) (hd.mono_right (sites_subset hb Z)) T (hT Dₛ hd)

include hR hinj in
theorem shortening_channel (g : GlobalState H.siteBasis) {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hg : MicroExtendible H g micro 1) (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d r w p (advance d) (3*w+w/p))) :
    let S := tube d r w p (advance d) (((n:ℝ)+1)*w)
    let Z := finalTube d r w (advance d)
    let D := Z ∩ {x | x 0 ≤ 5*w/4}
    ∃ (hS : Bornology.IsBounded S) (hZ : Bornology.IsBounded Z) (hD : Bornology.IsBounded D)
      (hi : D ⊆ S) (ho : D ⊆ Z) (Φ : QChannel (H.RegionBasis S hS) (H.RegionBasis Z hZ)),
      Φ.mapState (g.state (H.regionSites S hS)) = g.state (H.regionSites Z hZ) ∧
      ∀ ρ, (H.restriction hD hZ ho).mapState (Φ.mapState ρ) = (H.restriction hD hS hi).mapState ρ := by
  exact shortening_channel_of_step g hn hg hp hw (unit_shortening F ν hR hinj hcurv hreach hp hw hμ hμ' complete)

end ExtendibilityPaper.SectionNine.Retraction
