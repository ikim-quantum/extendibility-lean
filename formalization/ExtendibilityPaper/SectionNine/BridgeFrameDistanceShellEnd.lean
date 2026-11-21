import ExtendibilityPaper.SectionNine.BridgeFrameRadialDepth
import ExtendibilityPaper.SectionNine.BridgeFrameRadialShell
import ExtendibilityPaper.SectionNine.BridgeFrameShaveLevel

/-! Shorten any embedded material endpoint to its literal physical inward
distance shell on the stationary host, with its original filling fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

theorem shorten_to_inward_distance_shell (a : MarkedAnnularEnd f) :
    ∃ (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞) (h₀ : ℝ),
      0<h₀ ∧ ∀ h, 0<h → h<h₀ →
      ∃ (cut : ℝ) (B : ℝ → MarkedAnnularEnd f), cut<1 ∧
        (∀ t, (B t).outer=a.outer) ∧ (∀ z, (B 0).mark z=a.mark (E z)) ∧
        (∀ t z, cut≤z.2.val → (B t).mark z=a.mark (E z)) ∧
        (∀ t, (B t).source⊆a.source) ∧
        Continuous (fun z : ℝ × RoundAnnulus.Source d => (B z.1).mark z.2) ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × RoundAnnulus.Source d => (B z.1).annulus.map z.2) ∧
        (B 1).source=a.source ∩ {x | infDist (f.map x) (frontier a.outer.image)≤h} ∧
        range (B 1).annulus.map=a.outer.image ∩ {y | infDist y (frontier a.outer.image)≤h} := by
  obtain ⟨e,A,E,Aout,Asrc,mark,fill,phys⟩ := radial_coordinates_of_material_end a
  obtain ⟨P,w,sm,hw,hw₁,wall,pos,distEq⟩ := radial_depth_coordinates a.outer e fill
  obtain ⟨b,hb,cap⟩ := capture_radial_shell a.outer e fill hw hw₁
  obtain ⟨g,hg,sh⟩ := shorten_to_one_sided_level_in_source A P isOpen_univ (subset_univ _) hw hw₁.le
    sm.continuous.continuousOn sm.contDiffOn wall (fun n s hs => pos n s ⟨hs.1.le,hs.2.le⟩)
  refine ⟨E,min b g,lt_min hb hg,fun h hh small => ?_⟩
  obtain ⟨cut,B,hc,Bout,start,fix,sub,ct,occ,sB⟩ := sh h hh (lt_min_iff.mp small).2
  have spec (z : RoundAnnulus.Source d) (hz : 1-z.2.val≤w) :
      P (z.1.val,1-z.2.val)=infDist (A.annulus.map z) (frontier a.outer.image) := by
    rw [phys]
    exact distEq z.1 _ ⟨sub_nonneg.mpr z.2.property.2,hz⟩
  have physical (y : Ambient d) : y∈range (B 1).annulus.map ↔
      y∈a.outer.image ∧ infDist y (frontier a.outer.image)≤h := by
    constructor
    · rintro ⟨z,rfl⟩
      have hit : (B 1).mark z ∈ range (B 1).mark := mem_range_self _
      rw [occ] at hit
      obtain ⟨v,⟨lo,dep⟩,eq⟩ := hit
      have eq' : A.annulus.map v=(B 1).annulus.map z := (A.physical v).symm.trans
        ((congrArg f.map eq).trans ((B 1).physical z))
      exact ⟨Aout ▸ A.contained ⟨v,eq'⟩,eq' ▸ (spec v lo) ▸ dep⟩
    · rintro ⟨yf,yd⟩
      obtain ⟨z,zw,zy⟩ := cap y yf (yd.trans_lt (lt_min_iff.mp small).1)
      have zy' := (phys z).trans zy
      have hit : A.mark z ∈ range (B 1).mark := occ ▸ ⟨z,⟨zw,by rw [spec z zw,zy']; exact yd⟩,rfl⟩
      obtain ⟨v,hv⟩ := hit
      exact ⟨v,((B 1).physical v).symm.trans ((congrArg f.map hv).trans ((A.physical z).trans zy'))⟩
  refine ⟨cut,B,hc,fun t => (Bout t).trans Aout,fun z => (start z).trans (mark z),
    fun t z hz => (fix t z hz).trans (mark z),fun t => Asrc ▸ sub t,ct,sB,?_,Set.ext physical⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨Asrc ▸ sub 1 (mem_range_self z),?_⟩
    change infDist (f.map ((B 1).mark z)) (frontier a.outer.image)≤h
    rw [(B 1).physical]
    exact ((physical _).mp (mem_range_self z)).2
  · rintro ⟨os,dep⟩
    have oA : x∈A.source := Asrc.symm ▸ os
    obtain ⟨z,rfl⟩ := oA
    have inside : f.map (A.mark z)∈a.outer.image := A.physical z ▸ Aout ▸ A.contained (mem_range_self z)
    obtain ⟨v,hv⟩ := (physical _).mpr ⟨inside,dep⟩
    obtain ⟨u,hu⟩ := sub 1 (mem_range_self v)
    have eu : A.annulus.map u=A.annulus.map z := (A.physical u).symm.trans ((congrArg f.map hu).trans (((B 1).physical v).trans (hv.trans (A.physical z))))
    exact ⟨v,hu.symm.trans (congrArg A.mark (A.embedded eu))⟩
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.shorten_to_inward_distance_shell
