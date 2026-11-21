import ExtendibilityPaper.SectionNine.MergingPhysicalOuterLabels
import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar

/-! The whole inner half-collar belongs to the annulus sheet, even above
points with a second occurrence on the tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedHalfSpaceAtlas TameParameterSpace GeometricCollar
variable {d : ℕ} [NeZero d] {T S K Wn D : Set (Ambient d)} {r κ : ℝ}
    (Q : Overlap T S K Wn D r)

omit [NeZero d] in
private theorem connected_annulus {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (γ : Z → Q.Bridge) (cont : Continuous γ) (avoid : ∀ z,Q.phys (γ z)∉K)
    (z₀ : Z) (start : γ z₀∈range Q.annulusPoint) (z : Z) : γ z∈range Q.annulusPoint := by
  let := Q.compactSpace_tube
  let := Q.compactSpace_annulusPiece
  have ca := (isCompact_range Q.continuous_annulusPoint).isClosed.preimage cont
  have ct := (isCompact_range Q.continuous_tubePoint).isClosed.preimage cont
  have excl (w) (ha : γ w∈range Q.annulusPoint) (ht : γ w∈range Q.tubePoint) : False := by
    obtain ⟨x,hx⟩ := ht
    obtain ⟨y,hy⟩ := ha
    have same := Q.tubePoint_eq_annulusPoint_iff.mp (hx.trans hy.symm)
    exact avoid w (hx ▸ same.2)
  have complement : (γ ⁻¹' range Q.annulusPoint)ᶜ=γ ⁻¹' range Q.tubePoint := by
    ext w
    exact ⟨fun ha => (Q.bridge_cover _).resolve_right ha, fun ht ha => excl w ha ht⟩
  have cl : IsClopen (γ ⁻¹' range Q.annulusPoint) :=
    ⟨ca,isClosed_compl_iff.mp (complement ▸ ct)⟩
  change z∈γ ⁻¹' range Q.annulusPoint
  rw [cl.eq_univ ⟨z₀,start⟩]
  exact mem_univ z

/-- A marked face outside the attachment window has its entire working
half-collar on the original annular sheet. -/
theorem halfCollar_on_annulus (A : AtlasData Q.phys) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ (tame : A.immersedRegion.IsTame κ),
    let p := Point.ofTame A.immersedRegion rfl tame
    ∀ (ends : Set A.Boundary), (∀ n∈ends,n.val∈range Q.annulusPoint) →
      (∀ n∈ends,Q.phys n.val∉Wn) → κ/2≤2*r → halfCollar p ends ⊆ range Q.annulusPoint := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  intro tame p ends onSheet away fit x hx
  obtain ⟨⟨n,v⟩,⟨foot,depth⟩,rfl⟩ := hx
  let t := ImmersedRegion.collarParameter (n,v)
  have hn : 0≤t := ImmersedRegion.collarParameter_nonneg _
  have ht : t<κ/2 := depth
  have hκ := p.positive
  let γ (s : Icc (0:ℝ) t) := p.inwardStrip t (n,s)
  have htκ : t<κ := ht.trans (half_lt_self hκ)
  have co : Continuous γ := (p.continuous_inwardStrip htκ).comp (continuous_const.prodMk continuous_id)
  have avoid (s : Icc (0:ℝ) t) : Q.phys (γ s)∉K := by
    intro hit
    have pos := p.map_inwardStrip htκ (n,s)
    change Q.phys (γ s)=Q.phys n.val-s.val • p.normal.map n at pos
    have inBall : Q.phys n.val ∈ ball (Q.phys (γ s)) (2*r) := by
      rw [mem_ball,pos,dist_eq_norm,sub_sub_cancel,norm_smul,p.normal.norm_one,mul_one,Real.norm_of_nonneg s.property.1]
      exact (s.property.2.trans_lt ht).trans_le fit
    exact away n foot (Q.buffer _ hit inBall)
  let z₀ : Icc (0:ℝ) t := ⟨0,le_rfl,hn⟩
  have base : γ z₀=n.val := p.inwardStrip_zero hn n
  let : PreconnectedSpace (Icc (0:ℝ) t) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have endpt := connected_annulus Q γ co avoid z₀ (base ▸ onSheet n foot) ⟨t,hn,le_rfl⟩
  change p.collar.chart (n,WorkingCollar.inwardHalf t)∈range Q.annulusPoint at endpt
  exact (show WorkingCollar.inwardHalf t=v from WorkingCollar.inwardHalf_of_half _) ▸ endpt

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.halfCollar_on_annulus
