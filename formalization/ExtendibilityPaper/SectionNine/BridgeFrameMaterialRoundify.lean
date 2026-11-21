import ExtendibilityPaper.SectionNine.BridgeFrameRoundify
import ExtendibilityPaper.SectionNine.RoundShellStraighteningMaterial

/-! Simultaneously normalize the two original marked material annuli through
tame immersions of the full bridge at one uniform positive radius. The
only supplied disk for each end is the smooth filling of its outer face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (f : ImmersedRegion d M N)

/-- Material marking of a standard annulus and its given smooth outer filling. -/
structure MarkedAnnularEnd where
  annulus : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
  embedded : Function.Injective annulus.map
  mark : C(RoundAnnulus.Source d,M)
  physical : ∀ z, f.map (mark z)=annulus.map z
  outer : SmoothDiskEmbedding d
  contained : range annulus.map⊆outer.image
  outer_face : range outer.boundaryMap=range (fun n => annulus.map (n,1))

namespace MarkedAnnularEnd
variable {f} (e : MarkedAnnularEnd f)

def source : Set M := range e.mark

theorem compact_source : IsCompact e.source := isCompact_range e.mark.continuous

theorem inner_in_outer (n : RoundBall.Boundary d) : e.annulus.map (n,0)∈interior e.outer.image := by
  obtain ⟨G,hface,hG,_⟩ := RoundShellStraightening.exists_material_hole e.annulus e.embedded
    e.outer e.contained e.outer_face
  apply hG (G.boundary_subset_image _)
  rw [hface]
  exact mem_range_self n

end MarkedAnnularEnd

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 (d-1)) ∞ N]

/-- A closed neck attached to the inner faces of the two disjoint material
ends admits a uniform tame path making both occupied shells round. All
intermediate filled outer balls maintain the original pair clearance. -/
theorem tame_roundification (e e' : MarkedAnnularEnd f) {T : Set M} (hT : IsClosed T)
    (hEE : Disjoint e.source e'.source) (cover : ∀ x, x∈e.source ∨ x∈e'.source ∨ x∈T)
    (hjoin : ∀ x∈e.source∩T, ∃ n, x=e.mark (n,0))
    (hjoin' : ∀ x∈e'.source∩T, ∃ n, x=e'.mark (n,0))
    (hdis : Disjoint (interior e.outer.image) (interior e'.outer.image))
    {δ R : ℝ} (hsep : ∀ x∈e.outer.image, ∀ y∈e'.outer.image, δ≤dist x y)
    {n : f.UnitNormal} (collar : f.InnerNormalCollar n R) (hR : 0<R) :
    ∃ (ε : ℝ) (_ : 0<ε) (q : I → TameParameterSpace.Point f.boundary ε)
      (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (c c' : Ambient d) (r r' : ℝ),
      Continuous q ∧ 0<r ∧ 0<r' ∧ (∀ x, (q 0).f.map x=f.map x) ∧
      (∀ t z, (q t).f.map (e.mark z)=H t (e.annulus.map z)) ∧
      (∀ t z, (q t).f.map (e'.mark z)=J t (e'.annulus.map z)) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∈H t '' e.outer.image, ∀ y∈J t '' e'.outer.image, δ≤dist x y) ∧
      H 1 '' e.outer.image=closedBall c r ∧ J 1 '' e'.outer.image=closedBall c' r' ∧
      range (fun z => (q 1).f.map (e.mark z))=closedBall c r \ ball c (r/2) ∧
      range (fun z => (q 1).f.map (e'.mark z))=closedBall c' r' \ ball c' (r'/2) := by
  obtain ⟨G,hG,hGI,hann⟩ := RoundShellStraightening.exists_material_hole e.annulus e.embedded
    e.outer e.contained e.outer_face
  obtain ⟨G',hG',hGI',hann'⟩ := RoundShellStraightening.exists_material_hole e'.annulus e'.embedded
    e'.outer e'.contained e'.outer_face
  obtain ⟨g,H,J,c,c',r,r',hr,hr',hb,hs,h₀,h₁,h₂,hconf,hF,hI,hF',hI'⟩ :=
    simultaneous_cap_roundification f e.outer G e'.outer G' hGI hGI' hdis
      e.compact_source.isClosed e'.compact_source.isClosed hT hEE cover
      (fun x hx => by obtain ⟨n,rfl⟩ := hjoin x hx; rw [e.physical]; exact e.inner_in_outer n)
      (fun x hx => by obtain ⟨n,rfl⟩ := hjoin' x hx; rw [e'.physical]; exact e'.inner_in_outer n)
  obtain ⟨ε,hε,q,hq,hg⟩ := collar.exists_uniform_tame_unitInterval hR g (fun t => (hb t).symm) hs
  have hmark (t : I) (z : RoundAnnulus.Source d) : (q t).f.map (e.mark z)=H t (e.annulus.map z) := by
    rw [hg,h₁ _ _ (mem_range_self z),e.physical]
  have hmark' (t : I) (z : RoundAnnulus.Source d) : (q t).f.map (e'.mark z)=J t (e'.annulus.map z) := by
    rw [hg,h₂ _ _ (mem_range_self z),e'.physical]
  have shell (A : Ambient d ≃ₘ[ℝ] Ambient d) (B D : Set (Ambient d)) (p : Ambient d) (s : ℝ)
      (hs : 0<s) (hB : A '' B=closedBall p s) (hD : A '' D=closedBall p (s/2)) :
      A '' (B\interior D)=closedBall p s \ ball p (s/2) := by
    rw [image_sdiff (f := (A : Ambient d → Ambient d)) A.injective,hB]
    congr 1
    change A.toHomeomorph '' interior D=_
    rw [A.toHomeomorph.image_interior]
    change interior (A '' D)=_
    rw [hD,interior_closedBall _ (half_pos hs).ne']
  refine ⟨ε,hε,q,H,J,c,c',r,r',hq,hr,hr',fun x => ?_,hmark,hmark',?_,hF,hF',?_,?_⟩
  · rw [hg]; exact h₀ x
  · exact fun t _ x hx y hy => hsep x ((hconf t).1 hx) y ((hconf t).2 hy)
  · simp only [hmark]
    change range (H 1 ∘ e.annulus.map)=_
    rw [range_comp,hann,shell _ _ _ _ _ hr hF hI]
  · simp only [hmark']
    change range (J 1 ∘ e'.annulus.map)=_
    rw [range_comp,hann',shell _ _ _ _ _ hr' hF' hI']

end ExtendibilityPaper.SectionNine.BridgeFrame
