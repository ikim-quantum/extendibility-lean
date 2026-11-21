import ExtendibilityPaper.SectionEight.GluedAtlasNormal
import ExtendibilityPaper.Geometry.RawFamilyNormalCollarAssembly

/-! The full-radius inward collar and tameness of the glued immersed
region, with the boundary parametrized by the surviving parent faces. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Filter Geometry Geometry.ImmersedRegion Geometry.ImmersedHalfSpaceAtlas
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (hr : 0 < r) (hrR : r < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' hr hrR agree opposite
local notation "D" => (retainedFace j hj ⊕ retainedFace j' hj')
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' hr hrR agree opposite
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' hr hrR agree opposite

private def stripEquiv {Y : Type*} [TopologicalSpace Y] (R : ℝ) :
    ↥(InnerNormalCollar.normalLiftSource (N := Y) R) ≃ₜ Y × inwardDepth R where
  toFun p := (p.val.1,⟨p.val.2,p.property⟩)
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def forward (p : D × EuclideanHalfSpace 1) : Glued l k :=
  Sum.elim (fun z : retainedFace j hj => Glued.left l k (u.chart (z.val,p.2)))
    (fun z : retainedFace j' hj' => Glued.right l k (v.chart (z.val,p.2))) p.1

private theorem forward_openEmbedding (hR : 0 < R) :
    IsOpenEmbedding ((InnerNormalCollar.normalLiftSource R).domRestrict (forward u v j j' hj hj')) := by
  let E := (stripEquiv (Y := D) R).trans Homeomorph.sumProdDistrib
  have h : (InnerNormalCollar.normalLiftSource R).domRestrict (forward u v j j' hj hj') =
      retainedGluedCollar u v j j' hj hj' ∘ E := by funext p; rcases p with ⟨⟨a,t⟩,hp⟩; cases a <;> rfl
  rw [h]
  exact (retainedGluedCollar_openEmbedding u v j j' hj hj' hR).comp E.isOpenEmbedding

/-- In a compact immersed region of positive dimension the existence of a
source point forces an actual boundary point. An immersion with empty
boundary would have a nonempty open and compact image in Euclidean space. -/
theorem compact_boundary_point {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace d) X]
    [TopologicalSpace Y] [ChartedSpace (Ambient (d-1)) Y] [CompactSpace X] (q : ImmersedRegion d X Y)
    (x : X) : Nonempty Y := by
  by_contra h
  have hcomp := isCompact_range q.map.contMDiff.continuous
  have hopen : IsOpen (range q.map) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y,rfl⟩
    obtain ⟨s,a,hs,hys,_,hh,_⟩ := q.exists_local_section_of_interior y (fun ⟨z,_⟩ => h ⟨z⟩)
    exact mem_of_superset (hs.mem_nhds hys) (fun w hw => ⟨a w,hh w hw⟩)
  have hu := (show IsClopen (range q.map) from ⟨hcomp.isClosed,hopen⟩).eq_univ ⟨q.map x,x,rfl⟩
  exact noncompact_univ (Ambient d) (hu ▸ hcomp)

/-- The full-radius normal collar. The value `fallback` only totalizes
the inverse of the open partial homeomorphism off its target. -/
def gluedInnerNormalCollar (fallback : Glued l k → D) :
    letI := (A).chartedSpace
    (G₀).InnerNormalCollar ν R := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  letI := retainedFace_compact j hj
  letI := retainedFace_compact j' hj'
  let G := G₀
  let w := ν
  let E := InnerNormalCollar.normalLiftSource (N := D) R
  let e := openPartialHomeomorphOfOpenEmbeddingOn (forward u v j j' hj hj') E
    (InnerNormalCollar.normalLiftSource_isOpen R) (forward_openEmbedding u v j j' hj hj' (hr.trans hrR))
    (fun x => (fallback x,0))
  have hphys (p : D × EuclideanHalfSpace 1) (hp : p ∈ e.source) :
      G.map (e p) = G.boundaryMap p.1 - collarParameter p • w.map p.1 := by
    rcases p with ⟨a,t⟩
    cases a with
    | inl z => exact u.normal_formula _ (by rw [u.source_eq]; exact hp)
    | inr z => exact v.normal_formula _ (by rw [v.source_eq]; exact hp)
  refine {chart := e
          source_eq := rfl
          normal_formula := hphys
          boundary_eq := ?_
          smooth := ?_
          smooth_symm := ?_}
  · have hh := (G.boundaryMap.contMDiff.comp contMDiff_fst).sub
      ((InnerNormalCollar.contMDiff_normalLiftParameters (d := d) (N := D)).snd.smul
        (w.map.contMDiff.comp contMDiff_fst))
    have hh' : ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞ (G.map ∘ e) e.source :=
      hh.contMDiffOn.congr hphys
    intro p hp
    exact (A).contMDiffWithinAt_of_physical (e.continuousOn p hp) (hh' p hp)
  · let J : Glued l k → D × ℝ := fun z => ((e.symm z).1,collarParameter (e.symm z))
    have hJ : ContinuousOn J e.target :=
      (InnerNormalCollar.contMDiff_normalLiftParameters (d:=d) (N:=D)).continuous.comp_continuousOn e.continuousOn_symm
    have hd (z : Glued l k) (hz : z ∈ e.target) : |(J z).2| < R := by
      rw [abs_of_nonneg (collarParameter_nonneg (e.symm z))]
      exact e.map_target hz
    have hm (z : Glued l k) (hz : z ∈ e.target) :
        G.boundaryMap (J z).1 - (J z).2 • w.map (J z).1 = G.map z := by
      have h := hphys (e.symm z) (e.map_target hz)
      rwa [e.right_inv hz,eq_comm] at h
    have hs := WorkingCollar.contMDiffOn_signedNormalTube_lift
      (retainedCurvature u v hc hc' j j' hj hj' hr hrR agree opposite) (hr.trans hrR) hJ hd
      G.map.contMDiff.contMDiffOn hm
    have hfst : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞ (fun z => (e.symm z).1) e.target :=
      fun z hz => (hs z hz).fst
    have hsnd : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ) ∞ (fun z => collarParameter (e.symm z)) e.target :=
      fun z hz => (hs z hz).snd
    have ht : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞ (fun z => (e.symm z).2.val) e.target := by
      apply (WorkingCollar.InwardSmooth.realAxis.contDiff.contMDiff.comp_contMDiffOn hsnd).congr
      intro z _; ext i; simp [Fin.eq_zero i,J,collarParameter]
    have hhalf := (𝓡∂ 1).contMDiffOn_symm.comp ht (fun z _ => ⟨(e.symm z).2,rfl⟩)
    exact hfst.prodMk (hhalf.congr (fun z _ => ((𝓡∂ 1).left_inv ((e.symm z).2)).symm))

  · rintro (z|z)
    · exact congrArg (Glued.left l k) (u.boundary_eq z.val)
    · exact congrArg (Glued.right l k) (v.boundary_eq z.val)

/-- Lemma 8.5 on compact source regions, with the original full tameness
radius. The smooth structure and every part of tameness are constructed. -/
theorem glued_isTame [CompactSpace M] [CompactSpace M'] :
    letI := (A).chartedSpace
    (G₀).IsTame R := by
  letI := (A).chartedSpace
  exact ⟨hr.trans hrR, ν, retainedCurvature u v hc hc' j j' hj hj' hr hrR agree opposite,
    ⟨gluedInnerNormalCollar u v hc hc' j j' hj hj' hr hrR agree opposite
      (fun x => Classical.choice (compact_boundary_point (G₀) x))⟩⟩

end ExtendibilityPaper.SectionEight
