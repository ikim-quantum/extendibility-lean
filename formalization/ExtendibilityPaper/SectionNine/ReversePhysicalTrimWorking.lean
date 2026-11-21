import ExtendibilityPaper.SectionNine.ReversePhysicalTrimParent
import ExtendibilityPaper.SectionNine.ReversePhysicalTrimCompletion
import ExtendibilityPaper.SectionEight.GluedExtensionSources

/-! The actual source embedding and data buffer for the cut parent in
Proposition 9.12 are induced by the original tame bridge. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints SectionEight
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
 (Z : Set N) (hz : IsClopen Z)
 {δ w b a : ℝ} (hδ : 0<δ) (hw : 0<w) (hb : δ+w<b) (hbR : b<R)
 (ha : 0≤a) (haδ : a<δ) (haw : a<w) (H : AmbientSpinSystem (Ambient d))
local notation "Rpos" => (hδ.trans ((lt_add_of_pos_right δ hw).trans (hb.trans hbR)))
local notation "oldP" => (pointOfCollar u hc Rpos)
local notation "old" => (workingSource H oldP a ha (haδ.trans ((lt_add_of_pos_right δ hw).trans (hb.trans hbR))))
private def boundaryCast {B B' : SmoothBoundary d M N} (h : B'=B) (a : ℝ) :
    Completion B' a ≃ₜ Completion B a := by subst B'; exact Homeomorph.refl _

private theorem cast_original {B B' : SmoothBoundary d M N} (h : B'=B) (a : ℝ) (x : M) :
    boundaryCast h a (original B' a x)=original B a x := by subst B'; rfl

private theorem cast_outer {B B' : SmoothBoundary d M N} (h : B'=B) (a : ℝ) (p : N×Icc (-a) 0) :
    boundaryCast h a (outer B' a p)=outer B a p := by subst B'; rfl

private theorem cast_witness {B B' : SmoothBoundary d M N} (h : B'=B) (a r : ℝ) :
    MapsTo (boundaryCast h a) (witnessRegion B' a r) (witnessRegion B a r) := by
  subst B'; exact fun _ hz => hz

include hz hc hδ hw hb hbR ha haδ haw in
theorem exists_trimmed_working_parent :
    ∃ (g : ImmersedRegion d M N) (ν : g.UnitNormal) (v : g.InnerNormalCollar ν w)
      (cv : g.CurvatureBound ν w)
      (e : SourceEmbedding (workingSource H (pointOfCollar v cv hw) a ha haw) old)
      (F : M→M), IsClosedEmbedding e.map ∧ IsClosedEmbedding F ∧
      range F=selectedDeepOriginal u Zᶜ δ ∧
      (∀ x, e.map (original g.boundary a x)=original f.boundary a (F x)) ∧
      (∀ p : N×Icc (-a) 0, p.1∈Z →
        e.map (outer g.boundary a p)=original f.boundary a (u.chart (p.1,inwardHalf (δ+p.2.val)))) ∧
      (∀ p : N×Icc (-a) 0, p.1∉Z → e.map (outer g.boundary a p)=outer f.boundary a p) ∧
      (∀ r, 0<r → MapsTo e.map (witnessRegion g.boundary a r) (witnessRegion f.boundary a r)) ∧
      (∀ U, (oldP).HasDataBuffer U a → (pointOfCollar v cv hw).HasDataBuffer U a) ∧
      (∀x, g.map x=f.map (F x)) ∧ (∀n,ν.map n=normal.map n) ∧
      (∀n∈Z,g.boundaryMap n=f.boundaryMap n-δ • normal.map n) ∧
      (∀n∉Z,g.boundaryMap n=f.boundaryMap n) ∧ (∀p,v.chart p=u.chart p) ∧
      (∀ y, y∉u.chart '' {p | p.1∈Z ∧ ImmersedRegion.collarParameter p≤b} → F y=y) ∧
      (∀ p : N×EuclideanHalfSpace 1, p.1∈Z → ImmersedRegion.collarParameter p≤w →
        F (u.chart p)=u.chart (p.1,inwardHalf (ImmersedRegion.collarParameter p+δ))) := by
  obtain ⟨F,g,ν,v,emb,im,bg,gF,nν,curv,gz,gk,chart,fix,shift⟩ :=
    exists_trimmed_parent u hc Z hz hδ hw hb hbR
  have fb (n : N) (hn : n∈Z) : F (f.boundary.inclusion n)=u.chart (n,inwardHalf δ) := by
    rw [←u.boundary_eq n,shift (n,0) hn (by simpa using hw.le)]
    simp
  have fk (n : N) (hn : n∉Z) : F (f.boundary.inclusion n)=f.boundary.inclusion n := by
    apply fix
    rintro ⟨p,hp,he⟩
    rw [←u.boundary_eq n] at he
    have eq : p=(n,0) := u.chart.injOn (by rw [u.source_eq]; exact hp.2.trans_lt hbR)
      (by rw [u.source_eq]; change (0:ℝ)<R; linarith) he
    apply hn
    rw [←show p.1=n from congrArg Prod.fst eq]
    exact hp.1
  obtain ⟨i,ie,io,iz,ik,iw⟩ := exists_trim_completion_embedding u Z hz ha haδ (show δ<R by linarith) F emb im fb fk
  let cv : g.CurvatureBound ν w := curv.mono (by linarith)
  let c := boundaryCast bg a
  let m := i ∘ c
  have mo (x : M) : m (original g.boundary a x)=original f.boundary a (F x) := by
    dsimp only [m,c,Function.comp_def]; rw [cast_original,io]
  have mz (p : N×Icc (-a) 0) (h : p.1∈Z) : m (outer g.boundary a p)=
      original f.boundary a (u.chart (p.1,inwardHalf (δ+p.2.val))) := by
    dsimp only [m,c,Function.comp_def]; rw [cast_outer,iz p h]
  have mk (p : N×Icc (-a) 0) (h : p.1∉Z) : m (outer g.boundary a p)=outer f.boundary a p := by
    dsimp only [m,c,Function.comp_def]; rw [cast_outer,ik p h]
  let q := pointOfCollar v cv hw
  have phys (x : Completion g.boundary a) : (oldP).completedMap a (m x)=q.completedMap a x := by
    obtain ⟨x,rfl⟩ := cover_surjective g.boundary a x
    cases x with
    | inl x =>
      change (oldP).completedMap a (m (original g.boundary a x))=q.completedMap a (original g.boundary a x)
      rw [mo,Point.completedMap_original,Point.completedMap_original]
      exact (gF x).symm
    | inr p =>
      change (oldP).completedMap a (m (outer g.boundary a p))=q.completedMap a (outer g.boundary a p)
      by_cases h : p.1∈Z
      · rw [mz p h,Point.completedMap_original,Point.completedMap_outer]
        change f.map _=g.boundaryMap p.1-p.2.val • ν.map p.1
        rw [gz p.1 h,nν,u.normal_formula]
        · change f.boundaryMap p.1-max 0 (δ+p.2.val) • normal.map p.1=_
          rw [max_eq_right (by linarith [p.2.property.1]),add_smul]
          abel
        · rw [u.source_eq]
          change max 0 (δ+p.2.val)<R
          rw [max_eq_right (by linarith [p.2.property.1])]
          linarith [p.2.property.2]
      · rw [mk p h,Point.completedMap_outer,Point.completedMap_outer]
        change f.boundaryMap p.1-p.2.val • normal.map p.1=g.boundaryMap p.1-p.2.val • ν.map p.1
        rw [gk p.1 h,nν]
  let e : SourceEmbedding (workingSource H q a ha haw) old :=
    ⟨m,ie.injective.comp c.injective,phys⟩
  refine ⟨g,ν,v,cv,e,F,ie.comp c.isClosedEmbedding,emb,im,mo,mz,mk,
    fun r hr => (iw r hr).comp (cast_witness bg a r),?_,gF,nν,gz,gk,chart,fix,shift⟩
  intro U buffer x
  apply Set.Subset.trans _ (buffer (m x))
  rw [phys]
  exact Metric.ball_subset_ball (by linarith)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_trimmed_working_parent do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
