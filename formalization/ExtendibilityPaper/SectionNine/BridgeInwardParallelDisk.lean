import ExtendibilityPaper.SectionNine.BridgeInwardBallDistance
import ExtendibilityPaper.SectionNine.ReversePhysicalTrimSource
import ExtendibilityPaper.Geometry.SmoothDiskParallelTameness

/-! A one-sided tame filled disk has actual smooth inner cores at every
depth below its tame radius. The new boundary has a quantitative
two-sided normal strip wholly inside the original disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) {R a : ℝ}
    {ν : F.toImmersedRegion.UnitNormal} (v : F.toImmersedRegion.InnerNormalCollar ν R)
    (ha : 0<a) (small : a<R)

include v ha small in
private theorem deep_disk_iff (x : RoundBall.Source d) :
    x∈selectedDeepOriginal v (univ : Set (RoundBall.Boundary d))ᶜ a ↔
      F.map x∈F.innerCore a := by
  have hR := ha.trans small
  have nonempty : (frontier F.image).Nonempty := F.boundaryMap_range_eq_frontier ▸
    ⟨_,mem_range_self (RoundBall.boundaryBasepoint d)⟩
  have inside : F.map x∈F.image := mem_range_self x
  change (_ ↔ _ ∧ _)
  rw [mem_thickening_iff_infDist_lt nonempty]
  constructor
  · intro deep
    refine ⟨inside,?_⟩
    intro hh
    let t := infDist (F.map x) (frontier F.image)
    have ht : 0≤t := infDist_nonneg
    obtain ⟨z,hz⟩ := inward_nearest_exists F v hR inside
    have src : (z,inwardHalf t)∈v.chart.source := by
      rw [v.source_eq]; change max 0 t<R; rw [max_eq_right ht]; exact hh.trans small
    have form := v.normal_formula (z,inwardHalf t) src
    have eq : v.chart (z,inwardHalf t)=x := F.injective (by
      change F.toImmersedRegion.map (v.chart (z,inwardHalf t))=F.map x
      rw [form]
      simpa only [ImmersedRegion.collarParameter,inwardHalf_coord,max_eq_right ht] using! hz)
    exact deep ⟨(z,inwardHalf t),⟨by simp,by change max 0 t<a; rwa [max_eq_right ht]⟩,eq⟩
  · rintro ⟨_,far⟩ ⟨p,⟨_,hp⟩,rfl⟩
    have h := inward_normal_depth F v hR p.1 (ImmersedRegion.collarParameter_nonneg p) (hp.trans small)
    have phys := v.normal_formula p (by rw [v.source_eq]; exact hp.trans small)
    apply far
    change infDist (F.toImmersedRegion.map (v.chart p)) (frontier F.image)<a
    rw [phys]
    exact h.2.trans_lt hp

include v ha small in
/-- The inner parallel boundary has reach on both sides at every radius
up to the nearer end of the original inward strip. -/
theorem exists_inward_parallel_disk (curv : F.toImmersedRegion.CurvatureBound ν R) :
    ∃ G : SmoothDiskEmbedding d, G.image=F.innerCore a ∧
      (∀ x, G.boundaryMap x=F.boundaryMap x-a • ν.map x) ∧
      G.IsTameBoundary (min a (R-a)) := by
  let w := (R-a)/4
  let b := (R+a+w)/2
  have hw : 0<w := by dsimp [w]; linarith
  have hb : a+w<b := by dsimp [b,w]; linarith
  have hbR : b<R := by dsimp [b,w]; linarith
  obtain ⟨k,sk,ek,dk,im,shift,_⟩ := ReversePhysical.exists_marked_source_trim v univ isClopen_univ ha hw hb hbR
  let G : SmoothDiskEmbedding d := {
    map := ⟨F.map ∘ k,F.map.contMDiff.comp sk⟩
    injective := F.injective.comp ek.injective
    differential_injective x := by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (F.map ∘ k) x)
      rw [mfderiv_comp x (F.map.contMDiff.mdifferentiableAt (by simp)) (sk.mdifferentiableAt (by simp))]
      exact (F.differential_injective _).comp (dk x) }
  have face (x : RoundBall.Boundary d) : G.boundaryMap x=F.boundaryMap x-a • ν.map x := by
    change F.toImmersedRegion.map (k (F.toImmersedRegion.boundary.inclusion x))=_
    rw [←v.boundary_eq x,shift (x,0) trivial (by simpa using hw.le),ImmersedRegion.collarParameter_zero,zero_add]
    rw [v.normal_formula _ (by rw [v.source_eq]; change max 0 a<R; rwa [max_eq_right ha.le])]
    change F.boundaryMap x-max 0 a • ν.map x=_
    rw [max_eq_right ha.le]
  have signed (x : RoundBall.Boundary d) : G.boundaryMap x=F.boundaryMap x+(-a) • ν.map x := by
    simpa only [neg_smul,sub_eq_add_neg] using face x
  refine ⟨G,?_,face,lt_min ha (sub_pos.mpr small),F.parallelBoundaryNormal G ν (-a) signed,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (deep_disk_iff F v ha small (k x)).mp (im ▸ mem_range_self x)
    · intro hy
      obtain ⟨x,rfl⟩ := hy.1
      obtain ⟨z,hz⟩ := im.symm ▸ (deep_disk_iff F v ha small x).mpr hy
      exact ⟨z,congrArg F.map hz⟩
  · apply (F.parallelBoundaryNormal_curvature G ν (-a) signed curv).mono
    simpa only [abs_neg,abs_of_pos ha] using min_le_right a (R-a)
  · rintro ⟨x,t⟩ ⟨_,kt⟩ ⟨y,s⟩ ⟨_,ks⟩ eq
    have depth {z : ℝ} (hz : z∈Ioo (-(min a (R-a))) (min a (R-a))) : a-z∈Ico 0 R := by
      have l := hz.1
      have u := hz.2
      constructor <;> linarith [min_le_left a (R-a),min_le_right a (R-a)]
    have ray (x : RoundBall.Boundary d) (t : ℝ) :
        normalTube G.toImmersedRegion (F.parallelBoundaryNormal G ν (-a) signed) (x,t)=
          F.boundaryMap x-(a-t) • ν.map x := by
      rw [F.parallelBoundaryNormal_tube G ν (-a) signed]
      change F.boundaryMap x+(-a+t) • ν.map x=_
      rw [show -a+t= -(a-t) by ring,neg_smul]
      exact (sub_eq_add_neg _ _).symm
    rw [ray,ray] at eq
    have both := inward_normal_injective F v (x₁:=(x,a-t)) (x₂:=(y,a-s))
      ⟨trivial,depth kt⟩ ⟨trivial,depth ks⟩ eq
    exact Prod.ext (show x=y from congrArg Prod.fst both) (by linarith [show a-t=a-s from congrArg Prod.snd both])

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.exists_inward_parallel_disk
