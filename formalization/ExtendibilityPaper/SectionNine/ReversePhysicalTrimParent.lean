import ExtendibilityPaper.SectionNine.ReversePhysicalTrimSource
import ExtendibilityPaper.Geometry.RoundBallFixedScale
import ExtendibilityPaper.Geometry.NormalOffsetCurvature

/-! Construct the tame parent at a chosen site-free cut depth in an
immersed bridge. The source, its normal labels, and its full inward
collar all come from the given bridge. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
 (Z : Set N) (hz : IsClopen Z)

include hc hz in
theorem exists_trimmed_parent {δ w b : ℝ}
    (hδ : 0<δ) (hw : 0<w) (hb : δ+w<b) (hbR : b<R) :
    ∃ (F : M → M) (g : ImmersedRegion d M N) (ν : g.UnitNormal) (v : g.InnerNormalCollar ν w),
      IsClosedEmbedding F ∧ range F=selectedDeepOriginal u Zᶜ δ ∧
      g.boundary=f.boundary ∧ (∀x, g.map x=f.map (F x)) ∧
      (∀x, ν.map x=normal.map x) ∧ g.CurvatureBound ν (R-δ) ∧
      (∀n∈Z, g.boundaryMap n=f.boundaryMap n-δ • normal.map n) ∧
      (∀n∉Z, g.boundaryMap n=f.boundaryMap n) ∧
      (∀p, v.chart p=u.chart p) ∧
      (∀ y, y∉u.chart '' {p | p.1∈Z ∧ ImmersedRegion.collarParameter p≤b} → F y=y) ∧
      (∀ p : N×EuclideanHalfSpace 1, p.1∈Z → ImmersedRegion.collarParameter p≤w →
        F (u.chart p)=u.chart (p.1,inwardHalf (ImmersedRegion.collarParameter p+δ))) := by
  classical
  obtain ⟨F,sm,emb,der,im,shift,fix⟩ := exists_marked_source_trim u Z hz hδ hw hb hbR
  let g : ImmersedRegion d M N := {
    boundary := f.boundary
    map := ⟨f.map ∘ F,f.map.contMDiff.comp sm⟩
    differential_injective x := by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (f.map ∘ F) x)
      rw [mfderiv_comp x (f.map.contMDiff.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))]
      exact (f.differential_injective _).comp (der x) }
  have unchanged (p : N × EuclideanHalfSpace 1) (hz' : p.1∉Z) (hp : ImmersedRegion.collarParameter p<R) :
      F (u.chart p)=u.chart p := by
    apply fix
    rintro ⟨q,hq,he⟩
    have qp : q=p := u.chart.injOn (by rw [u.source_eq]; exact hq.2.trans_lt hbR)
      (by rw [u.source_eq]; exact hp) he
    exact hz' (qp ▸ hq.1)
  have hδR : δ<R := by linarith
  have bshift (x : N) (hx : x∈Z) : g.boundaryMap x=f.boundaryMap x-δ • normal.map x := by
    change f.map (F (f.boundary.inclusion x))=_
    rw [←u.boundary_eq x,shift (x,0) hx (by simpa using hw.le)]
    rw [ImmersedRegion.collarParameter_zero,zero_add,u.normal_formula]
    · change f.boundaryMap x-(max 0 δ) • normal.map x=_
      rw [max_eq_right hδ.le]
    · rw [u.source_eq]
      change max 0 δ<R
      rwa [max_eq_right hδ.le]
  have bfixed (x : N) (hx : x∉Z) : g.boundaryMap x=f.boundaryMap x := by
    change f.map (F (f.boundary.inclusion x))=_
    rw [←u.boundary_eq x,unchanged (x,0) hx (by simpa using hδ.trans hδR),u.boundary_eq]
    rfl
  have shiftD (x : N) (hx : x∈Z) : g.boundaryDerivative x=f.normalOffsetDerivative normal (-δ) x := by
    have he : g.boundaryMap =ᶠ[𝓝 x] f.normalOffset normal (-δ) := by
      filter_upwards [hz.isOpen.mem_nhds hx] with y hy
      simpa [ImmersedRegion.normalOffset,sub_eq_add_neg] using bshift y hy
    exact he.mfderiv_eq
  have fixedD (x : N) (hx : x∉Z) : g.boundaryDerivative x=f.boundaryDerivative x := by
    have he : g.boundaryMap =ᶠ[𝓝 x] f.boundaryMap := by
      filter_upwards [hz.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact bfixed y hy
    exact he.mfderiv_eq
  let ν : g.UnitNormal := {
    map := normal.map, norm_one := normal.norm_one
    orthogonal x v := by
      by_cases hx : x∈Z
      · rw [shiftD x hx]
        exact f.normalOffset_derivative_orthogonal normal (-δ) x v
      · rw [fixedD x hx]
        exact normal.orthogonal x v }
  have cv : g.CurvatureBound ν (R-δ) := by
    intro x v
    change (R-δ)*‖normal.derivative x v‖≤‖g.boundaryDerivative x v‖
    by_cases hx : x∈Z
    · rw [shiftD x hx]
      simpa [abs_neg,abs_of_pos hδ] using hc.normalOffset_curvature_estimate (-δ) x v
    · rw [fixedD x hx]
      exact (hc.mono (by linarith : R-δ≤R)) x v
  let old := u.restrictScale (show w≤R by linarith)
  let v : g.InnerNormalCollar ν w := {
    chart := old.chart, source_eq := old.source_eq, smooth := old.smooth, smooth_symm := old.smooth_symm
    boundary_eq := old.boundary_eq
    normal_formula p hp := by
      have hdep : ImmersedRegion.collarParameter p<w := by rw [old.source_eq] at hp; exact hp
      have horig : p∈u.chart.source := by rw [u.source_eq]; exact hdep.trans (by linarith)
      change f.map (F (u.chart p))=g.boundaryMap p.1-ImmersedRegion.collarParameter p • normal.map p.1
      by_cases hx : p.1∈Z
      · rw [bshift p.1 hx,shift p hx hdep.le,u.normal_formula]
        · change f.boundaryMap p.1-(max 0 (ImmersedRegion.collarParameter p+δ)) • normal.map p.1=_
          rw [max_eq_right (add_nonneg (ImmersedRegion.collarParameter_nonneg p) hδ.le),add_smul]
          abel
        · rw [u.source_eq]
          change max 0 (ImmersedRegion.collarParameter p+δ)<R
          rw [max_eq_right (add_nonneg (ImmersedRegion.collarParameter_nonneg p) hδ.le)]
          linarith
      · rw [bfixed p.1 hx,unchanged p hx (hdep.trans (by linarith)),u.normal_formula p horig] }
  exact ⟨F,g,ν,v,emb,im,rfl,fun _ => rfl,fun _ => rfl,cv,bshift,bfixed,fun _ => rfl,fix,shift⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_trimmed_parent do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
