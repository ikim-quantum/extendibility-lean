import ExtendibilityPaper.SectionNine.RoundShellStraighteningNested
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-! Reverse the radial coordinate of a physical standard annulus. Its
outer boundary becomes the boundary of the disk to be removed, and its
inner boundary becomes the attaching sphere of the filled material cap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology EuclideanGeometry
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
local notation "V" => Ambient d

private def invRadius : ℝ := Real.sqrt (1/2)
private theorem inv_pos : 0 < invRadius := Real.sqrt_pos.mpr (by norm_num)
omit [NeZero d] in
private theorem smooth_inv : ContDiffOn ℝ ∞ (inversion (0:V) invRadius) ({0}ᶜ : Set V) :=
  contDiffOn_const.inversion contDiffOn_const contDiffOn_id (fun _ h => h)

private def radialInversion : OpenPartialHomeomorph V V where
  toFun := inversion 0 invRadius
  invFun := inversion 0 invRadius
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ hx := fun h => hx ((inversion_eq_center inv_pos.ne').mp h)
  map_target' _ hx := fun h => hx ((inversion_eq_center inv_pos.ne').mp h)
  left_inv' x _ := inversion_inversion _ inv_pos.ne' x
  right_inv' x _ := inversion_inversion _ inv_pos.ne' x
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := smooth_inv.continuousOn
  continuousOn_invFun := smooth_inv.continuousOn

/-- Smooth ambient coordinates on a neighborhood of an arbitrary standard
annulus, with the two spherical labels exchanged. The last equivalence records
which side of the attaching sphere belongs to the cap. -/
theorem reversed_annulus_chart (F G : SmoothDiskEmbedding d) (nested : G.image⊆interior F.image) :
    ∃ e : OpenPartialHomeomorph V V, ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      F.image \ interior G.image ⊆ e.source ∧
      e '' (F.image \ interior G.image)=closedBall 0 1 \ ball 0 (1/2) ∧
      e '' frontier F.image=sphere 0 (1/2) ∧ e '' frontier G.image=sphere 0 1 ∧
      ∀ z∈e.source, (‖e z‖<1 ↔ z∉G.image) := by
  obtain ⟨fam,_,_,outer,inner⟩ := RoundShellStraightening.exists_nested_disk_motion F G nested
  let A := fam 1
  let e := A.toHomeomorph.toOpenPartialHomeomorph.trans (radialInversion (d:=d))
  have dom {z : V} : z∈e.source ↔ A z≠0 := ⟨fun hz => hz.2,fun h => ⟨trivial,h⟩⟩
  have nozero {z : V} (h : z≠0) : z∈e.target := ⟨h,trivial⟩
  have normE (z : V) : ‖e z‖=(1/2)/‖A z‖ := by
    change ‖inversion 0 invRadius (A z)‖=_
    have eq := dist_inversion_center (0:V) (A z) invRadius
    simpa only [dist_zero_right,invRadius,Real.sq_sqrt (show 0≤(1/2:ℝ) by norm_num)] using eq
  have cap (z : V) : z∈F.image ↔ ‖A z‖≤1 := by
    rw [←mem_closedBall_zero_iff,←outer]; exact (A.injective.mem_set_image).symm
  have hole (z : V) : z∈G.image ↔ ‖A z‖≤1/2 := by
    rw [←mem_closedBall_zero_iff,←inner]; exact (A.injective.mem_set_image).symm
  have holeInt (z : V) : z∈interior G.image ↔ ‖A z‖<1/2 := by
    have img := A.toHomeomorph.image_interior G.image
    change A '' interior G.image=interior (A '' G.image) at img
    rw [inner,interior_closedBall _ (by norm_num : (1/2:ℝ)≠0)] at img
    rw [←mem_ball_zero_iff,←img]; exact (A.injective.mem_set_image).symm
  have boundary (K : Set V) {r : ℝ} (hr : 0<r) (imageK : A '' K=closedBall 0 r) (z : V) :
      z∈frontier K ↔ ‖A z‖=r := by
    have img := A.toHomeomorph.image_frontier K
    change A '' frontier K=frontier (A '' K) at img
    rw [imageK,frontier_closedBall _ hr.ne'] at img
    rw [←mem_sphere_zero_iff_norm,←img]; exact (A.injective.mem_set_image).symm
  have nn (z : V) (hz : z∈e.source) : 0<‖A z‖ := norm_pos_iff.mpr (dom.mp hz)
  have shell (z : V) : z∈F.image \ interior G.image ↔ ‖A z‖≤1 ∧ 1/2≤‖A z‖ := by
    rw [mem_sdiff,cap,holeInt,not_lt]
  have reach {z : V} (hz : z∈F.image \ interior G.image) : z∈e.source :=
    dom.mpr (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (shell z |>.mp hz).2)))
  have image_iff (K L : Set V) (source : K⊆e.source) (target : L⊆e.target)
      (test : ∀ z∈e.source, z∈K ↔ e z∈L) : e '' K=L := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact (test z (source hz)).mp hz
    · intro hy
      have et := target hy
      exact ⟨e.symm y,(test _ (e.map_target et)).mpr (by rwa [e.right_inv et]),e.right_inv et⟩
  refine ⟨e,smooth_inv.comp A.contDiff.contDiffOn (fun _ hx => dom.mp hx),
    A.symm.contDiff.contDiffOn.comp smooth_inv (mapsTo_univ _ _)|>.mono (fun _ hx => hx.1),
    fun _ hx => reach hx,?_,?_,?_,?_⟩
  · apply image_iff _ _ (fun _ hx => reach hx)
    · intro y hy; apply nozero; intro eq; subst y; exact hy.2 (mem_ball_self (by norm_num))
    · intro z hz
      rw [shell,mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt,normE,
        div_le_iff₀ (nn z hz),le_div_iff₀ (nn z hz)]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  · apply image_iff
    · intro z hz; apply dom.mpr; apply norm_ne_zero_iff.mp; rw [(boundary _ zero_lt_one outer z).mp hz]; norm_num
    · intro y hy; exact nozero (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hy]; norm_num))
    · intro z hz
      rw [boundary _ zero_lt_one outer,mem_sphere_zero_iff_norm,normE,div_eq_iff (nn z hz).ne']
      constructor <;> intro h <;> linarith
  · apply image_iff
    · intro z hz; apply dom.mpr; apply norm_ne_zero_iff.mp; rw [(boundary _ (by norm_num) inner z).mp hz]; norm_num
    · intro y hy; exact nozero (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hy]; norm_num))
    · intro z hz
      rw [boundary _ (by norm_num) inner,mem_sphere_zero_iff_norm,normE,div_eq_iff (nn z hz).ne']
      constructor <;> intro h <;> linarith
  · intro z hz
    rw [normE,hole,not_le,div_lt_iff₀ (nn z hz),one_mul]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
