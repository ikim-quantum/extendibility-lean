import ExtendibilityPaper.SectionNine.BridgeCapCollarTransition
import ExtendibilityPaper.SectionNine.BridgeCapPhysicalPlacement

/-! A collar already specified on a filled material end defines a
positive-normal transition to the physical handle, on an open neighborhood
of the entire closed attaching face. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)
local notation "S" => RoundBall.Boundary (m+1)

def portCoordinates (s : ℝ) (sq : s^2=1) : P ≃ₘ[ℝ] P where
  toFun p := (s*(1+p.1),p.2)
  invFun p := (s*p.1-1,p.2)
  left_inv p := Prod.ext (by dsimp; nlinarith [congrArg (fun a : ℝ => a*(1+p.1)) sq]) rfl
  right_inv p := Prod.ext (by dsimp; nlinarith [congrArg (fun a : ℝ => a*p.1) sq]) rfl
  contMDiff_toFun := ((contDiff_const.mul (contDiff_const.add contDiff_fst)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd).contMDiff

/-- Place a cap with a prescribed face chart. The resulting model collar
is an open smooth chart whose positive half lies in the cap and whose
zero section agrees with the prescribed labels past the rim. -/
theorem physical_collar_for_prescribed_face [NeZero m] (h : OpenPartialHomeomorph E S)
    (cover : closedBall (0:E) 1 ⊆ h.source)
    (sh : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h h.source) (sih : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h.symm h.target)
    (s : ℝ) (hs : |s|=1) :
    ∃ (A : V ≃ₘ[ℝ] P) (b : OpenPartialHomeomorph P V),
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2=‖z‖^2) ∧
      {0} ×ˢ closedBall (0:E) 1 ⊆ b.source ∧ ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      (∀ x, (0,x)∈b.source → x∈h.source ∧ b (0,x)=(h x).val) ∧
      (∀ p∈b.source, ‖b p‖<1 ↔ 0<p.1) ∧
      ∀ p∈b.source, A (b p)=physicalHandle (s*(1+p.1),p.2) := by
  obtain ⟨A,r,hr,coverR,shape,place⟩ := place_prescribed_cap_at_port h cover sh sih s hs
  obtain ⟨e,_,se,si,eq,ends⟩ := chart_across_filled_caps (m:=m)
  obtain ⟨U,op,face,inside,half⟩ := ends s hs
  have sq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  let J := portCoordinates (m:=m) s sq
  let c := (J.toHomeomorph.toOpenPartialHomeomorph.trans e).trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  let W := (J ⁻¹' U) ∩ {p : P | ‖p.2‖<r}
  have openW : IsOpen W := (op.preimage J.continuous).inter (isOpen_lt continuous_snd.norm continuous_const)
  let b := c.restr W
  have dom : b.source=c.source ∩ W := c.restr_source' _ openW
  have whole {p : P} (hp : J p ∈ U) : p∈c.source := ⟨⟨trivial,inside hp⟩,trivial⟩
  have applied (p : P) : b p=A.symm (e (J p)) := rfl
  have Jzero (x : E) : J (0,x)=(s,x) := by exact Prod.ext (by change s*(1+0)=s; ring) rfl
  refine ⟨A,b,shape,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht; subst t
    have ij : J (0,x)∈U := by rw [Jzero]; exact face ⟨rfl,hx⟩
    exact dom ▸ ⟨whole ij,ij,(mem_closedBall_zero_iff.mp hx).trans_lt hr⟩
  · apply A.symm.contDiff.contDiffOn.comp (se.comp J.contDiff.contDiffOn ?_) (mapsTo_univ _ _)
    intro p hp
    exact inside ((dom ▸ hp).2.1)
  · apply J.symm.contDiff.contDiffOn.comp (si.comp A.contDiff.contDiffOn ?_) (mapsTo_univ _ _)
    intro y hy
    let p := b.symm y
    have hp : p∈b.source := b.map_target hy
    have undo : A y=e (J p) := by
      rw [← b.right_inv hy,applied,A.apply_symm_apply]
    rw [undo]
    exact e.map_source (inside ((dom ▸ hp).2.1))
  · intro x hx
    have bound : x∈closedBall (0:E) r := mem_closedBall_zero_iff.mpr ((dom ▸ hx).2.2.le)
    refine ⟨coverR bound,?_⟩
    rw [applied,eq (inside ((dom ▸ hx).2.1)),Jzero,←place x bound,A.symm_apply_apply]
  · intro p hp
    have sideEq := (half (J p) ((dom ▸ hp).2.1)).2
    have dist := shape (b p)
    rw [applied,A.apply_symm_apply] at dist
    rw [dist] at sideEq
    have slope : s*(J p).1=1+p.1 := by
      change s*(s*(1+p.1))=_
      rw [←mul_assoc,←pow_two,sq,one_mul]
    rw [slope] at sideEq
    have cut := (sq_lt_sq₀ (norm_nonneg (b p)) zero_le_one).symm
    simp only [one_pow] at cut
    exact cut.trans (sideEq.trans (by constructor <;> intro h <;> linarith))
  · intro p hp
    rw [applied,A.apply_symm_apply,eq (inside ((dom ▸ hp).2.1))]
    rfl

/-- For the collar already present in the material cap, the change to
the placed collar fixes the zero section and has positive normal derivative
at every point of the closed face, including its rim. -/
theorem prescribed_collar_transition [NeZero m] (h : OpenPartialHomeomorph E S)
    (cover : closedBall (0:E) 1 ⊆ h.source)
    (sh : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h h.source) (sih : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h.symm h.target)
    (a : OpenPartialHomeomorph P V) (ca : {0} ×ˢ closedBall (0:E) 1 ⊆ a.source)
    (sa : ContDiffOn ℝ ∞ a a.source) (sia : ContDiffOn ℝ ∞ a.symm a.target)
    (a0 : ∀ x, (0,x)∈a.source → x∈h.source → a (0,x)=(h x).val)
    (sideA : ∀ p∈a.source, ‖a p‖<1 ↔ 0<p.1) (s : ℝ) (hs : |s|=1) :
    ∃ (A : V ≃ₘ[ℝ] P) (b : OpenPartialHomeomorph P V),
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2=‖z‖^2) ∧
      {0} ×ˢ closedBall (0:E) 1 ⊆ b.source ∧ ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      (∀ p∈b.source, ‖b p‖<1 ↔ 0<p.1) ∧
      (∀ p∈b.source, A (b p)=physicalHandle (s*(1+p.1),p.2)) ∧
      let C := a.trans b.symm
      ∃ U : Set P, IsOpen U ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ U ∧ U ⊆ C.source ∧ ContDiffOn ℝ ∞ C U ∧
        (∀ x, (0,x)∈U → C (0,x)=(0,x)) ∧ (∀ x∈closedBall (0:E) 1, 0 < ((fderiv ℝ C (0,x)) (1,0)).1) ∧
        ∀ p∈U, b (C p)=a p := by
  obtain ⟨A,b,shape,cb,sb,sib,zero,side,placed⟩ := physical_collar_for_prescribed_face h cover sh sih s hs
  exact ⟨A,b,shape,cb,sb,sib,side,placed,
    oriented_collar_transition a b sa sia sb sib _ ca cb (fun x ha hb =>
      (a0 x ha (zero x hb).1).trans (zero x hb).2.symm) {z | ‖z‖<1} sideA side⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
