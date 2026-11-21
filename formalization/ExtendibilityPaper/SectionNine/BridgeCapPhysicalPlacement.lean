import ExtendibilityPaper.SectionNine.BridgeCapPhysicalChart
import ExtendibilityPaper.SectionNine.BridgeCapPrescribedFace

/-! Place a filled material cap in the physical handle coordinates while
keeping the given labels on the full attaching face. -/
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)
local notation "S" => RoundBall.Boundary (m+1)

private def moveCap (s : ℝ) (sq : s^2=1) : P ≃ₘ[ℝ] P where
  toFun p := (s*(3+p.1),p.2)
  invFun p := (s*p.1-3,p.2)
  left_inv p := Prod.ext (by dsimp; nlinarith [congrArg (fun a : ℝ => a*(3+p.1)) sq]) rfl
  right_inv p := Prod.ext (by dsimp; nlinarith [congrArg (fun a : ℝ => a*p.1) sq]) rfl
  contMDiff_toFun := ((contDiff_const.mul (contDiff_const.add contDiff_fst)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd).contMDiff

private theorem physical_cap_frame (pole : S) (s : ℝ) (hs : |s|=1) :
    ∃ J : V ≃ₘ[ℝ] P, (∀ z, ((J z).1-3*s)^2+‖(J z).2‖^2=‖z‖^2) ∧
      ∀ x : E, J ((chartAt E pole).symm ((2:ℝ) • x)).val=physicalHandle (s,x) := by
  obtain ⟨F,frame⟩ := reference_cap_frame pole
  have sq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  let Q := F.symm.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E)
  let A := Q.toDiffeomorph.trans (moveCap s sq)
  refine ⟨A,?_,?_⟩
  · intro z
    let q := F.symm z
    let v := WithLp.ofLp q
    have hq := WithLp.prod_norm_sq_eq_of_L2 q
    change ‖q‖^2=‖v.1‖^2+‖v.2‖^2 at hq
    rw [Real.norm_eq_abs,sq_abs] at hq
    have nq : ‖q‖ = ‖z‖ := F.symm.norm_map _
    change (s*(3+v.1)-3*s)^2+‖v.2‖^2=_
    rw [show s*(3+v.1)-3*s=s*v.1 by ring,mul_pow,sq,one_mul,←hq,nq]
  · intro x
    change moveCap s sq (WithLp.ofLp (F.symm ((chartAt E pole).symm ((2:ℝ) • x)).val)) = _
    rw [frame,F.symm_apply_apply]
    change (s*(3+(‖x‖^2-1)/(1+‖x‖^2)),(2/(1+‖x‖^2)) • x) = _
    rcases abs_eq (by norm_num : (0:ℝ)≤1) |>.mp hs with rfl|rfl
    · simpa only [one_mul,neg_one_mul] using (physicalHandle_ports x).1.symm
    · simpa only [one_mul,neg_one_mul] using (physicalHandle_ports x).2.symm

/-- The diffeomorphism places the entire given cap into the physical
coordinates and agrees with the handle on an extension of the parametrized
face past its rim. The squared-distance identity determines the image of
every concentric subdisk as well. -/
theorem place_cap_at_physical_port [NeZero m] (f : RoundBall.Source m → S)
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    (s : ℝ) (hs : |s|=1) :
    ∃ (A : V ≃ₘ[ℝ] P) (r : ℝ) (h : E → S), 1 < r ∧
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ h (closedBall 0 r) ∧
      (∀ x : RoundBall.Source m, h x.val = f x) ∧
      (∀ z, ((A z).1-3*s)^2 + ‖(A z).2‖^2 = ‖z‖^2) ∧
      ∀ x ∈ closedBall 0 r, A (h x).val = physicalHandle (s,x) := by
  let pole := RoundBall.boundaryBasepoint (m+1)
  obtain ⟨r,h,B,hr,sh,ext,normB,collar⟩ :=
    match_attaching_neighborhood f smooth inj regular pole
  obtain ⟨J,distJ,ports⟩ := physical_cap_frame pole s hs
  refine ⟨B.trans J,r,h,hr,sh,ext,fun z => (distJ (B z)).trans (congrArg (·^2) (normB z)),?_⟩
  intro x hx
  have atFace := collar x hx (b:=1) (by norm_num)
  rw [one_smul,one_smul] at atFace
  exact (congrArg J atFace).trans (ports x)

/-- Place a pre-existing open chart on the attaching sphere, including its
specified continuation beyond the rim. -/
theorem place_prescribed_cap_at_port [NeZero m] (h : OpenPartialHomeomorph E S)
    (cover : closedBall (0:E) 1 ⊆ h.source)
    (sh : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h h.source) (sih : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h.symm h.target)
    (s : ℝ) (hs : |s|=1) :
    ∃ (A : V ≃ₘ[ℝ] P) (r : ℝ), 1<r ∧ closedBall 0 r ⊆ h.source ∧
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2=‖z‖^2) ∧
      ∀ x ∈ closedBall (0:E) r, A (h x).val=physicalHandle (s,x) := by
  let pole := RoundBall.boundaryBasepoint (m+1)
  obtain ⟨r,B,hr,cov,normB,place⟩ := match_prescribed_face_neighborhood h cover sh sih pole
  obtain ⟨J,distJ,ports⟩ := physical_cap_frame pole s hs
  refine ⟨B.trans J,r,hr,cov,fun z => (distJ (B z)).trans (congrArg (·^2) (normB z)),?_⟩
  intro x hx
  have atFace := place x hx 1 (by norm_num)
  rw [one_smul,one_smul] at atFace
  exact (congrArg J atFace).trans (ports x)

/-- Both given filled ends have compatible coordinates on a positive-width
neighborhood of their closed attaching faces. The handle uses one chart
for both ends. Pulling it back to either filled end preserves the material
labels and identifies the closed and open unit disks with the appropriate
closed and open half-spaces. -/
theorem material_port_collars [NeZero m] (f : Bool → RoundBall.Source m → S)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x)) :
    ∃ e : OpenPartialHomeomorph P P, Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e physicalHandle e.source ∧
      ∀ i : Bool, let s : ℝ := if i then 1 else -1
      ∃ (A : V ≃ₘ[ℝ] P) (w : ℝ), 0 < w ∧
        cthickening w ({s} ×ˢ closedBall (0:E) 1) ⊆ e.source ∧
        (∀ x : RoundBall.Source m, A.symm (e (s,x.val)) = (f i x).val) ∧
        ∀ p ∈ cthickening w ({s} ×ˢ closedBall (0:E) 1),
          (‖A.symm (e p)‖ ≤ 1 ↔ 1 ≤ s*p.1) ∧ (‖A.symm (e p)‖ < 1 ↔ 1 < s*p.1) ∧
          (e p ∈ handleBody m ↔ min (‖p.2‖-1) (1-s*p.1) ≤ 0) := by
  obtain ⟨e,inc,se,si,eq,ends⟩ := chart_at_handle_corner (m:=m)
  refine ⟨e,inc,se,si,eq,?_⟩
  intro i
  let s : ℝ := if i then 1 else -1
  have hs : |s|=1 := by cases i <;> norm_num [s]
  obtain ⟨A,r,h,hr,_,labels,distA,matchFace⟩ :=
    place_cap_at_physical_port (f i) (smooth i) (inj i) (regular i) s hs
  obtain ⟨U,op,face,inside,half⟩ := ends s hs
  have compact : IsCompact ({s} ×ˢ closedBall (0:E) 1) :=
    isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨w,hw,thick⟩ := compact.exists_cthickening_subset_open op face
  refine ⟨A,w,hw,thick.trans inside,?_,?_⟩
  · intro x
    have here : (s,x.val) ∈ e.source := inside (face ⟨rfl,x.property⟩)
    apply A.injective
    change A (A.symm (e (s,x.val))) = A (f i x).val
    rw [A.apply_symm_apply,eq here,←labels x,matchFace _ (closedBall_subset_closedBall hr.le x.property)]
  · intro p hp
    have bound := half p (thick hp)
    have dist := distA (A.symm (e p))
    rw [A.apply_symm_apply] at dist
    rw [dist] at bound
    constructor
    · exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).symm.trans (by simpa only [one_pow] using bound.1)
    · exact ⟨(sq_lt_sq₀ (norm_nonneg _) zero_le_one).symm.trans (by simpa only [one_pow] using bound.2.1),bound.2.2⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
