import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotient
import ExtendibilityPaper.SectionNine.BridgeSlitRim

/-! The glued map of two attachments in the seam parametrizations and in the
square-root rim charts.

Away from the two spherical rims the quotient has three kinds of ordinary
parametrization: the middle disk, each end, and over each face the seam
parametrization, which is the middle sheet at nonpositive levels and the end
sheet at positive levels. In these the glued homeomorphism is the middle map,
the end map, and the turn of the face parameter. The first two are
diffeomorphisms of the ambient space which preserve the ball and the third is
a linear isometry.

At a rim the two sheets split. Rim coordinates are a direction `n` along the
rim and a point of the slit of `BridgeSlitRim`: the offset `s` from the rim
within the face coordinates, negative inside the face, and the height on the
middle sheet (left summand) or on the end sheet (right summand). The point of
the attachment with these coordinates is `rimSheet`. The two sheets agree on
the glued ray, so `rimSheet` respects the gluing of the slit.

The glued homeomorphism turns the rim direction and fixes the slit point.
By `BridgeSlitRim.chart_product_naturality` the same holds after the
square-root chart of the slit: in the half-space coordinates of any two rim
parametrizations which are `rimSheet` on a window, the glued homeomorphism is
the turn of the rim direction times the identity of the half-plane. The rim
parametrizations themselves are not constructed here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m
local notation "Half" => BridgeSlitRim.Half
local notation "Slit" => BridgeSlitRim.Slit

/-! ### The ordinary seam parametrization -/

/-- The seam parametrization over face `i`: the middle sheet at nonpositive
levels and the end sheet at positive levels. -/
def Attachment.seamPoint (f h : Bool → RoundBall.Source m → S) (i : Bool) (Fc Hc : E → S)
    (p : P) : Attachment f h :=
  if p.1 ≤ 0 then Attachment.middle f h (innerCollar Fc p)
  else Attachment.tip f h i (outerCollar Hc p)

omit [NeZero m] in
/-- On the closed face the two sheets give the same point. -/
theorem Attachment.seamPoint_face {f h : Bool → RoundBall.Source m → S} {i : Bool}
    {Fc Hc : E → S} (extF : ∀ x : RoundBall.Source m, Fc x.val = f i x)
    (extH : ∀ x : RoundBall.Source m, Hc x.val = h i x) {x : E} (hx : x ∈ closedBall (0:E) 1) :
    Attachment.seamPoint f h i Fc Hc (0,x) = Attachment.tip f h i (outerCollar Hc (0,x)) := by
  have e₁ : innerCollar Fc ((0:ℝ),x) = (f i ⟨x,hx⟩).val := by
    change (1+(0:ℝ)) • (Fc x).val = _
    rw [add_zero,one_smul]
    exact congrArg Subtype.val (extF ⟨x,hx⟩)
  have e₂ : outerCollar Hc ((0:ℝ),x) = (h i ⟨x,hx⟩).val := by
    change (1-(0:ℝ)) • (Hc x).val = _
    rw [sub_zero,one_smul]
    exact congrArg Subtype.val (extH ⟨x,hx⟩)
  have le : ((0:ℝ),x).1 ≤ 0 := le_refl _
  unfold Attachment.seamPoint
  simp only [le,↓reduceIte]
  rw [e₁,e₂]
  exact Attachment.middle_face f h i _

omit [NeZero m] in
/-- In the seam parametrizations the glued map is the turn of the face
parameter, on both sides of the face and past its rim. -/
theorem Attachment.seamPoint_turn {f g h k : Bool → RoundBall.Source m → S} {i : Bool}
    {Fc Gc Hc Kc : E → S} {O : E ≃ₗᵢ[ℝ] E} {ε δ : ℝ} {Φ : Attachment f h → Attachment g k}
    (germ : ∀ p : P, p.2 ∈ closedBall (0:E) (1+ε) →
      (-δ ≤ p.1 → p.1 ≤ 0 → Φ (Attachment.middle f h (innerCollar Fc p)) =
        Attachment.middle g k (innerCollar Gc (seamTurn O p))) ∧
      (0 ≤ p.1 → p.1 ≤ δ → Φ (Attachment.tip f h i (outerCollar Hc p)) =
        Attachment.tip g k i (outerCollar Kc (seamTurn O p))))
    {p : P} (hp : p.2 ∈ closedBall (0:E) (1+ε)) (lo : -δ ≤ p.1) (hi : p.1 ≤ δ) :
    Φ (Attachment.seamPoint f h i Fc Hc p) =
      Attachment.seamPoint g k i Gc Kc (seamTurn O p) := by
  unfold Attachment.seamPoint
  by_cases hs : p.1 ≤ 0
  · have hs' : (seamTurn O p).1 ≤ 0 := hs
    simp only [hs,hs',↓reduceIte]
    exact (germ p hp).1 lo hs
  · have hs' : ¬ (seamTurn O p).1 ≤ 0 := hs
    simp only [hs,hs',↓reduceIte]
    exact (germ p hp).2 (le_of_not_ge hs) hi

/-! ### Rim coordinates -/

omit [NeZero m] in
theorem rimTurn_mem (O : E ≃ₗᵢ[ℝ] E) (n : sphere (0:E) 1) : O n.val ∈ sphere (0:E) 1 := by
  rw [mem_sphere_zero_iff_norm,O.norm_map]
  exact mem_sphere_zero_iff_norm.mp n.property

/-- The turn of the rim direction. -/
def rimTurn (O : E ≃ₗᵢ[ℝ] E) : sphere (0:E) 1 ≃ₜ sphere (0:E) 1 where
  toFun n := ⟨O n.val,rimTurn_mem O n⟩
  invFun n := ⟨O.symm n.val,rimTurn_mem O.symm n⟩
  left_inv n := Subtype.ext (O.symm_apply_apply n.val)
  right_inv n := Subtype.ext (O.apply_symm_apply n.val)
  continuous_toFun := (O.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (O.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The point of the attachment over the rim direction `n`, at offset `a.1`
from the rim within the face coordinates and at height `a.2` on the middle
sheet (left) or on the end sheet (right). -/
def rimSheet (f h : Bool → RoundBall.Source m → S) (i : Bool) (Fc Hc : E → S)
    (n : sphere (0:E) 1) : Half ⊕ Half → Attachment f h
  | .inl a => Attachment.middle f h (innerCollar Fc (-a.2.val,(1+a.1) • n.val))
  | .inr a => Attachment.tip f h i (outerCollar Hc (a.2.val,(1+a.1) • n.val))

/-- The offsets and heights at which the rim coordinates are used. -/
def rimWindow (ε δ : ℝ) : Set Half := {a | -1 ≤ a.1 ∧ a.1 ≤ ε ∧ a.2.val ≤ δ}

omit [NeZero m] in
/-- The two sheets agree along the glued ray of the slit. -/
theorem rimSheet_glue {f h : Bool → RoundBall.Source m → S} (i : Bool) {Fc Hc : E → S}
    (extF : ∀ x : RoundBall.Source m, Fc x.val = f i x)
    (extH : ∀ x : RoundBall.Source m, Hc x.val = h i x) (n : sphere (0:E) 1) {s : ℝ}
    (lo : -1 ≤ s) (hi : s ≤ 0) :
    rimSheet f h i Fc Hc n (.inl ((s,⟨0,le_refl (0:ℝ)⟩) : Half)) =
      rimSheet f h i Fc Hc n (.inr ((s,⟨0,le_refl (0:ℝ)⟩) : Half)) := by
  have hx : (1+s) • n.val ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by linarith),
      mem_sphere_zero_iff_norm.mp n.property,mul_one]
    linarith
  have e₁ : innerCollar Fc (-(0:ℝ),(1+s) • n.val) = (f i ⟨_,hx⟩).val := by
    change (1+ -(0:ℝ)) • (Fc ((1+s) • n.val)).val = _
    rw [neg_zero,add_zero,one_smul]
    exact congrArg Subtype.val (extF ⟨_,hx⟩)
  have e₂ : outerCollar Hc ((0:ℝ),(1+s) • n.val) = (h i ⟨_,hx⟩).val := by
    change (1-(0:ℝ)) • (Hc ((1+s) • n.val)).val = _
    rw [sub_zero,one_smul]
    exact congrArg Subtype.val (extH ⟨_,hx⟩)
  change Attachment.middle f h (innerCollar Fc (-(0:ℝ),(1+s) • n.val)) =
    Attachment.tip f h i (outerCollar Hc ((0:ℝ),(1+s) • n.val))
  rw [e₁,e₂]
  exact Attachment.middle_face f h i _

omit [NeZero m] in
/-- In rim coordinates the glued map turns the rim direction and fixes the
slit point, on both sheets. -/
theorem rimSheet_turn {f g h k : Bool → RoundBall.Source m → S} {i : Bool}
    {Fc Gc Hc Kc : E → S} {O : E ≃ₗᵢ[ℝ] E} {ε δ : ℝ} {Φ : Attachment f h → Attachment g k}
    (germ : ∀ p : P, p.2 ∈ closedBall (0:E) (1+ε) →
      (-δ ≤ p.1 → p.1 ≤ 0 → Φ (Attachment.middle f h (innerCollar Fc p)) =
        Attachment.middle g k (innerCollar Gc (seamTurn O p))) ∧
      (0 ≤ p.1 → p.1 ≤ δ → Φ (Attachment.tip f h i (outerCollar Hc p)) =
        Attachment.tip g k i (outerCollar Kc (seamTurn O p))))
    (n : sphere (0:E) 1) {w : Half ⊕ Half} (hw : Sum.elim id id w ∈ rimWindow ε δ) :
    Φ (rimSheet f h i Fc Hc n w) = rimSheet g k i Gc Kc (rimTurn O n) w := by
  have label (a : Half) (ha : a ∈ rimWindow ε δ) :
      (1+a.1) • n.val ∈ closedBall (0:E) (1+ε) := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by linarith [ha.1]),
      mem_sphere_zero_iff_norm.mp n.property,mul_one]
    linarith [ha.2.1]
  have turn (t : ℝ) (a : Half) :
      seamTurn O (t,(1+a.1) • n.val) = (t,(1+a.1) • (rimTurn O n).val) :=
    Prod.ext rfl (map_smul O _ _)
  rcases w with a | a
  · have ha : a ∈ rimWindow ε δ := hw
    have h0 : (0:ℝ) ≤ a.2.val := a.2.property
    have hδ : a.2.val ≤ δ := ha.2.2
    change Φ (Attachment.middle f h (innerCollar Fc (-a.2.val,(1+a.1) • n.val))) =
      Attachment.middle g k (innerCollar Gc (-a.2.val,(1+a.1) • (rimTurn O n).val))
    have lo : -δ ≤ -a.2.val := by linarith
    have hi : -a.2.val ≤ 0 := by linarith
    rw [(germ (-a.2.val,(1+a.1) • n.val) (label a ha)).1 lo hi,turn]
  · have ha : a ∈ rimWindow ε δ := hw
    have h0 : (0:ℝ) ≤ a.2.val := a.2.property
    have hδ : a.2.val ≤ δ := ha.2.2
    change Φ (Attachment.tip f h i (outerCollar Hc (a.2.val,(1+a.1) • n.val))) =
      Attachment.tip g k i (outerCollar Kc (a.2.val,(1+a.1) • (rimTurn O n).val))
    rw [(germ (a.2.val,(1+a.1) • n.val) (label a ha)).2 h0 hδ,turn]

/-! ### The square-root rim chart -/

/-- A map which turns the tangential coordinate of two parametrizations by
the slit does the same in the square-root charts of the slit. -/
theorem slit_rim_naturality {T T' X Y : Type*} [TopologicalSpace T] [TopologicalSpace T']
    (τ : T ≃ₜ T') {Φ : X → Y} {ρ : T × Slit → X} {ρ' : T' × Slit → Y} {W : Set (T × Slit)}
    (conj : ∀ q ∈ W, Φ (ρ q) = ρ' ((τ.prodCongr (Homeomorph.refl Slit)) q))
    (y : T × Half) (hy : ((Homeomorph.refl T).prodCongr BridgeSlitRim.chart).symm y ∈ W) :
    Φ (ρ (((Homeomorph.refl T).prodCongr BridgeSlitRim.chart).symm y)) =
      ρ' (((Homeomorph.refl T').prodCongr BridgeSlitRim.chart).symm
        ((τ.prodCongr (Homeomorph.refl Half)) y)) := by
  rw [conj _ hy]
  have nat := BridgeSlitRim.chart_product_naturality τ
    (((Homeomorph.refl T).prodCongr BridgeSlitRim.chart).symm y)
  rw [Homeomorph.apply_symm_apply] at nat
  rw [←nat,Homeomorph.symm_apply_apply]

omit [NeZero m] in
/-- Rim parametrizations `ρ`, `ρ'` of the source and target attachments which
are `rimSheet` on the window. In their square-root half-space coordinates
`(n,z)` the glued map is `(n,z) ↦ (rimTurn O n,z)`, at every point `z` of the
half-plane which comes from the window, on either sheet and at the rim. -/
theorem glued_map_in_slit_rim_charts {f g h k : Bool → RoundBall.Source m → S} {i : Bool}
    {Fc Gc Hc Kc : E → S} {O : E ≃ₗᵢ[ℝ] E} {ε δ : ℝ} {Φ : Attachment f h → Attachment g k}
    (germ : ∀ p : P, p.2 ∈ closedBall (0:E) (1+ε) →
      (-δ ≤ p.1 → p.1 ≤ 0 → Φ (Attachment.middle f h (innerCollar Fc p)) =
        Attachment.middle g k (innerCollar Gc (seamTurn O p))) ∧
      (0 ≤ p.1 → p.1 ≤ δ → Φ (Attachment.tip f h i (outerCollar Hc p)) =
        Attachment.tip g k i (outerCollar Kc (seamTurn O p))))
    {ρ : sphere (0:E) 1 × Slit → Attachment f h} {ρ' : sphere (0:E) 1 × Slit → Attachment g k}
    (hρ : ∀ n w, Sum.elim id id w ∈ rimWindow ε δ →
      ρ (n,Quot.mk _ w) = rimSheet f h i Fc Hc n w)
    (hρ' : ∀ n w, Sum.elim id id w ∈ rimWindow ε δ →
      ρ' (n,Quot.mk _ w) = rimSheet g k i Gc Kc n w)
    (n : sphere (0:E) 1) {w : Half ⊕ Half} (hw : Sum.elim id id w ∈ rimWindow ε δ) :
    Φ (ρ (((Homeomorph.refl (sphere (0:E) 1)).prodCongr BridgeSlitRim.chart).symm
        (n,BridgeSlitRim.chart (Quot.mk _ w)))) =
      ρ' (((Homeomorph.refl (sphere (0:E) 1)).prodCongr BridgeSlitRim.chart).symm
        (rimTurn O n,BridgeSlitRim.chart (Quot.mk _ w))) := by
  let W : Set (sphere (0:E) 1 × Slit) :=
    {q | ∃ w : Half ⊕ Half, Sum.elim id id w ∈ rimWindow ε δ ∧ q.2 = Quot.mk _ w}
  have conj : ∀ q ∈ W, Φ (ρ q) = ρ' (((rimTurn O).prodCongr (Homeomorph.refl Slit)) q) := by
    rintro ⟨n',q₂⟩ ⟨w',hw',e⟩
    change q₂ = Quot.mk _ w' at e
    subst e
    change Φ (ρ (n',Quot.mk _ w')) = ρ' (rimTurn O n',Quot.mk _ w')
    rw [hρ n' w' hw',hρ' _ w' hw']
    exact rimSheet_turn germ n' hw'
  have hy : ((Homeomorph.refl (sphere (0:E) 1)).prodCongr BridgeSlitRim.chart).symm
      (n,BridgeSlitRim.chart (Quot.mk _ w)) ∈ W :=
    ⟨w,hw,BridgeSlitRim.chart.symm_apply_apply _⟩
  exact slit_rim_naturality (rimTurn O) conj _ hy

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Attachment.seamPoint_face,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Attachment.seamPoint_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimSheet_glue,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimSheet_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.slit_rim_naturality,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.glued_map_in_slit_rim_charts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.glued_map_in_slit_rim_charts
