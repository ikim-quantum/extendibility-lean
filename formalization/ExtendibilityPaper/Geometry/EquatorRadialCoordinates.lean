import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Open ambient coordinates for a sphere with two normal directions

The second signed normal coordinate is encoded by the radial length
`1+s/R`. This turns a sphere times an open two-dimensional normal disk into
an actual open subset of `H × ℝ`, without introducing a sphere atlas.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.EquatorRadialCoordinates

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def source (R : ℝ) : Set (H × ℝ) :=
  {p | p.1 ≠ 0 ∧ p.2^2+(R*(‖p.1‖-1))^2 < R^2}

def normalDisk (R : ℝ) : Set (H × ℝ × ℝ) :=
  {p | ‖p.1‖=1 ∧ p.2.1^2+p.2.2^2 < R^2}

variable {H}

def decode (R : ℝ) (p : H × ℝ) : H × ℝ × ℝ :=
  (‖p.1‖⁻¹ • p.1,p.2,R*(‖p.1‖-1))

def encode (R : ℝ) (p : H × ℝ × ℝ) : H × ℝ :=
  ((1+p.2.2/R) • p.1,p.2.1)

omit [InnerProductSpace ℝ H] in
theorem isOpen_source (R : ℝ) : IsOpen (source H R) := by
  have hzero : IsOpen {p : H × ℝ | p.1 ≠ 0} :=
    isOpen_ne_fun continuous_fst continuous_const
  exact hzero.inter (isOpen_lt
    (show Continuous (fun p : H × ℝ => p.2^2+(R*(‖p.1‖-1))^2) by fun_prop)
    continuous_const)

theorem decode_mem {R : ℝ} {p : H × ℝ} (hp : p ∈ source H R) :
    decode R p ∈ normalDisk H R := by
  refine ⟨?_,hp.2⟩
  change ‖‖p.1‖⁻¹ • p.1‖=1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp.1)]

omit [InnerProductSpace ℝ H] in
theorem coefficient_pos {R : ℝ} (hR : 0<R) {p : H × ℝ × ℝ}
    (hp : p ∈ normalDisk H R) : 0 < 1+p.2.2/R := by
  have hs : -R<p.2.2 := by
    have h := hp.2
    nlinarith [sq_nonneg p.2.1]
  calc
    0 < (R+p.2.2)/R := div_pos (by linarith) hR
    _ = 1+p.2.2/R := by field_simp

theorem norm_encode_fst {R : ℝ} (hR : 0<R) {p : H × ℝ × ℝ}
    (hp : p ∈ normalDisk H R) : ‖(encode R p).1‖ = 1+p.2.2/R := by
  rw [encode,norm_smul,Real.norm_eq_abs,abs_of_pos (coefficient_pos hR hp),hp.1,mul_one]

theorem encode_mem {R : ℝ} (hR : 0<R) {p : H × ℝ × ℝ}
    (hp : p ∈ normalDisk H R) : encode R p ∈ source H R := by
  refine ⟨?_,?_⟩
  · apply norm_ne_zero_iff.mp
    rw [norm_encode_fst hR hp]
    exact (coefficient_pos hR hp).ne'
  · change p.2.1^2+(R*(‖(encode R p).1‖-1))^2<R^2
    rw [norm_encode_fst hR hp]
    have he : R*(1+p.2.2/R-1)=p.2.2 := by field_simp; ring
    rw [he]
    exact hp.2

theorem encode_decode {R : ℝ} (hR : 0<R) {p : H × ℝ}
    (hp : p ∈ source H R) : encode R (decode R p)=p := by
  apply Prod.ext
  · change (1+R*(‖p.1‖-1)/R) • (‖p.1‖⁻¹ • p.1)=p.1
    have he : 1+R*(‖p.1‖-1)/R = ‖p.1‖ := by field_simp; ring
    rw [he,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp.1),one_smul]
  · rfl

theorem decode_encode {R : ℝ} (hR : 0<R) {p : H × ℝ × ℝ}
    (hp : p ∈ normalDisk H R) : decode R (encode R p)=p := by
  apply Prod.ext
  · change ‖(encode R p).1‖⁻¹ • ((1+p.2.2/R) • p.1)=p.1
    rw [norm_encode_fst hR hp,smul_smul,inv_mul_cancel₀ (coefficient_pos hR hp).ne',one_smul]
  · apply Prod.ext
    · rfl
    · change R*(‖(encode R p).1‖-1)=p.2.2
      rw [norm_encode_fst hR hp]
      field_simp
      ring

theorem contDiffAt_decode (R : ℝ) {p : H × ℝ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (decode R) p := by
  have hnorm : ContDiffAt ℝ ∞ (fun q : H × ℝ => ‖q.1‖) p :=
    contDiffAt_fst.norm ℝ hp
  exact ((hnorm.inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_fst).prodMk
    (contDiffAt_snd.prodMk (contDiffAt_const.mul (hnorm.sub contDiffAt_const)))

theorem contDiff_encode (R : ℝ) : ContDiff ℝ ∞ (encode (H := H) R) := by
  unfold encode
  fun_prop

/-- The explicit radial encoding is a genuine homeomorphism from an open ambient domain. -/
def homeomorph {R : ℝ} (hR : 0<R) : source H R ≃ₜ normalDisk H R where
  toFun p := ⟨decode R p.val,decode_mem p.property⟩
  invFun p := ⟨encode R p.val,encode_mem hR p.property⟩
  left_inv p := Subtype.ext (encode_decode hR p.property)
  right_inv p := Subtype.ext (decode_encode hR p.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    exact (contDiffAt_decode R p.property.1).continuousAt.comp continuous_subtype_val.continuousAt
  continuous_invFun := ((contDiff_encode R).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem homeomorph_apply {R : ℝ} (hR : 0<R) (p : source H R) :
    (homeomorph hR p).val = decode R p.val := rfl

@[simp] theorem homeomorph_symm_apply {R : ℝ} (hR : 0<R) (p : normalDisk H R) :
    ((homeomorph hR).symm p).val = encode R p.val := rfl

end ExtendibilityPaper.Geometry.EquatorRadialCoordinates

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.isOpen_source,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.decode_mem,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.encode_mem,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.encode_decode,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.decode_encode,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.contDiffAt_decode,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.contDiff_encode,
      ``ExtendibilityPaper.Geometry.EquatorRadialCoordinates.homeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
