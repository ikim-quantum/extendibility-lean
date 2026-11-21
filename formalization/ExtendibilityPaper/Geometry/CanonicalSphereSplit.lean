import ExtendibilityPaper.Geometry.CanonicalAmbientSplit
import ExtendibilityPaper.Geometry.RoundBallHemispheres
import ExtendibilityPaper.Geometry.MicroRecipeSphere

/-! The canonical ambient split on the actual sphere types used by the
smooth-disk and graph recipes, with the original last-coordinate hemispheres
and equator preserved exactly. -/

noncomputable section
open Set Metric Topology
namespace ExtendibilityPaper.Geometry.CanonicalAmbientSplit

/-- The canonical split restricted to the literal boundary sphere. -/
def boundaryHomeomorph (d : ℕ) :
    RoundBall.Boundary (d+1) ≃ₜ MicroRecipe.UnitSphere (Ambient d) where
  toFun n := ⟨split d n.val,by simpa only [norm_split,mem_sphere_zero_iff_norm] using n.property⟩
  invFun p := ⟨(split d).symm p.val,by
    simpa only [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map] using p.property⟩
  left_inv n := Subtype.ext ((split d).symm_apply_apply n.val)
  right_inv p := Subtype.ext ((split d).apply_symm_apply p.val)
  continuous_toFun := ((split d).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((split d).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem boundaryHomeomorph_val (d : ℕ) (n : RoundBall.Boundary (d+1)) :
    (boundaryHomeomorph d n).val = split d n.val := rfl

@[simp] theorem boundaryHomeomorph_snd (d : ℕ) (n : RoundBall.Boundary (d+1)) :
    (boundaryHomeomorph d n).val.snd = n.val (Fin.last d) := rfl

/-- The source lower hemisphere is exactly the graph recipe's lower half. -/
theorem boundaryHomeomorph_lower (d : ℕ) :
    boundaryHomeomorph d '' RoundBall.lowerHemisphere (Fin.last d) =
      MicroRecipe.lowerHemisphere (E:=Ambient d) := by
  ext p
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact hn
  · intro hp
    change p.val.snd ≤ 0 at hp
    refine ⟨(boundaryHomeomorph d).symm p,?_,(boundaryHomeomorph d).apply_symm_apply p⟩
    change (split d).symm p.val (Fin.last d) ≤ 0
    simpa only [split_symm_last] using hp

/-- The upper hemisphere uses the same last-coordinate convention. -/
theorem boundaryHomeomorph_upper (d : ℕ) :
    boundaryHomeomorph d '' RoundBall.upperHemisphere (Fin.last d) =
      MicroRecipe.upperHemisphere (E:=Ambient d) := by
  ext p
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact hn
  · intro hp
    change 0 ≤ p.val.snd at hp
    refine ⟨(boundaryHomeomorph d).symm p,?_,(boundaryHomeomorph d).apply_symm_apply p⟩
    change 0 ≤ (split d).symm p.val (Fin.last d)
    simpa only [split_symm_last] using hp

/-- The entire original coordinate equator lies at product height zero. -/
theorem boundaryHomeomorph_equator (d : ℕ) :
    boundaryHomeomorph d '' RoundBall.coordinateEquator (Fin.last d) =
      {p : MicroRecipe.UnitSphere (Ambient d) | p.val.snd = 0} := by
  ext p
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact hn
  · intro hp
    change p.val.snd = 0 at hp
    refine ⟨(boundaryHomeomorph d).symm p,?_,(boundaryHomeomorph d).apply_symm_apply p⟩
    change (split d).symm p.val (Fin.last d) = 0
    simpa only [split_symm_last] using hp

end ExtendibilityPaper.Geometry.CanonicalAmbientSplit

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.boundaryHomeomorph,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.boundaryHomeomorph_val,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.boundaryHomeomorph_snd,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.boundaryHomeomorph_lower,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.boundaryHomeomorph_upper,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.boundaryHomeomorph_equator] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
