import ExtendibilityPaper.Geometry.RoundAnnulus

/-! # Literal collar and deep-region images of the round annulus

These are equalities of physical sets for the actual radial source map.
They include both endpoints of every closed collar and allow an empty deep region.
-/
noncomputable section
open Set

namespace ExtendibilityPaper.Geometry.RoundAnnulus
variable (d : ℕ) [NeZero d]

/-- Closed collar of thickness `k` on the outer boundary. -/
def outerStrip (w k : ℝ) : Set (Source d) := {p | w*p.2.val ≤ k}

/-- Closed collar of thickness `k` on the inner boundary. -/
def innerStrip (w k : ℝ) : Set (Source d) := {p | w*(1-p.2.val) ≤ k}

/-- Points at least `k` from each spherical boundary, in radial depth. -/
def deepRegion (w k : ℝ) : Set (Source d) :=
  {p | k ≤ w*p.2.val ∧ k ≤ w*(1-p.2.val)}

/-- The entire outer collar has precisely the expected closed-shell image. -/
theorem physicalMap_image_outerStrip (center : Ambient d) (L w k : ℝ)
    (hw : 0 < w) (hwL : w < L) (_hk : 0 ≤ k) (hkw : k ≤ w) :
    physicalMap d center L w '' outerStrip d w k = shell d center L k := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    change L-k ≤ dist (physicalMap d center L w p) center ∧
      dist (physicalMap d center L w p) center ≤ L
    rw [dist_physicalMap d center L w hw.le hwL]
    have hb := radius_bounds d L w hw.le p
    exact ⟨by dsimp [outerStrip, radius] at hp ⊢; linarith, hb.2⟩
  · intro hx
    have hxw : x ∈ shell d center L w := ⟨by have := hx.1; linarith, hx.2⟩
    obtain ⟨p,rfl⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hxw
    refine ⟨p,?_,rfl⟩
    have hh := hx.1
    rw [dist_physicalMap d center L w hw.le hwL] at hh
    dsimp [outerStrip, radius] at hh ⊢
    linarith

/-- The inner collar is the closed shell adjacent to the inner spherical boundary. -/
theorem physicalMap_image_innerStrip (center : Ambient d) (L w k : ℝ)
    (hw : 0 < w) (hwL : w < L) (_hk : 0 ≤ k) (hkw : k ≤ w) :
    physicalMap d center L w '' innerStrip d w k =
      {x | L-w ≤ dist x center ∧ dist x center ≤ L-w+k} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [mem_ofPred_eq,dist_physicalMap d center L w hw.le hwL]
    have hb := radius_bounds d L w hw.le p
    exact ⟨hb.1,by dsimp [innerStrip,radius] at hp ⊢; nlinarith⟩
  · intro hx
    have hxw : x ∈ shell d center L w := ⟨hx.1,by have := hx.2; linarith⟩
    obtain ⟨p,rfl⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hxw
    refine ⟨p,?_,rfl⟩
    have hh := hx.2
    rw [dist_physicalMap d center L w hw.le hwL] at hh
    dsimp [innerStrip,radius] at hh ⊢
    nlinarith

/-- Cutting away both open collars gives exactly the closed deeper shell.
No nonemptiness or `2*k ≤ w` assumption is required. -/
theorem physicalMap_image_deepRegion (center : Ambient d) (L w k : ℝ)
    (hw : 0 < w) (hwL : w < L) (hk : 0 ≤ k) :
    physicalMap d center L w '' deepRegion d w k =
      {x | L-w+k ≤ dist x center ∧ dist x center ≤ L-k} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [mem_ofPred_eq,dist_physicalMap d center L w hw.le hwL]
    dsimp [deepRegion,radius] at hp ⊢
    constructor <;> nlinarith [hp.1,hp.2]
  · intro hx
    have hxw : x ∈ shell d center L w :=
      ⟨by have := hx.1; linarith,by have := hx.2; linarith⟩
    obtain ⟨p,rfl⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hxw
    refine ⟨p,?_,rfl⟩
    have hl := hx.1
    have hu := hx.2
    rw [dist_physicalMap d center L w hw.le hwL] at hl hu
    dsimp [deepRegion,radius] at hl hu ⊢
    constructor <;> nlinarith

/-- The outer endpoint is the literal sphere of radius `L`. -/
theorem physicalMap_outer_range (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) :
    range (physicalMap d center L w ∘ outerInclusion d) = Metric.sphere center L := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    rw [Metric.mem_sphere,Function.comp_apply,dist_physicalMap d center L w hw.le hwL]
    simp [radius,outerInclusion]
  · intro hx
    have hd : dist x center = L := hx
    have hxw : x ∈ shell d center L w := ⟨by rw [hd]; linarith,hd.le⟩
    obtain ⟨p,rfl⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hxw
    rw [dist_physicalMap d center L w hw.le hwL] at hd
    have ht : p.2 = 0 := by
      apply Subtype.ext
      dsimp [radius] at hd
      change p.2.val = 0
      nlinarith
    refine ⟨p.1,?_⟩
    apply congrArg (physicalMap d center L w)
    exact Prod.ext rfl ht.symm

/-- The inner endpoint is the literal sphere of radius `L-w`. -/
theorem physicalMap_inner_range (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) :
    range (physicalMap d center L w ∘ innerInclusion d) = Metric.sphere center (L-w) := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    rw [Metric.mem_sphere,Function.comp_apply,dist_physicalMap d center L w hw.le hwL]
    simp [radius,innerInclusion]
  · intro hx
    have hd : dist x center = L-w := hx
    have hxw : x ∈ shell d center L w := ⟨hd.ge,by rw [hd]; linarith⟩
    obtain ⟨p,rfl⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hxw
    rw [dist_physicalMap d center L w hw.le hwL] at hd
    have ht : p.2 = 1 := by
      apply Subtype.ext
      dsimp [radius] at hd
      change p.2.val = 1
      nlinarith
    refine ⟨p.1,?_⟩
    apply congrArg (physicalMap d center L w)
    exact Prod.ext rfl ht.symm

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_image_outerStrip,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_image_innerStrip,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_image_deepRegion,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_outer_range,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_inner_range] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
