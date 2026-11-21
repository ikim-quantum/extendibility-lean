import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTracks
import ExtendibilityPaper.SectionNine.HairpinPhysicalRegisters

/-! The physical weak links and elongated channel outputs lie on the actual
two terminal material fingers, with unique arm labels even where the full
host has more than one sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Geometry.MicroRecipe Hairpin FiniteSystem GeometricCircuitRecovery MovingAnnuli
variable {d : ℕ} {W r R : ℝ} {m k : ℕ}

private theorem center_estimates (hW : 0<W) (hk : k≤m) :
    centerAt W m k≤ -(3/2)*W ∧ -centerAt W m k+W/2≤((m:ℝ)+2)*W := by
  have hc : (k:ℝ)≤m := by exact_mod_cast hk
  unfold centerAt firstCenter
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc hW.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hW.le]

private theorem pair_on_arm {S : Set (Hairpin.Ambient d)} (hW : 0<W)
    (hk : k≤m) (hS : ∀ p∈S, -W/2≤p 0 ∧ p 0≤ -centerAt W m k ∧ ‖transverse d p‖≤W/2)
    {z : Hairpin.Ambient d} (hz : z∈place d (centerAt W m k) (pair d r S)) :
    ∃ i, -z∈(physicalArm d r hW (show 0≤((m:ℝ)+2)*W by positivity) i 1).image := by
  obtain ⟨v,hv,rfl⟩ := hz
  have hshift (i : Bool) (y : ℝ) (hy : ordinate r i= -y) (p : Hairpin.Ambient d) (hp : p∈S) :
      -(plane d (centerAt W m k) 0 + (plane d 0 y+p)) ∈
        (physicalArm d r hW (show 0≤((m:ℝ)+2)*W by positivity) i 1).image := by
    obtain ⟨hs,hc,ht⟩ := hS p hp
    let z := -(plane d (centerAt W m k) 0 + (plane d 0 y+p))
    have hx : z 0= -(centerAt W m k+p 0) := by simp [z]
    apply physical_terminal_contains (x:=z)
    · rw [hx]; linarith
    · rw [hx]; linarith [(center_estimates hW hk).2]
    · have he : z-plane d (z 0) (ordinate r i)= -(transverse d p) := by
        rw [hx,hy]; unfold transverse z
        simp [plane,add_smul,neg_smul]; abel
      simpa [he] using ht
  rcases hv with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact ⟨true,hshift true r rfl p hp⟩
  · exact ⟨false,hshift false (-r) (by simp [ordinate]) p hp⟩

/-- A site in the physical chain output or its chosen weak link occurs on
one of the two capped terminal arms in the reflected shortening chart. -/
theorem site_on_terminal_arm (H : AmbientSpinSystem (Hairpin.Ambient d)) (hW : 0<W) (hk : k≤m)
    {s : H.Site} (hs : s∈outputSites H W r m k ∨ s∈linkSites H W r m k) :
    ∃ i, -H.position s ∈ (physicalArm d r hW (show 0≤((m:ℝ)+2)*W by positivity) i 1).image := by
  have hb (p : Hairpin.Ambient d) (hp : p∈block d W) :
      -W/2≤p 0 ∧ p 0≤ -centerAt W m k ∧ ‖transverse d p‖≤W/2 :=
    ⟨hp.1.le,by linarith [hp.2.1,(center_estimates hW hk).1],hp.2.2⟩
  rcases hs with h | h
  · obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp h
    rcases hp with h | h
    · exact pair_on_arm hW hk (S:=armStrip d W (remaining W m k))
        (fun u hu => ⟨by linarith [hu.1],hu.2.1,hu.2.2.1⟩) ⟨p,h,he⟩
    · exact pair_on_arm hW hk (S:=back d W) (fun u hu => hb u hu.1) ⟨p,h,he⟩
  · obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp h
    exact pair_on_arm hW hk hb ⟨p,hp,he⟩

/-- Each of the actual chain site labels has a unique terminal arm label.
Its fixed occurrence in the terminal immersed host carries that same site. -/
theorem unique_terminal_site_label (H : AmbientSpinSystem (Hairpin.Ambient d)) (hW : 0<W)
    (F : Tracks d r hW (show 0≤((m:ℝ)+2)*W by positivity) R) (hsep : 9*W<r) (hk : k≤m)
    {s : H.Site} (hs : s∈outputSites H W r m k ∨ s∈linkSites H W r m k) :
    ∃! x : RoundBall.Source (d+2) ⊕ RoundBall.Source (d+2),
      (F.jointArm 1).f.map x= -H.position s ∧
      (F.jointHost 1).f.map (pairOccurrence (armOccurrence d) (1,x))= -H.position s := by
  obtain ⟨i,y,hy⟩ := site_on_terminal_arm H hW hk hs
  let x := MaterialSum.tag i y
  have hx : (F.jointArm 1).f.map x= -H.position s := by
    change MaterialSum.merge (fun j => (F.arms j 1).f.map) (MaterialSum.tag i y)=_
    rw [MaterialSum.merge_tag,F.arm_eq]
    exact hy
  exact ⟨x,⟨hx,(F.joint_arm_occurrence 1 x).trans hx⟩,
    fun z hz => F.embedded_arms hsep 1 (hz.1.trans hx.symm)⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.site_on_terminal_arm,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.unique_terminal_site_label] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
