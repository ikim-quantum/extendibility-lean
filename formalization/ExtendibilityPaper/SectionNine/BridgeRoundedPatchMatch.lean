import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramNeighborhood
import ExtendibilityPaper.SectionNine.BridgeAttachmentHoleMatch

/-! The same three changes of coordinates match the punctures and the open
attaching charts. Within these charts any common rounding profile in the
radial and face-normal variables is carried onto the target profile. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- A subset of the radial collar specified by its two normal coordinates. -/
def profilePatch (f : E → S) (P : Set (ℝ × ℝ)) : Set V :=
  {z | ∃ r x, (r, ‖x‖) ∈ P ∧ z = r • (f x).val}

private theorem image_profilePatch {f g : E → S} (A : V ≃ₘ[ℝ] V) (O : E ≃ₗᵢ[ℝ] E)
    {s t : ℝ} (agree : ∀ x ∈ closedBall (0:E) s, ∀ r, t ≤ r →
      A (r • (f x).val) = r • (g (O x)).val)
    (P : Set (ℝ × ℝ)) (small : ∀ p ∈ P, t ≤ p.1 ∧ p.2 ≤ s) :
    A '' profilePatch f P = profilePatch g P := by
  ext z
  constructor
  · rintro ⟨_,⟨r,x,h,rfl⟩,rfl⟩
    obtain ⟨hr,hx⟩ := small _ h
    exact ⟨r,O x,by simpa only [O.norm_map] using h,agree _ (mem_closedBall_zero_iff.mpr hx) _ hr⟩
  · rintro ⟨r,y,h,rfl⟩
    obtain ⟨hr,hy⟩ := small _ h
    have hn := O.symm.norm_map y
    refine ⟨_,⟨r,O.symm y,by simpa only [hn] using h,rfl⟩,?_⟩
    simpa only [O.apply_symm_apply] using
      agree _ (mem_closedBall_zero_iff.mpr (hn.trans_le hy)) _ hr

/-- Choose all three maps before the rounding profile. Each map matches its
open face coordinates, and every profile within that common neighborhood,
while the end maps retain the two labeled holes and their boundary spheres. -/
theorem match_punctures_and_roundings
    (f g h k : Bool → E → S)
    (chart : ∀ u ∈ [f,g,h,k], ∀ i, ∃ U, OpenFaceChartOn (u i) U)
    (apartf : Disjoint (f false '' closedBall (0:E) 1) (f true '' closedBall (0:E) 1))
    (apartg : Disjoint (g false '' closedBall (0:E) 1) (g true '' closedBall (0:E) 1))
    (F G : Bool → SmoothDiskEmbedding (m+1))
    (insideF : ∀ i, (F i).image ⊆ ball 0 1) (insideG : ∀ i, (G i).image ⊆ ball 0 1) :
    ∃ (A : V ≃ₘ[ℝ] V) (C : Bool → V ≃ₘ[ℝ] V) (O : Bool → E ≃ₗᵢ[ℝ] E) (ε t : ℝ),
      0 < ε ∧ 0 < t ∧ t < 1 ∧
      (∀ i, C i '' (closedBall 0 1 \ interior (F i).image) = closedBall 0 1 \ interior (G i).image ∧
        C i '' frontier (F i).image = frontier (G i).image) ∧
      (∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r, t ≤ r →
        A (r • (f i x).val) = r • (g i (O i x)).val ∧
        C i (r • (h i x).val) = r • (k i (O i x)).val) ∧
      ∀ i P, (∀ p ∈ P, t ≤ p.1 ∧ p.2 ≤ 1+ε) →
        A '' profilePatch (f i) P = profilePatch (g i) P ∧
        C i '' profilePatch (h i) P = profilePatch (k i) P := by
  obtain ⟨ε,A,B,O,hε,_,normB,_,_,_,place⟩ := match_open_attachment_diagrams f g h k chart apartf apartg
  choose C u _ small eq _ annulus label using fun i =>
    match_interior_hole (F i) (G i) (insideF i) (insideG i) (B i) (normB i)
  let t := max (3/4 : ℝ) (max (u false) (u true))
  have pos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) (le_max_left ..)
  have fit (i : Bool) : u i ≤ t := by
    cases i
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have agree (i : Bool) (x : E) (hx : x ∈ closedBall (0:E) (1+ε)) (r : ℝ) (hr : t ≤ r) :=
    place i x hx r ((le_max_left ..).trans hr)
  have endEq (i : Bool) (x : E) (hx : x ∈ closedBall (0:E) (1+ε)) (r : ℝ) (hr : t ≤ r) :
      C i (r • (h i x).val) = r • (k i (O i x)).val := by
    refine (eq i _ ?_).trans (agree i x hx r hr).2
    rw [norm_smul,Real.norm_of_nonneg (pos.le.trans hr),mem_sphere_zero_iff_norm.mp (h i x).property,mul_one]
    exact (fit i).trans hr
  refine ⟨A,C,O,ε,t,hε,pos,max_lt (by norm_num) (max_lt (small false) (small true)),
    fun i => ⟨annulus i,label i⟩,fun i x hx r hr => ⟨(agree i x hx r hr).1,endEq i x hx r hr⟩,?_⟩
  intro i P sub
  exact ⟨image_profilePatch A (O i) (fun x hx r hr => (agree i x hx r hr).1) P sub,
    image_profilePatch (C i) (O i) (endEq i) P sub⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_punctures_and_roundings do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
