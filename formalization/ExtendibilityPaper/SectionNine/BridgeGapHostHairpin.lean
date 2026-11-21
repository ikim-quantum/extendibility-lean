import ExtendibilityPaper.SectionNine.BridgeGapHostFamily
import ExtendibilityPaper.SectionNine.HairpinFixedSmoothJointSector
import ExtendibilityPaper.SectionNine.HairpinScaledModelEnds

/-! The realized planar hairpin bridge with the lobe as a filling.

The fixed smooth hairpin bridge of Theorem 9.11 exists in ambient
dimension two. Its source is the round disk with two round holes, so no
identification of the source is assumed. Its two labeled ends are the
hole circles. Each is mapped onto the boundary of a smooth filled disk
and has an embedded material neighborhood inside that disk, and the two
filled disks are more than `2` apart.

After the placement of the two filled disks and the exponential, one
radius `Q` is a tame radius of the bridge and of both fillings for every
angle `0 < δ ≤ 1/4`. The filling at one label is the lobe. The data are
the labeled faces required by the transport theorem on a round source.
Only the two-sided normal radius of the lobe filling degenerates. It is
at most `2 δ`. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap BridgeFrame TameParameterSpace BridgeSpine Hairpin
  HairpinJoin HairpinSeedGeometry.Shoulder

variable (u v : Geometry.Ambient 2) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r)
  (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem outer_three : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_three
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:Geometry.Ambient 2) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hr small in
/-- The realized hairpin bridge in the plane, on the round source with
two holes. Both labeled hole circles are standard ends and the two filled
disks are more than `2` apart. -/
theorem exists_hairpin_standard_ends :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∃ (R : ℝ) (P : Point (j).boundary R) (G : Bool → SmoothDiskEmbedding 2),
      (∀ i, StandardEnd P.f {x : X | x.val∈sphere (if i then v else u) r} (G i)) ∧
      ∀ x∈(G false).image, ∀ y∈(G true).image, 2<dist x y := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  obtain ⟨S,R,P,faces,inward,-⟩ := exists_fixed_smooth_joint_sector.{0} (d:=0) u v hu hv sep hr small
  exact ⟨R,P,S.outerDisk,fun i => ⟨(faces i).1,inward i⟩,S.normalized_outer_gap⟩

include hu hv sep hr small in
/-- The planar bridge for the one-sided test. The radius `Q`, the label
`i₀` and a smooth immersion `h` of the round source are fixed first, and
every bridge below is `h` followed by an exponential.

At the rate `π` the bridge is still tame at `Q`, and two distinct points
of the labeled circle `i₀` have the same image.

For every angle `0 < δ ≤ 1/4` there are a bridge on the round source that
is tame at `Q`, and two smooth filled disks that are tame at `Q` as
regions, such that both hole circles are standard ends with their face
labels, the filling at `i₀` is the lobe, and every two-sided normal radius
of that filling is at most `2 δ`. -/
theorem exists_hairpin_gap_host :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∃ (Q : ℝ) (i₀ : Bool) (h : X → Geometry.Ambient 2), 0<Q ∧
      (∃ p₀ : Point (j).boundary Q, (∀ x, p₀.f.map x=expMap π (h x)) ∧
        ∃ x∈{x : X | x.val∈sphere (if i₀ then v else u) r},
          ∃ y∈{x : X | x.val∈sphere (if i₀ then v else u) r}, x≠y ∧ p₀.f.map x=p₀.f.map y) ∧
      ∀ {δ : ℝ} (h₀ : 0<δ) (h₁ : δ≤1/4),
        ∃ (p : Point (j).boundary Q) (F : Bool → SmoothDiskEmbedding 2),
          (∀ x, p.f.map x=expMap (rate δ) (h x)) ∧
          F i₀=lobe h₀ h₁ ∧ (∀ i, (F i).toImmersedRegion.IsTame Q) ∧
          (∀ i, StandardEnd p.f {x : X | x.val∈sphere (if i then v else u) r} (F i)) ∧
          (∃ a : OuterFaceLabels j p u v r F,
            ∀ i, range (a.label i)={n | n.val∈sphere (if i then v else u) r}) ∧
          ∀ e : ℝ, (F i₀).IsTameBoundary e → e≤2*δ := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨R,P,G,ends,apart⟩ := exists_hairpin_standard_ends u v hu hv sep hr small
  obtain ⟨ψ,i₀,c,unit,inside⟩ := exists_unit_placement G two_pos
    (fun x hx y hy => (apart x hx y hy).le)
  obtain ⟨Q,hQ,closed,host⟩ := exists_placed_gap_host P ψ (ends i₀) (ends (!i₀)) unit inside
  refine ⟨Q,i₀,fun x => ψ (P.f.map x),hQ,?_,fun {δ} h₀ h₁ => ?_⟩
  · have angle : (0:ℝ)≤1/4 := by norm_num
    obtain ⟨x,hx,y,hy,ne,eq⟩ := host_limit_touch ψ (ends i₀) unit
    refine ⟨Point.ofTame (hostRegion P.f ψ (rate 0) (rate_pos le_rfl angle).ne') P.boundary_eq
      (closed 0 le_rfl angle),fun x => ?_,x,hx,y,hy,ne,?_⟩
    · change expMap (rate 0) (ψ (P.f.map x))=_
      rw [rate_zero]
    · change expMap (rate 0) (ψ (P.f.map x))=expMap (rate 0) (ψ (P.f.map y))
      rw [rate_zero]
      exact eq
  obtain ⟨p,hp,t₁,t₂,e₁,e₂⟩ := host h₀ h₁
  let other := hostDisk (G (!i₀)) ψ (rate_pos h₀.le h₁) (rate_lt_pi h₀ h₁) inside
  let F : Bool → SmoothDiskEmbedding 2 := fun i => if i=i₀ then lobe h₀ h₁ else other
  have F₁ : F i₀=lobe h₀ h₁ := by simp [F]
  have F₂ : F (!i₀)=other := by simp [F]
  have all (C : Bool → Prop) (c₁ : C i₀) (c₂ : C (!i₀)) : ∀ i, C i := by
    intro i
    by_cases h : i=i₀
    · exact h ▸ c₁
    · exact Bool.eq_not_of_ne h ▸ c₂
  have tame : ∀ i, (F i).toImmersedRegion.IsTame Q :=
    all _ (by rw [F₁]; exact t₁) (by rw [F₂]; exact t₂)
  have standard : ∀ i, StandardEnd p.f {x : X | x.val∈sphere (if i then v else u) r} (F i) :=
    all _ (by rw [F₁]; exact e₁) (by rw [F₂]; exact e₂)
  refine ⟨p,F,fun x => by rw [hp]; rfl,F₁,tame,standard,?_,fun e he => ?_⟩
  · apply round_source_outer_labels u v hu hv sep hr small F p
    · exact fun i => ⟨(standard i).face,(standard i).injOn⟩
    · intro i
      obtain ⟨U,op,sub,-,into⟩ := (standard i).germ
      exact ⟨U,op,sub,into⟩
  · rw [F₁] at he
    exact (lobe_tame_radius_le h₀ h₁ he).trans (gap_le h₀ h₁)

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.exists_hairpin_standard_ends,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_hairpin_gap_host] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
