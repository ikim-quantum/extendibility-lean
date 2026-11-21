import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothRegion
import ExtendibilityPaper.SectionNine.BridgeSpineIndependentEndpoints

/-! # The two labeled components of a round smooth bridge

For the literal round chart the spheres of the holes give continuous
material labels. An embedded inward neighborhood in physical space
supplies the corresponding outward normal convention for transport. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open ExtendibilityPaper.Geometry BridgeSpine TameParameterSpace WorkingCollar
variable {k : ℕ} [NeZero k] (u v : Geometry.Ambient k) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
  (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "V" => Geometry.Ambient k
local notation "hg" => holeFunction_smooth u v r
private theorem outer_pos : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_pos
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "N" => SmoothHoledBall.Boundary (holeFunction u v r) 0 (0:V) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

/-- Inward physical neighborhoods, together with the image and injectivity
on each sphere, determine the face labels of the transport theorem. -/
theorem round_source_outer_labels {R : ℝ} (F : Bool → SmoothDiskEmbedding k) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∀ (p : Point (j).boundary R),
    (∀ i, p.f.map '' {x | x.val∈sphere (if i then v else u) r}=frontier (F i).image ∧
      InjOn p.f.map {x | x.val∈sphere (if i then v else u) r}) →
    (∀ i, ∃ U : Set X, IsOpen U ∧ {x | x.val∈sphere (if i then v else u) r} ⊆ U ∧
      MapsTo p.f.map U (F i).image) →
    ∃ a : OuterFaceLabels j p u v r F, ∀ i, range (a.label i)={n | n.val∈sphere (if i then v else u) r} := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  intro p faces inward
  let c (i : Bool) := if i then v else u
  let disk (i : Bool) := SmoothDiskEmbedding.round (c i) r hr
  have sphereEq (i) : range (disk i).boundaryMap=sphere (c i) r := by
    rw [(disk i).boundaryMap_range_eq_frontier,SmoothDiskEmbedding.round_image,frontier_closedBall _ hr.ne']
  have hit (i) (n : RoundBall.Boundary k) : (disk i).boundaryMap n∈sphere (c i) r := sphereEq i ▸ mem_range_self n
  have zero {i z} (hz : z∈sphere (c i) r) : holeFunction u v r z=0 := by
    apply ((holeFunction_sign sep small hr z).2.2).mpr
    cases i
    · exact Or.inl hz
    · exact Or.inr hz
  let label (i : Bool) (n : RoundBall.Boundary k) : N :=
    ⟨(disk i).boundaryMap n,by
      change (holeFunction u v r ((disk i).boundaryMap n)-0)*_=0
      rw [zero (hit i n),sub_self,zero_mul]⟩
  have rangeEq (i) : range (label i)={n : N | n.val∈sphere (c i) r} := by
    ext n
    constructor
    · rintro ⟨z,rfl⟩
      exact hit i z
    · intro h
      obtain ⟨z,hz⟩ := (sphereEq i).symm ▸ (show n.val∈sphere (c i) r from h)
      exact ⟨z,Subtype.ext hz⟩
  have openEnd (i : Bool) : IsOpen (range (label i)) := by
    rw [rangeEq]
    apply isOpen_iff_mem_nhds.mpr
    intro n hn
    have apart : n.val∉sphere (c (!i)) r := by
      intro h
      have gap : 2≤dist (c i) (c (!i)) := by cases i <;> simpa [c,dist_comm] using sep
      have e : dist n.val (c i)=r := hn
      have e' : dist n.val (c (!i))=r := h
      linarith [dist_triangle (c i) n.val (c (!i)),dist_comm (c i) n.val]
    have avoid : ∀ᶠ m : N in 𝓝 n, m.val∉sphere (c (!i)) r :=
      (isClosed_sphere.isOpen_compl.preimage continuous_subtype_val).mem_nhds apart
    filter_upwards [SmoothHoledBall.eventually_inner hL hhole n (zero hn),avoid] with m hm other
    have h := ((holeFunction_sign sep small hr m.val).2.2).mp hm
    cases i
    · exact h.resolve_right other
    · exact h.resolve_left other
  have material (i : Bool) : (j).boundary.inclusion '' range (label i)={x : X | x.val∈sphere (c i) r} := by
    rw [rangeEq]
    ext x
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact hn
    · intro h
      let n : N := ⟨x.val,by simp [SmoothHoledBall.definingFunction,zero h]⟩
      exact ⟨n,h,rfl⟩
  have boundary (n : N) : p.f.boundaryMap n=p.f.map ((j).boundary.inclusion n) := by
    change p.f.map (p.f.boundary.inclusion n)=_
    rw [p.boundary_eq]
  let a : OuterFaceLabels j p u v r F := {
    label := label
    continuous := fun i => (disk i).boundaryMap.contMDiff.continuous.subtype_mk _
    open_range := openEnd
    material := by
      intro i
      rw [material]
      ext x
      change dist x.val (c i)=r ↔ dist x.val (c i)≤r
      have hx : x.val∈roundSource u v r := by rw [←roundBridge_eq hu hv sep small hr]; exact x.property
      have out : x.val∉ball (c i) r := by
        intro h
        cases i
        · exact hx.2 (Or.inl h)
        · exact hx.2 (Or.inr h)
      exact ⟨Eq.le,fun h => le_antisymm h (not_lt.mp out)⟩
    face := by
      intro i
      rw [range_comp,←(faces i).1,←material,image_image]
      exact image_congr fun n _ => boundary n
    embedded := by
      intro i x y eq
      change p.f.boundaryMap (label i x)=p.f.boundaryMap (label i y) at eq
      rw [boundary,boundary] at eq
      have hx : ((j).boundary.inclusion (label i x)).val∈sphere (c i) r := hit i x
      have hy : ((j).boundary.inclusion (label i y)).val∈sphere (c i) r := hit i y
      have same := (faces i).2 hx hy eq
      exact (disk i).boundaryMap_injective (congrArg (fun m : X => m.val) same)
    inward := by
      intro i n
      obtain ⟨U,op,sub,into⟩ := inward i
      let γ (s : ℝ) := (label i n,inwardHalf s)
      have cγ : Continuous γ := continuous_const.prodMk continuous_inwardHalf
      have at0 : γ 0=(label i n,0) := Prod.ext rfl (inwardHalf_eq_zero le_rfl)
      have src : γ 0∈p.collar.chart.source := at0 ▸ p.collar.boundary_mem_source p.positive _
      have base : p.collar.chart (γ 0)=(j).boundary.inclusion (label i n) := by
        rw [at0,p.collar.boundary_eq,p.boundary_eq]
      have nearU : ∀ᶠ s in 𝓝 (0:ℝ), p.collar.chart (γ s)∈U :=
        ((p.collar.chart.continuousAt src).comp cγ.continuousAt)
          (op.mem_nhds (by change p.collar.chart (γ 0)∈U; rw [base]; exact sub (hit i n)))
      have nearSrc : ∀ᶠ s in 𝓝 (0:ℝ), γ s∈p.collar.chart.source := cγ.continuousAt (p.collar.chart.open_source.mem_nhds src)
      filter_upwards [nearU.filter_mono nhdsWithin_le_nhds,nearSrc.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with s hs hsrc pos
      have eq := p.collar.normal_formula (γ s) hsrc
      change p.f.map (p.collar.chart (γ s))=p.f.boundaryMap (label i n)-max 0 s • p.normal.map (label i n) at eq
      rw [max_eq_right pos.le] at eq
      exact eq ▸ into hs }
  exact ⟨a,rangeEq⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.round_source_outer_labels
