import ExtendibilityPaper.SectionNine.BridgeCapStandardEnd
import ExtendibilityPaper.SectionNine.BridgeCapOpenGluing
import ExtendibilityPaper.SectionNine.BridgeCapLabeledHoles

/-! The open material attachment of two arbitrary standard annuli and a
handle, retaining the two original outer boundary labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

/-- The open quotient uses the material collar relations. Its embedding
agrees on both physical annuli and on a neighborhood of the closed handle.
The outer spheres are the boundaries of the two disks to remove. -/
structure StandardAttachment (F G : Bool → SmoothDiskEmbedding (m+1))
    (c : Bool → OpenPartialHomeomorph P V) where
  annulus : Bool → OpenPartialHomeomorph V P
  placement : Bool → V ≃ₘ[ℝ] P
  collar : Bool → OpenPartialHomeomorph P V
  seam : Bool → Set P
  capOpen : Bool → Set P
  tubeOpen : Set P
  tubeChart : OpenPartialHomeomorph P P
  chart : OpenGluing.Body placement collar seam capOpen tubeOpen tubeChart ≃ₜ
    ↥(capOpen false ∪ capOpen true ∪ tubeOpen)
  chart_cap : ∀ i z, (chart (OpenGluing.cap i z) : P)=placement i z
  chart_tube : ∀ q, (chart (OpenGluing.handle q) : P)=tubeChart q
  open_cap : ∀ i, IsOpen (capOpen i)
  filled_cap_inside : ∀ i, placement i '' closedBall 0 1 ⊆ capOpen i
  tube_band : ∀ p∈tubeOpen, abs p.1<3+1/4
  cap_disjoint : Disjoint (capOpen false) (capOpen true)
  overlap : ∀ i y, y∈capOpen i ∩ tubeOpen → ∃ p∈seam i,
    (placement i).symm y=collar i p ∧ tubeChart.symm y=(portSign i*(1+p.1),p.2)
  seam_placement : ∀ i p, p∈seam i → placement i (collar i p)=physicalHandle (portSign i*(1+p.1),p.2)
  open_tube : IsOpen tubeOpen
  covers : handleBody m ⊆ capOpen false ∪ capOpen true ∪ tubeOpen
  smooth_annulus : ∀ i, ContDiffOn ℝ ∞ (annulus i) (annulus i).source
  smooth_annulus_inverse : ∀ i, ContDiffOn ℝ ∞ (annulus i).symm (annulus i).target
  shell_source : ∀ i, (F i).image \ interior (G i).image ⊆ (annulus i).source
  shell_image : ∀ i, annulus i '' ((F i).image \ interior (G i).image) =
    placement i '' closedBall 0 1 \ interior (placement i '' closedBall 0 (1/2))
  outer_label : ∀ i, annulus i '' frontier (F i).image=frontier (placement i '' closedBall 0 (1/2))
  inner_label : ∀ i, annulus i '' frontier (G i).image=frontier (placement i '' closedBall 0 1)
  open_seam : ∀ i, IsOpen (seam i)
  closed_face : ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ seam i
  material_end : ∀ i p, p∈seam i → p.2∈closedBall (0:E) 1 →
    c i p∈(annulus i).source ∧ annulus i (c i p)=physicalHandle (portSign i*(1+p.1),p.2)
  tube_target : tubeOpen ⊆ tubeChart.target
  smooth_tube : ContDiffOn ℝ ∞ tubeChart tubeChart.source
  smooth_tube_inverse : ContDiffOn ℝ ∞ tubeChart.symm tubeChart.target
  handle_map : EqOn tubeChart physicalHandle tubeChart.source
  holes_away : ∀ i, placement i '' closedBall 0 (1/2) ⊆ distalCapPatch (portSign i)

/-- The round normal form of a standard attachment. -/
structure StandardAttachment.Round {F G : Bool → SmoothDiskEmbedding (m+1)}
    {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))} (S : StandardAttachment F G c) : Prop where
  handle_inside : physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) ⊆ S.tubeOpen
  round_cap : ∀ i z, ((S.placement i z).1-3*portSign i)^2+‖(S.placement i z).2‖^2≤1 ↔
    z∈closedBall 0 1

/-- The standard attachment of two physical annuli and their collars can
be taken in round normal form. -/
theorem standard_attachment_exists_round
    (F G : Bool → SmoothDiskEmbedding (m+1)) (nested : ∀ i, (G i).image⊆interior (F i).image)
    (c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
    (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)
    (face : ∀ i x, x∈closedBall (0:Ambient m) 1 → c i (0,x)∈frontier (G i).image)
    (side : ∀ i x, x∈closedBall (0:Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image) :
    ∃ S : StandardAttachment F G c, S.Round := by
  have one (i : Bool) : |portSign i|=1 := by cases i <;> norm_num [portSign]
  choose j A b W sj sij source shell outer inner away caps op full sub _sb _sib matched old using
    fun i => normalize_standard_end (F i) (G i) (nested i) (c i) (cover i) (sc i) (sic i) (face i)
      (side i) (portSign i) (one i)
  obtain ⟨C,T₀,e,capOpen,separate,ot₀,handle₀,et₀,se,sie,mapE,overlap₀⟩ :=
    open_attachment_neighborhood A b W op full sub caps matched
  let T := T₀ ∩ {p : ℝ × Ambient m | abs p.1<3+1/4}
  have ot : IsOpen T := ot₀.inter (isOpen_lt continuous_fst.abs continuous_const)
  have et : T⊆e.target := inter_subset_left.trans et₀
  have overlap (i : Bool) (y : ℝ × Ambient m) (hy : y∈C i ∩ T) := overlap₀ i y ⟨hy.1,hy.2.1⟩
  let H := OpenGluing.homeomorph matched mapE (fun i => (capOpen i).1) separate ot et overlap
  have handle : physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) ⊆ T := by
    rintro _ ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
    refine ⟨handle₀ ⟨(u,x),⟨hu,hx⟩,rfl⟩,?_⟩
    change abs (u*lengthAt ‖x‖)<3+1/4
    have rho := mem_closedBall_zero_iff.mp hx
    have sq := (sq_le_sq₀ (norm_nonneg x) zero_le_one).mpr rho
    have den : (0:ℝ)<1+‖x‖^2 := by positivity
    have hi : (1:ℝ)≤2/(1+‖x‖^2) := (le_div_iff₀ den).mpr (by nlinarith)
    have lo : (2:ℝ)/(1+‖x‖^2)≤2 := (div_le_iff₀ den).mpr (by nlinarith [sq_nonneg ‖x‖])
    have h0 : 0≤lengthAt ‖x‖ := by change 0≤4-2/(1+‖x‖^2); linarith
    have h3 : lengthAt ‖x‖≤3 := by change 4-2/(1+‖x‖^2)≤3; linarith
    rw [abs_mul,abs_of_nonneg h0]
    linarith [mul_le_of_le_one_left h0 (abs_le.mpr hu)]
  have contain : handleBody m ⊆ C false ∪ C true ∪ T := by
    rintro p (h|h)
    · exact Or.inr (handle h)
    · have capMember (i : Bool) (hp : (p.1-3*portSign i)^2+‖p.2‖^2≤1) : p∈C i := by
        have bound := (caps i ((A i).symm p)).mp (by simpa using hp)
        exact (capOpen i).2 ⟨_,bound,(A i).apply_symm_apply p⟩
      change (|p.1|-3)^2+‖p.2‖^2≤1 at h
      by_cases sign : 0≤p.1
      · exact Or.inl (Or.inr (capMember true (by simpa [portSign,abs_of_nonneg sign] using h)))
      · rw [abs_of_neg (lt_of_not_ge sign)] at h
        apply Or.inl; apply Or.inl; apply capMember false
        change (p.1-3*(-1))^2+‖p.2‖^2≤1
        linarith only [h,show (-p.1-3)^2=(p.1-3*(-1))^2 by ring]
  exact ⟨⟨j,A,b,W,C,T,e,H,fun _ _ => rfl,fun _ => rfl,fun i => (capOpen i).1,
    fun i => (capOpen i).2,fun _ h => h.2,separate,overlap,matched,ot,contain,sj,sij,source,shell,
    outer,inner,op,full,
    fun i p hp hx => ⟨(old i p hp hx).1,((old i p hp hx).2).trans (matched i p hp)⟩,
    et,se,sie,mapE,away⟩,⟨handle,caps⟩⟩

theorem standard_attachment_exists
    (F G : Bool → SmoothDiskEmbedding (m+1)) (nested : ∀ i, (G i).image⊆interior (F i).image)
    (c : Bool → OpenPartialHomeomorph P V) (cover : ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (c i).source)
    (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source) (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)
    (face : ∀ i x, x∈closedBall (0:E) 1 → c i (0,x)∈frontier (G i).image)
    (side : ∀ i x, x∈closedBall (0:E) 1 → ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image) :
    Nonempty (StandardAttachment F G c) := by
  obtain ⟨S,_⟩ := standard_attachment_exists_round F G nested c cover sc sic face side
  exact ⟨S⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
