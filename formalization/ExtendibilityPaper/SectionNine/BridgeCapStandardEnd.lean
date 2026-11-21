import ExtendibilityPaper.SectionNine.BridgeCapOneSidedFace
import ExtendibilityPaper.SectionNine.BridgeCapAnnulusCoordinates

/-! Normalize a standard bridge end starting with two physical nested disks
and the one-sided incidence of the tube along its closed attaching face. -/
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

/-- The map past the rim is free. On the whole material cylinder the
constructed placement uses exactly the original parameters near its end. -/
theorem normalize_standard_end (F G : SmoothDiskEmbedding (m+1)) (nested : G.image⊆interior F.image)
    (c : OpenPartialHomeomorph P V) (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (face : ∀ x∈closedBall (0:E) 1, c (0,x)∈frontier G.image)
    (incidence : ∀ x∈closedBall (0:E) 1, ∀ᶠ t in 𝓝[>] (0:ℝ), c (t,x)∉interior G.image)
    (s : ℝ) (hs : |s|=1) :
    ∃ (j : OpenPartialHomeomorph V P) (A : V ≃ₘ[ℝ] P) (b : OpenPartialHomeomorph P V) (W : Set P),
      ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
      F.image \ interior G.image ⊆ j.source ∧
      j '' (F.image \ interior G.image)= A '' closedBall 0 1 \ interior (A '' closedBall 0 (1/2)) ∧
      j '' frontier F.image=frontier (A '' closedBall 0 (1/2)) ∧
      j '' frontier G.image=frontier (A '' closedBall 0 1) ∧
      A '' closedBall 0 (1/2) ⊆ distalCapPatch s ∧
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2≤1 ↔ z∈closedBall 0 1) ∧
      IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧ W⊆b.source ∧
      ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      (∀ p∈W, A (b p)=physicalHandle (s*(1+p.1),p.2)) ∧
      ∀ p∈W, p.2∈closedBall (0:E) 1 → c p∈j.source ∧ j (c p)=A (b p) := by
  obtain ⟨e,se,sie,dom,shell,outer,inner,sign⟩ := reversed_annulus_chart F G nested
  let a := c.trans e
  have within : frontier G.image ⊆ F.image \ interior G.image := by
    intro z hz
    have closed : IsClosed G.image := (isCompact_range G.map.contMDiff.continuous).isClosed
    exact ⟨interior_subset (nested (closed.closure_eq ▸ hz.1)),hz.2⟩
  have ca : {0} ×ˢ closedBall (0:E) 1 ⊆ a.source := by
    rintro ⟨t,x⟩ h; have ht : t=0 := h.1; subst t
    exact ⟨cover h,dom (within (face x h.2))⟩
  have sa : ContDiffOn ℝ ∞ a a.source := se.comp (sc.mono (fun _ h => h.1)) (fun _ h => h.2)
  have sia : ContDiffOn ℝ ∞ a.symm a.target := sic.comp (sie.mono (fun _ h => h.1)) (fun _ h => h.2)
  have unit {z : V} (hz : z∈frontier G.image) : ‖e z‖=1 :=
    mem_sphere_zero_iff_norm.mp (inner ▸ (mem_image_of_mem e hz))
  have side (x : E) (hx : x∈closedBall 0 1) : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖a (t,x)‖≤1 := by
    have hit : ∀ᶠ t in 𝓝 (0:ℝ), (t,x)∈a.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (a.open_source.mem_nhds (ca ⟨rfl,hx⟩))
    filter_upwards [incidence x hx,hit.filter_mono nhdsWithin_le_nhds] with t free valid
    by_cases h : c (t,x)∈G.image
    · exact (unit ⟨subset_closure h,free⟩).le
    · exact ((sign _ valid.2).mpr h).le
  have onFace (x : E) (hx : x∈closedBall 0 1) : ‖a (0,x)‖=1 := unit (face x hx)
  obtain ⟨A,W,op,full,sub,cap,away,_,b,srcB,sb,sib,matchB,agreeB⟩ :=
    place_closed_face_at_port a ca sa sia onFace (closed_face_orientation a ca sa sia onFace side)
      (isCompact_closedBall (0:V) (1/2)) (closedBall_subset_ball (by norm_num)) s hs
  let j := e.trans A.toHomeomorph.toOpenPartialHomeomorph
  have source : j.source=e.source := by ext z; exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
  have im (K : Set V) : j '' K=A '' (e '' K) := image_comp (⇑A) (⇑e) K
  have intA : interior (A '' closedBall 0 (1/2))=A '' ball 0 (1/2) := by
    change interior (A.toHomeomorph '' _) = A.toHomeomorph '' _
    rw [←A.toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (1/2:ℝ)≠0)]
  have edgeA (r : ℝ) (hr : 0<r) : frontier (A '' closedBall 0 r)=A '' sphere 0 r := by
    change frontier (A.toHomeomorph '' _) = A.toHomeomorph '' _
    rw [←A.toHomeomorph.image_frontier,frontier_closedBall _ hr.ne']
  refine ⟨j,A,b,W,A.contDiff.contDiffOn.comp (se.mono (fun _ h => h.1)) (mapsTo_univ _ _),
    sie.comp A.symm.contDiff.contDiffOn (fun _ h => h.2),source ▸ dom,?_,?_,?_,away,cap,
    op,full,srcB,sb,sib,matchB,fun p hp hx => ⟨source ▸ (sub hp).2,congrArg A (agreeB p hp hx).symm⟩⟩
  · rw [im,shell,intA]; exact image_sdiff (f:=⇑A) A.injective _ _
  · rw [im,outer,edgeA _ (by norm_num)]
  · rw [im,inner,edgeA _ zero_lt_one]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
