import ExtendibilityPaper.SectionNine.BridgeFilledBallScale
import ExtendibilityPaper.SectionNine.BridgeSpineOverlappingEndpoints

/-! Lemma 9.4 between two charted bridges whose outer fillings are tame as
regions at the radius `R` of the bridge and have two-sided tubes at a
second radius `e≤R`. Along the whole deformation the fillings keep the
inward collar at `R` and the two-sided tube at `e`, with the original lower
bound on their separation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

section Slices
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R r δ e : ℝ} {n : Bool → RoundBall.Boundary d → N}

/-- Standard outer boundaries whose fillings are tame regions at the radius
of the host and tame embedded hypersurfaces at the radius `e`. -/
def InwardOuterSlice (n : Bool → RoundBall.Boundary d → N) (δ e : ℝ) (p : Point b R) : Prop :=
  ∃ D : Bool → SmoothDiskEmbedding d,
    (∀ i, (D i).toImmersedRegion.IsTame R ∧ (D i).IsTameBoundary e ∧ Injective (p.f.boundaryMap ∘ n i) ∧
      range (p.f.boundaryMap ∘ n i)=frontier (D i).image ∧
      ∀ z, ∀ᶠ t in 𝓝[>] (0:ℝ), p.f.boundaryMap (n i z)-t • p.normal.map (n i z)∈(D i).image) ∧
    ∀ x∈(D false).image, ∀ y∈(D true).image, δ≤dist x y

def InwardOuterConnection (n : Bool → RoundBall.Boundary d → N) (δ e : ℝ) (p q : Point b R) : Prop :=
  ∃ H : ℝ → Point b R, H 0=p ∧ H 1=q ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
    ∀ t, InwardOuterSlice n δ e (H t)

theorem StandardOuterSlice.inward {p : Point b R} (h : StandardOuterSlice n δ p) :
    InwardOuterSlice n δ R p := by
  obtain ⟨F,faces,gap⟩ := h
  refine ⟨F,fun i => ⟨?_,(faces i).1,(faces i).2⟩,gap⟩
  obtain ⟨pos,norm,curv,inj⟩ := (faces i).1
  exact (F i).isTame_of_normalTube norm pos curv inj

private theorem dilated_inward_slice {e₀ : ℝ} {p : Point b r} (h : InwardOuterSlice n δ e₀ p) (hδ : 0≤δ)
    (s : ℝ) (hs : 1 ≤ s) (hR : 0<R) (le : R ≤ s*r) (he : 0<e) (ee : e ≤ s*e₀) :
    InwardOuterSlice n δ e ((Point.similarity 0 s (zero_lt_one.trans_le hs)
      (LinearIsometryEquiv.refl ℝ (Ambient d)) p).restrictScale hR le) := by
  obtain ⟨F,faces,gap⟩ := h
  let L := LinearIsometryEquiv.refl ℝ (Ambient d)
  have positive := zero_lt_one.trans_le hs
  let E := ambientSimilarity (0:Ambient d) s positive L
  let q := (Point.similarity 0 s positive L p).restrictScale hR le
  let D i := (F i).similarity 0 s positive L
  have rim (i : Bool) : q.f.boundaryMap ∘ n i = E ∘ (p.f.boundaryMap ∘ n i) := rfl
  have tends : Tendsto (fun t : ℝ => t/s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq,zero_div] using ((continuous_id.div_const s).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht
      exact div_pos ht positive
  refine ⟨D,fun i => ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · have tame := (faces i).1.similarity 0 s positive L
    have eq : (D i).toImmersedRegion=(F i).toImmersedRegion.similarity 0 s positive L :=
      regions_eq rfl (fun _ => rfl)
    rw [eq]
    obtain ⟨_,ν,curv,⟨collar⟩⟩ := tame
    exact ⟨hR,ν,curv.mono le,⟨collar.restrictScale le⟩⟩
  · exact (SmoothDiskEmbedding.IsTameBoundary.similarity (F i) 0 s positive L (faces i).2.1).mono he ee
  · exact E.injective.comp (faces i).2.2.1
  · change range (q.f.boundaryMap ∘ n i)=frontier (D i).image
    rw [rim,range_comp,(faces i).2.2.2.1]
    rw [show (D i).image=E '' (F i).image from SmoothDiskEmbedding.postcompose_image ..]
    exact E.toHomeomorph.image_frontier _
  · intro z
    filter_upwards [tends ((faces i).2.2.2.2 z)] with t ht
    rw [show (D i).image=_ from SmoothDiskEmbedding.similarity_image ..]
    refine ⟨_,ht,?_⟩
    change 0+s • (p.f.boundaryMap (n i z)-(t/s) • p.normal.map (n i z)) =
      (0+s • p.f.boundaryMap (n i z))-t • p.normal.map (n i z)
    simp only [zero_add,smul_sub,smul_smul,mul_div_cancel₀ _ positive.ne']
  · intro x hx y hy
    exact (le_mul_of_one_le_left hδ hs).trans (dilated_filling_gap s positive gap x hx y hy)

private theorem joined_inward {p q w : Point b R} (h : InwardOuterConnection n δ e p q)
    (k : InwardOuterConnection n δ e q w) : InwardOuterConnection n δ e p w := by
  obtain ⟨A,a₀,a₁,sA,hA⟩ := h
  obtain ⟨B,b₀,b₁,sB,hB⟩ := k
  let H (t : ℝ) := if t≤1/2 then A (firstJoinClock t) else B (lastJoinClock t)
  have eq (t : ℝ) : (H t).f = joinedMaterialPath (fun s => (A s).f) (fun s => (B s).f) t := by
    dsimp [H,joinedMaterialPath]; split_ifs <;> rfl
  refine ⟨H,by norm_num [H,firstJoinClock,a₀],by norm_num [H,lastJoinClock,b₁],?_,?_⟩
  · exact (smooth_joinedMaterialPath _ _ sA sB (by rw [a₁,b₀]; intro; rfl)).congr
      (fun t => congrArg (fun f : ImmersedRegion d M N => f.map t.2) (eq t.1))
  · intro t
    dsimp [H]; split_ifs <;> first | apply hA | apply hB

private theorem inward_dilation_connection {p : Point b R} (h : InwardOuterSlice n δ e p)
    (hδ : 0≤δ) (he : 0<e) (s : ℝ) (hs : 1 ≤ s) : InwardOuterConnection n δ e p (p.dilationAt s hs) := by
  let k (t : ℝ) := 1+(s-1)*Real.smoothTransition t
  have ge (t : ℝ) : 1≤k t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) (Real.smoothTransition.nonneg t))
  have smooth : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have k0 : k 0=1 := by simp [k]
  have k1 : k 1=s := by simp [k]
  refine ⟨fun t => p.dilationAt (k t) (ge t),?_,?_,?_,fun t => dilated_inward_slice h hδ _ (ge t) p.positive
    (le_mul_of_one_le_left p.positive.le (ge t)) he (le_mul_of_one_le_left he.le (ge t))⟩
  · apply Point.eq_of_map_eq
    intro x; rw [Point.dilationAt_map,k0,one_smul]
  · apply Point.eq_of_map_eq
    intro x; simp only [Point.dilationAt_map,k1]
  · exact ((smooth.contMDiff.comp contMDiff_fst).smul (p.f.map.contMDiff.comp contMDiff_snd)).congr
      (fun z => (Point.dilationAt_map p (k z.1) (ge z.1) z.2))

/-- Restoration of the radius of the host and of the inward collars of the
fillings. The exterior radius `e` of the endpoint fillings persists at
every time. -/
theorem restore_inward_connection {p q : Point b R} (hr : 0<r) (sub : r≤R) (hδ : 0≤δ)
    (he : 0<e) (eR : e≤R)
    (start : InwardOuterSlice n δ e p) (finish : InwardOuterSlice n δ e q)
    (small : StandardConnection n δ (p.restrictScale hr sub) (q.restrictScale hr sub)) :
    InwardOuterConnection n δ e p q := by
  obtain ⟨H,left,right,sm,faces⟩ := small
  let s := Point.amplifyFactor r R
  have h₁ := Point.one_le_amplifyFactor r R
  have big : R ≤ s*r := Point.le_amplifyFactor_mul hr R
  have mid : InwardOuterConnection n δ e (p.dilationAt s h₁) (q.dilationAt s h₁) := by
    refine ⟨fun t => Point.amplifyTo hr R p.positive (H t),?_,?_,?_,?_⟩
    · dsimp only; rw [left,Point.amplifyTo_restrictScale_eq_dilationAt]
    · dsimp only; rw [right,Point.amplifyTo_restrictScale_eq_dilationAt]
    · have cs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ × M => s) := contMDiff_const
      exact (cs.smul sm).congr (fun z => Point.amplifyTo_map hr R p.positive (H z.1) z.2)
    · intro t
      exact dilated_inward_slice (faces t).inward hδ s h₁ p.positive big he (eR.trans big)
  obtain ⟨K,k₀,k₁,sk,fk⟩ := inward_dilation_connection finish hδ he s h₁
  apply joined_inward (joined_inward (inward_dilation_connection start hδ he s h₁) mid)
  exact ⟨fun t => K (1-t),by simpa using k₁,by simpa using k₀,
    sk.comp (((contMDiff_const (c:=(1:ℝ))).sub contMDiff_fst).prodMk contMDiff_snd),fun t => fk (1-t)⟩

/-- A standard slice at a smaller radius has the prescribed filling
whenever the labeled face is the frontier of that filling. -/
theorem endpoint_inward_slice {p : Point b R}
    (hr : 0<r) (sub : r≤R) (small : StandardOuterSlice n δ (p.restrictScale hr sub))
    (F : Bool → SmoothDiskEmbedding d) (tame : ∀ i, (F i).toImmersedRegion.IsTame R)
    (ext : ∀ i, (F i).IsTameBoundary e)
    (face : ∀ i,range (p.f.boundaryMap ∘ n i)=frontier (F i).image) :
    InwardOuterSlice n δ e p := by
  obtain ⟨D,std,gap⟩ := small
  have eq (i) : (D i).image=(F i).image := by
    apply FilledDiskExterior.compact_body_of_disk_frontier _ (D i).isCompact_image (D i).interior_image_nonempty
    rw [(F i).boundaryMap_range_eq_frontier,←face i,←(std i).2.2.1]
    exact Subset.rfl
  refine ⟨F,fun i => ⟨tame i,ext i,(std i).2.1,face i,?_⟩,?_⟩
  · rw [←eq i]
    exact (std i).2.2.2
  · simpa only [eq] using gap

end Slices

section Charted
variable {d : ℕ} [NeZero d] {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N]
  [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ e : ℝ}

/-- The labels of a charted endpoint do not depend on the radius recorded
for its host. -/
def OuterFaceLabels.atScale {j : ImmersedRegion d M N} {p : Point b R} {u v : Ambient d} {r : ℝ}
    {F : Bool → SmoothDiskEmbedding d} (a : OuterFaceLabels j p u v r F) {Q : ℝ} (hQ : 0<Q) (hQR : Q≤R) :
    OuterFaceLabels j (p.restrictScale hQ hQR) u v r F where
  label := a.label
  continuous := a.continuous
  open_range := a.open_range
  material := a.material
  face := a.face
  embedded := a.embedded
  inward := a.inward

/-- Lemma 9.4 for charted endpoints with one-sided tame fillings at the
radius of the bridge and exterior tubes at the smaller radius `e`. -/
theorem charted_inward_bridge_deformation (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r)
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).toImmersedRegion.IsTame R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (fe : ∀ i, (F i).IsTameBoundary e) (ge : ∀ i, (G i).IsTameBoundary e) (eR : e≤R)
    (a : OuterFaceLabels j p u v r F) (c : OuterFaceLabels k q u v r G)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y) :
    ∃ E : SmoothBoundaryReparametrization b b',
      (∀ i, E.boundary '' range (a.label i)=range (c.label i)) ∧
      InwardOuterConnection a.label δ e p (E.point q) := by
  have he : 0<e := (fe false).1
  obtain ⟨E,marks,H⟩ := charted_bridge_deformation hd j k (p.restrictScale he eR) (q.restrictScale he eR)
    ij ik u v hu hv sep hr hl model model' F G fe ge (a.atScale he eR) (c.atScale he eR) hδ gap gap'
  have eq : E.point (q.restrictScale he eR)=(E.point q).restrictScale he eR :=
    Point.eq_of_map_eq _ _ (fun _ => rfl)
  change (∀ i, E.boundary '' range (a.label i)=range (c.label i)) at marks
  change StandardConnection a.label δ (p.restrictScale he eR) (E.point (q.restrictScale he eR)) at H
  rw [eq] at H
  have proof := H
  obtain ⟨path,h₀,h₁,_,faces⟩ := proof
  have left : StandardOuterSlice a.label δ (p.restrictScale he eR) := h₀ ▸ faces 0
  have right : StandardOuterSlice a.label δ ((E.point q).restrictScale he eR) := h₁ ▸ faces 1
  refine ⟨E,marks,restore_inward_connection he eR hδ he eR
    (endpoint_inward_slice he eR left F ft fe a.face)
    (endpoint_inward_slice he eR right G gt ge ?_) H⟩
  intro i
  have exchange : (E.point q).f.boundaryMap ∘ a.label i = q.f.boundaryMap ∘ (E.boundary ∘ a.label i) :=
    funext fun z => DFunLike.congr_fun (E.boundaryMap_eq q.f q.boundary_eq) (a.label i z)
  rw [exchange,range_comp,range_comp,marks i,←range_comp]
  exact c.face i

end Charted
end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.restore_inward_connection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.endpoint_inward_slice,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.charted_inward_bridge_deformation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
