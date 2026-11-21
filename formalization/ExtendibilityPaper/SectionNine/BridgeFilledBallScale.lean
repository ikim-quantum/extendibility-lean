import ExtendibilityPaper.SectionNine.BridgeUnmarkedDeformation
import ExtendibilityPaper.SectionNine.BridgeOuterLabelsDilation
import ExtendibilityPaper.Geometry.TamePathAmplification
import ExtendibilityPaper.Geometry.SmoothDiskNormalCollar

/-! Restoring the manuscript radius when the endpoint fillings are tame
as regions. Such a ball has an inward collar and bounded curvature.
The dilation and its two endpoint corrections preserve the physical gap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R r δ : ℝ} {n : Bool → RoundBall.Boundary d → N}

/-- Both outer boundaries are standard using the region definition of
tameness on their fillings at precisely the radius of the host. -/
def FilledOuterSlice (n : Bool → RoundBall.Boundary d → N) (δ : ℝ) (p : Point b R) : Prop :=
  ∃ D : Bool → SmoothDiskEmbedding d,
    (∀ i, (D i).toImmersedRegion.IsTame R ∧ Injective (p.f.boundaryMap ∘ n i) ∧
      range (p.f.boundaryMap ∘ n i)=frontier (D i).image ∧
      ∀ z, ∀ᶠ t in 𝓝[>] (0:ℝ), p.f.boundaryMap (n i z)-t • p.normal.map (n i z)∈(D i).image) ∧
    ∀ x∈(D false).image, ∀ y∈(D true).image, δ≤dist x y

def FilledOuterConnection (n : Bool → RoundBall.Boundary d → N) (δ : ℝ) (p q : Point b R) : Prop :=
  ∃ H : ℝ → Point b R, H 0=p ∧ H 1=q ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
    ∀ t, FilledOuterSlice n δ (H t)

theorem StandardOuterSlice.filled {p : Point b R} (h : StandardOuterSlice n δ p) : FilledOuterSlice n δ p := by
  obtain ⟨F,faces,gap⟩ := h
  refine ⟨F,fun i => ⟨?_,(faces i).2⟩,gap⟩
  obtain ⟨pos,norm,curv,inj⟩ := (faces i).1
  exact (F i).isTame_of_normalTube norm pos curv inj

private theorem dilated_slice {p : Point b r} (h : FilledOuterSlice n δ p) (hδ : 0≤δ)
    (s : ℝ) (hs : 1 ≤ s) (hR : 0<R) (le : R ≤ s*r) :
    FilledOuterSlice n δ ((Point.similarity 0 s (zero_lt_one.trans_le hs)
      (LinearIsometryEquiv.refl ℝ (Ambient d)) p).restrictScale hR le) := by
  obtain ⟨F,faces,gap⟩ := h
  let L := LinearIsometryEquiv.refl ℝ (Ambient d)
  have positive := zero_lt_one.trans_le hs
  let e := ambientSimilarity (0:Ambient d) s positive L
  let q := (Point.similarity 0 s positive L p).restrictScale hR le
  let D i := (F i).similarity 0 s positive L
  have rim (i : Bool) : q.f.boundaryMap ∘ n i = e ∘ (p.f.boundaryMap ∘ n i) := rfl
  have tends : Tendsto (fun t : ℝ => t/s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq,zero_div] using ((continuous_id.div_const s).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht
      exact div_pos ht positive
  refine ⟨D,fun i => ⟨?_,?_,?_,?_⟩,?_⟩
  · have tame := (faces i).1.similarity 0 s positive L
    have eq : (D i).toImmersedRegion=(F i).toImmersedRegion.similarity 0 s positive L :=
      regions_eq rfl (fun _ => rfl)
    rw [eq]
    obtain ⟨_,ν,curv,⟨collar⟩⟩ := tame
    exact ⟨hR,ν,curv.mono le,⟨collar.restrictScale le⟩⟩
  · exact e.injective.comp (faces i).2.1
  · change range (q.f.boundaryMap ∘ n i)=frontier (D i).image
    rw [rim,range_comp,(faces i).2.2.1]
    rw [show (D i).image=e '' (F i).image from SmoothDiskEmbedding.postcompose_image ..]
    exact e.toHomeomorph.image_frontier _
  · intro z
    filter_upwards [tends ((faces i).2.2.2 z)] with t ht
    rw [show (D i).image=_ from SmoothDiskEmbedding.similarity_image ..]
    refine ⟨_,ht,?_⟩
    change 0+s • (p.f.boundaryMap (n i z)-(t/s) • p.normal.map (n i z)) =
      (0+s • p.f.boundaryMap (n i z))-t • p.normal.map (n i z)
    simp only [zero_add,smul_sub,smul_smul,mul_div_cancel₀ _ positive.ne']
  · intro x hx y hy
    exact (le_mul_of_one_le_left hδ hs).trans (dilated_filling_gap s positive gap x hx y hy)


private theorem joined {p q w : Point b R} (h : FilledOuterConnection n δ p q)
    (k : FilledOuterConnection n δ q w) : FilledOuterConnection n δ p w := by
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

private theorem dilation_connection {p : Point b R} (h : FilledOuterSlice n δ p)
    (hδ : 0≤δ) (s : ℝ) (hs : 1 ≤ s) : FilledOuterConnection n δ p (p.dilationAt s hs) := by
  let k (t : ℝ) := 1+(s-1)*Real.smoothTransition t
  have ge (t : ℝ) : 1≤k t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) (Real.smoothTransition.nonneg t))
  have smooth : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have k0 : k 0=1 := by simp [k]
  have k1 : k 1=s := by simp [k]
  refine ⟨fun t => p.dilationAt (k t) (ge t),?_,?_,?_,fun t => dilated_slice h hδ _ (ge t) p.positive
    (le_mul_of_one_le_left p.positive.le (ge t))⟩
  · apply Point.eq_of_map_eq
    intro x; rw [Point.dilationAt_map,k0,one_smul]
  · apply Point.eq_of_map_eq
    intro x; simp only [Point.dilationAt_map,k1]
  · exact ((smooth.contMDiff.comp contMDiff_fst).smul (p.f.map.contMDiff.comp contMDiff_snd)).congr
      (fun z => (Point.dilationAt_map p (k z.1) (ge z.1) z.2))

/-- Restore the original host and filled-ball radius without an exterior
tube assumption at either endpoint. The size of the dilation is determined
by the initial small-scale deformation. -/
theorem restore_filled_connection {p q : Point b R} (hr : 0<r) (sub : r≤R) (hδ : 0≤δ)
    (start : FilledOuterSlice n δ p) (finish : FilledOuterSlice n δ q)
    (small : StandardConnection n δ (p.restrictScale hr sub) (q.restrictScale hr sub)) :
    FilledOuterConnection n δ p q := by
  obtain ⟨H,left,right,sm,faces⟩ := small
  let s := Point.amplifyFactor r R
  have h₁ := Point.one_le_amplifyFactor r R
  have mid : FilledOuterConnection n δ (p.dilationAt s h₁) (q.dilationAt s h₁) := by
    refine ⟨fun t => Point.amplifyTo hr R p.positive (H t),?_,?_,?_,?_⟩
    · dsimp only; rw [left,Point.amplifyTo_restrictScale_eq_dilationAt]
    · dsimp only; rw [right,Point.amplifyTo_restrictScale_eq_dilationAt]
    · have cs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ × M => s) := contMDiff_const
      exact (cs.smul sm).congr (fun z => Point.amplifyTo_map hr R p.positive (H z.1) z.2)
    · intro t
      exact dilated_slice (faces t).filled hδ s h₁ p.positive (Point.le_amplifyFactor_mul hr R)
  obtain ⟨K,k₀,k₁,sk,fk⟩ := dilation_connection finish hδ s h₁
  apply joined (joined (dilation_connection start hδ s h₁) mid)
  exact ⟨fun t => K (1-t),by simpa using k₁,by simpa using k₀,
    sk.comp (((contMDiff_const (c:=(1:ℝ))).sub contMDiff_fst).prodMk contMDiff_snd),fun t => fk (1-t)⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.restore_filled_connection
