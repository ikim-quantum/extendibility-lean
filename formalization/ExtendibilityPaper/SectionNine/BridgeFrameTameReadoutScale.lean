import ExtendibilityPaper.SectionNine.BridgeFrameTameReadout
import ExtendibilityPaper.Geometry.TameDilationPath
import ExtendibilityPaper.Geometry.ImmersedSimilarityCollar

/-! Simultaneous dilation of the host and both readouts amplifies all three
tame radii, without moving either material occurrence in the source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {b : SmoothBoundary d M N} {R Q δ : ℝ}

def TameReadout.rescale (p : TameReadout b R δ) (k : ℝ) (hk : 1≤k) (hQ : 0<Q) (room : Q≤k*R) :
    TameReadout b Q δ := by
  let L := LinearIsometryEquiv.refl ℝ (Ambient d)
  have kp := zero_lt_one.trans_le hk
  let q := (Point.similarity 0 k kp L p.val.1).restrictScale hQ room
  let A (i : Bool) := (Point.similarity 0 k kp L (p.val.2.1 i)).restrictScale hQ room
  have phys (i : Bool) (x : RoundAnnulus.Source d) : (A i).f.map x=k • (p.val.2.1 i).f.map x := zero_add _
  have gap (x y : RoundAnnulus.Source d) : δ≤dist ((A false).f.map x) ((A true).f.map y) := by
    rw [phys,phys,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos kp]
    have hd := p.property.2.2.2.2 x y
    rw [dist_eq_norm] at hd
    exact hd.trans (le_mul_of_one_le_left (norm_nonneg _) hk)
  refine ⟨(q,A,p.val.2.2),fun i x y h => (p.property.1 i) (smul_right_injective (Ambient d) kp.ne' ((phys i x).symm.trans (h.trans (phys i y)))),
    fun i => ((p.val.2.1 i).f.similarity_normalTube_injOn 0 k kp L (p.property.2.1 i)).mono ?_,
    fun i x => ?_,p.property.2.2.2.1,gap⟩
  · exact fun z hz => ⟨hz.1,(neg_le_neg room).trans_lt hz.2.1,hz.2.2.trans_le room⟩
  · change q.f.map _=(A i).f.map _
    rw [phys,show q.f.map (p.val.2.2 i x)=k • p.val.1.f.map (p.val.2.2 i x) from zero_add _,p.property.2.2.1]

theorem TameReadout.rescale_map (p : TameReadout b R δ) (k : ℝ) (hk : 1≤k) (hQ : 0<Q) (room : Q≤k*R) (x : M) :
    (p.rescale k hk hQ room).val.1.f.map x=k • p.val.1.f.map x := zero_add _

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

theorem TameReadout.continuous_rescale (k : ℝ) (hk : 1≤k) (hQ : 0<Q) (room : Q≤k*R) :
    Continuous (fun p : TameReadout b R δ => p.rescale k hk hQ room) := by
  apply Continuous.subtype_mk
  have kp := zero_lt_one.trans_le hk
  let L := LinearIsometryEquiv.refl ℝ (Ambient d)
  have host := ((Point.continuous_restrictScale hQ room).comp (Point.continuous_similarity (b:=b) 0 k kp L)).comp
    (continuous_fst.comp (continuous_subtype_val (p:=fun p : ReadoutTuple b R => p.Valid δ)))
  have read (i : Bool) := ((Point.continuous_restrictScale hQ room).comp (Point.continuous_similarity (b:=RoundAnnulus.boundary d) 0 k kp L)).comp
    ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val (p:=fun p : ReadoutTuple b R => p.Valid δ)))))
  exact host.prodMk ((continuous_pi read).prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

def TameReadout.dilationPath (p : TameReadout b Q δ) (k : ℝ) (hk : 1≤k) :
    Path p (p.rescale k hk p.val.1.positive (le_mul_of_one_le_left p.val.1.positive.le hk)) := by
  let k' (t : unitInterval) := Point.dilationFactor k t
  have hk' (t : unitInterval) : 1≤k' t := Point.one_le_dilationFactor k hk t
  let Γ (t : unitInterval) := p.rescale (k' t) (hk' t) p.val.1.positive (le_mul_of_one_le_left p.val.1.positive.le (hk' t))
  have ct : Continuous Γ := by
    apply Continuous.subtype_mk
    exact (Point.continuous_dilation p.val.1 k hk).prodMk
      ((continuous_pi (fun i => Point.continuous_dilation (p.val.2.1 i) k hk)).prodMk continuous_const)
  refine ⟨⟨Γ,ct⟩,TameReadout.ext _ _ (fun x => ?_) (fun _ _ => rfl),
    TameReadout.ext _ _ (fun x => ?_) (fun _ _ => rfl)⟩
  · change (Γ 0).val.1.f.map x=_
    rw [show (Γ 0).val.1.f.map x=k' 0 • p.val.1.f.map x from TameReadout.rescale_map ..]
    simp [k']
  · change (Γ 1).val.1.f.map x=_
    rw [show (Γ 1).val.1.f.map x=k' 1 • p.val.1.f.map x from TameReadout.rescale_map ..,TameReadout.rescale_map]
    simp [k']

theorem amplify_readout_path {ρ : ℝ} (hρ : 0<ρ) (hQ : 0<Q)
    (p q : TameReadout b Q δ) (γ : C(unitInterval,TameReadout b ρ δ))
    (pHost : ∀ x, (γ 0).val.1.f.map x=p.val.1.f.map x) (qHost : ∀ x, (γ 1).val.1.f.map x=q.val.1.f.map x)
    (pMark : ∀ i z, (γ 0).val.2.2 i z=p.val.2.2 i z) (qMark : ∀ i z, (γ 1).val.2.2 i z=q.val.2.2 i z) : Nonempty (Path p q) := by
  let k := Point.amplifyFactor ρ Q
  have hk : 1≤k := Point.one_le_amplifyFactor _ _
  have room : Q≤k*ρ := Point.le_amplifyFactor_mul hρ Q
  let mid (t : unitInterval) := (γ t).rescale k hk hQ room
  have sm := (TameReadout.continuous_rescale k hk hQ room).comp γ.continuous
  let l := p.dilationPath k hk
  let r := q.dilationPath k hk
  let m : Path (p.rescale k hk hQ (le_mul_of_one_le_left hQ.le hk))
      (q.rescale k hk hQ (le_mul_of_one_le_left hQ.le hk)) :=
    ⟨⟨mid,sm⟩,TameReadout.ext _ _ (fun x => by change (mid 0).val.1.f.map x=_; rw [show (mid 0).val.1.f.map x=k • (γ 0).val.1.f.map x from TameReadout.rescale_map ..,TameReadout.rescale_map,pHost]) pMark,
     TameReadout.ext _ _ (fun x => by change (mid 1).val.1.f.map x=_; rw [show (mid 1).val.1.f.map x=k • (γ 1).val.1.f.map x from TameReadout.rescale_map ..,TameReadout.rescale_map,qHost]) qMark⟩
  exact ⟨(l.trans m).trans r.symm⟩
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.amplify_readout_path
