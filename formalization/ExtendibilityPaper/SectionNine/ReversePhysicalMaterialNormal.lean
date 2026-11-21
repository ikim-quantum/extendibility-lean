import ExtendibilityPaper.SectionNine.ReversePhysicalTrimRetained
import ExtendibilityPaper.SectionNine.ReversePhysicalHoleFace
import ExtendibilityPaper.SectionNine.FilledDiskExteriorTame

/-! A boundary face carried by a compact embedded material annulus has
the annulus's outward normal even when the surrounding bridge overlaps
elsewhere. The exterior ray cannot simultaneously be an original sheet. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry ImmersedRegion WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [CompactSpace M] [T2Space M] [IsManifold (𝓡 (d-1)) ∞ N]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (hR : 0<R)
 (K : Set M) (hk : IsCompact K) (hi : InjOn f.map K)

include u hc hR hk hi in
theorem outward_ray_leaves_sheet (n : N) (face : f.boundary.inclusion n∈K) {a : ℝ} (ha : 0<a) (haR : a<R) :
    ¬∀t∈Icc 0 a, f.boundaryMap n+t • ν.map n∈f.map '' K := by
  intro all
  let X := Completion f.boundary a
  let J := original f.boundary a '' K
  let P : C(X,Ambient d) := ⟨extendedMap f ν a,continuous_extendedMap f ν a⟩
  let v (t : Icc (0:ℝ) a) : Icc (-a) 0 := ⟨-t.val,neg_le_neg t.property.2,neg_nonpos.mpr t.property.1⟩
  let q : C(Icc (0:ℝ) a,X) := ⟨fun t => outer f.boundary a (n,v t),
    (continuous_outer f.boundary a).comp (continuous_const.prodMk (continuous_subtype_val.neg.subtype_mk _))⟩
  let zero : Icc (0:ℝ) a := ⟨0,le_rfl,ha.le⟩
  let last : Icc (0:ℝ) a := ⟨a,ha.le,le_rfl⟩
  letI : PreconnectedSpace (Icc (0:ℝ) a) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have inj : InjOn P J := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    change extendedMap f ν a _=extendedMap f ν a _ at he
    rw [extendedMap_original,extendedMap_original] at he
    exact congrArg (original f.boundary a) (hi hx hy he)
  have q₀ : q zero∈J := ⟨_,face,Subtype.ext (Prod.ext rfl (neg_zero.symm))⟩
  have hits (t : Icc (0:ℝ) a) : P (q t)∈P '' J := by
    obtain ⟨x,hx,he⟩ := all _ t.property
    refine ⟨_,mem_image_of_mem (original f.boundary a) hx,?_⟩
    change extendedMap f ν a (original f.boundary a x)=extendedMap f ν a (outer f.boundary a (n,v t))
    rw [extendedMap_original,extendedMap_outer]
    simpa only [v,neg_smul,sub_neg_eq_add] using he
  obtain ⟨_,_,he⟩ := lift_stays_on_retained P (extendedMap_isLocallyInjective u hc hR a ha.le haR)
    J (hk.image (continuous_original f.boundary a)) inj q zero q₀ hits last
  have bad : (0:ℝ)= -a := congrArg (fun z : X => z.val.2) he
  linarith

private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
variable (B : Ann d) (hb : B.boundary=RoundAnnulus.boundary d) {μ : B.UnitNormal} (v : B.InnerNormalCollar μ R)
  (F : SmoothDiskEmbedding d) (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => B.map (n,1)))
  (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
  (mat : f.map '' K=range B.map) (face : ∀n, f.boundary.inclusion (j n)∈K)
  (point : ∀n, f.boundaryMap (j n)=B.boundaryMap (.inr n))

include u hc hR hk hi hb v F out hj mat face point in
theorem normal_eq_on_marked_material (n : RoundBall.Boundary d) : ν.map (j n)=μ.map (.inr n) := by
  obtain ⟨g,hg,closed',open',reg⟩ := FilledDiskExterior.exists_regular_defining_function F
  have level : range F.boundaryMap={z | g z=1} := by
    rw [F.boundaryMap_range_eq_frontier,F.isClosed_image.frontier_eq,←open',←closed']
    ext z
    change (g z≤1 ∧ ¬g z<1) ↔ g z=1
    exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,not_lt_of_ge h.ge⟩⟩
  let Z := range (Sum.inr : RoundBall.Boundary d→RoundAnnulus.Boundary d)
  have hBpoint (z : RoundBall.Boundary d) : B.boundaryMap (.inr z)=B.map (z,1) := by
    change B.map (B.boundary.inclusion (.inr z))=_
    rw [hb]; rfl
  have levB : B.boundaryMap '' Z={z | g z=1} := by
    rw [←level,out,←range_comp]
    exact congrArg range (funext hBpoint)
  have levF : f.boundaryMap '' range j={z | g z=1} := by
    rw [←level,out,←range_comp]
    exact congrArg range (funext fun z => (point z).trans (hBpoint z))
  have iz : g (f.boundaryMap (j n))=1 := by
    have h : f.boundaryMap (j n)∈f.boundaryMap '' range j := mem_image_of_mem _ (mem_range_self n)
    rwa [levF] at h
  have hF := hole_face_orthogonal f (range j) hj.isOpen_range hg levF _ (mem_range_self n)
  have hB := hole_face_orthogonal B Z isOpen_range_inr hg levB (.inr n) (mem_range_self n)
  have sF := ν.eq_or_eq_neg_of_orthogonal _ _ (SmoothLevel.norm_normal g (reg _ iz))
    (fun w => (real_inner_comm ..).trans (hF w))
  rw [point] at iz sF
  have sB := μ.eq_or_eq_neg_of_orthogonal _ _ (SmoothLevel.norm_normal g (reg _ iz))
    (fun w => (real_inner_comm ..).trans (hB w))
  have either : ν.map (j n)=μ.map (.inr n) ∨ ν.map (j n)= -μ.map (.inr n) := by
    rcases sF with h|h <;> rcases sB with k|k
    · exact Or.inl (h.symm.trans k)
    · exact Or.inr (h.symm.trans k)
    · exact Or.inr (by rw [←k,h,neg_neg])
    · exact Or.inl (neg_injective (h.symm.trans k))
  apply either.resolve_right
  intro bad
  apply outward_ray_leaves_sheet u hc hR K hk hi (j n) (face n) (a:=R/2) (by linarith) (by linarith)
  intro t ht
  rw [point,bad,smul_neg,←sub_eq_add_neg,mat]
  let p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 := (Sum.inr n,inwardHalf t)
  have dep : collarParameter p=t := max_eq_right ht.1
  refine ⟨v.chart p,?_⟩
  rw [v.normal_formula p (by rw [v.source_eq]; exact dep.trans_lt (by linarith [ht.2])),dep]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.normal_eq_on_marked_material,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.outward_ray_leaves_sheet] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax}"
