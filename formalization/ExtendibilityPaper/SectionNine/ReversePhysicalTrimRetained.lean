import ExtendibilityPaper.SectionNine.ReversePhysicalTwoTrimmedEnds
import ExtendibilityPaper.SectionNine.ReversePhysicalRetainedRay

/-! The retained material in each cut parent is the inverse image of
the original embedded readout under its trimming embedding. Normal
trajectories start on the chosen sheet and stay there throughout the
cut slab by uniqueness of lifts. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option quotPrecheck false
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints SectionEight
variable {d : ℕ} [NeZero d] {M N A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 [TopologicalSpace A] [CompactSpace A]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (ha : 0<a) (haw : a<R/8) (j : A ↪ N)

def markedDiscarded (δ : ℝ) : Set (Ambient d) :=
  {x | ∃ (n : A) (t : ℝ), 0≤t ∧ t<δ ∧ f.boundaryMap (j n)-t • ν.map (j n)=x}

theorem ray_at_depth_from_original (K : Set M) (hk : IsCompact K) (hi : InjOn f.map K)
    (face : ∀ n, f.boundary.inclusion (j n)∈K) {w : ℝ} (hw : 0≤w) (hwR : w<R)
    (contains : ∀ n t, t∈Icc 0 w → f.boundaryMap (j n)-t • ν.map (j n)∈f.map '' K)
    (n : A) : ∀ t∈Icc 0 w, u.chart (j n,inwardHalf t)∈K := by
  let h (t : Icc (0:ℝ) w) := (j n,inwardHalf t.val)
  have cp : Continuous h := continuous_const.prodMk (continuous_inwardHalf.comp continuous_subtype_val)
  have hs (t : Icc (0:ℝ) w) : h t∈u.chart.source := by
    rw [u.source_eq]
    change max 0 t.val<R
    rw [max_eq_right t.property.1]
    exact t.property.2.trans_lt hwR
  let path : C(Icc (0:ℝ) w,M) := ⟨u.chart ∘ h,u.chart.continuousOn.comp_continuous cp hs⟩
  let p : C(M,Ambient d) := ⟨f.map,f.map.contMDiff.continuous⟩
  have init : path ⟨0,le_refl _,hw⟩∈K := by
    change u.chart (j n,inwardHalf 0)∈K
    rw [inwardHalf_eq_zero le_rfl,u.boundary_eq]
    exact face n
  letI : PreconnectedSpace (Icc (0:ℝ) w) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have lift := lift_stays_on_retained p f.isLocallyInjective K hk hi path ⟨0,le_refl _,hw⟩ init
    (fun t => by
      change f.map (u.chart (h t))∈f.map '' K
      rw [u.normal_formula _ (hs t)]
      change f.boundaryMap (j n)-max 0 t.val • ν.map (j n)∈f.map '' K
      rw [max_eq_right t.property.1]
      exact contains n t t.property)
  exact fun t ht => lift ⟨t,ht⟩

theorem TrimmedBridgeEnd.retained_material (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
    (K : Set M) (hk : IsCompact K) (hi : InjOn f.map K)
    (hδ : 0≤δ) (hδR : δ<R) (face : ∀n, f.boundary.inclusion (j n)∈K)
    (contains : ∀n t, t∈Icc 0 δ → f.boundaryMap (j n)-t • ν.map (j n)∈f.map '' K) :
    IsCompact (E.F ⁻¹' K) ∧ InjOn E.g.map (E.F ⁻¹' K) ∧
      E.g.map '' (E.F ⁻¹' K)=(f.map '' K) \ markedDiscarded (f:=f) (ν:=ν) j δ := by
  have stay := ray_at_depth_from_original u j K hk hi face hδ hδR contains
  let slab := u.chart '' {p : N×EuclideanHalfSpace 1 | p.1∈range j ∧ ImmersedRegion.collarParameter p<δ}
  have body : range E.F=slabᶜ := by
    rw [E.material_range]
    simp [selectedDeepOriginal,slab]
  have ins : slab⊆K := by
    rintro _ ⟨⟨_,s⟩,⟨⟨n,rfl⟩,ht⟩,rfl⟩
    have hh := stay n (s.val 0) ⟨s.property,ht.le⟩
    rwa [inwardHalf_of_half] at hh
  have physical : f.map '' slab=markedDiscarded (f:=f) (ν:=ν) j δ := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨_,s⟩,⟨⟨n,rfl⟩,ht⟩,rfl⟩,rfl⟩
      exact ⟨n,s.val 0,s.property,ht,(u.normal_formula _ (by rw [u.source_eq]; exact ht.trans hδR)).symm⟩
    · rintro ⟨n,t,ht,htδ,rfl⟩
      let p := (j n,inwardHalf t)
      have hd : ImmersedRegion.collarParameter p=t := max_eq_right ht
      refine ⟨u.chart p,⟨p,⟨mem_range_self n,hd.trans_lt htδ⟩,rfl⟩,?_⟩
      rw [u.normal_formula _ (by rw [u.source_eq]; exact hd.trans_lt (htδ.trans hδR)),hd]
  refine ⟨(hk.isClosed.preimage E.material_embedded.continuous).isCompact,?_,?_⟩
  · intro x hx y hy he
    exact E.material_embedded.injective (hi hx hy ((E.material x).symm.trans (he.trans (E.material y))))
  · rw [←physical]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [E.material]
      refine ⟨⟨E.F y,hy,rfl⟩,?_⟩
      rintro ⟨z,hz,he⟩
      have eq := hi (ins hz) hy he
      have mem : E.F y∈range E.F := mem_range_self _
      rw [body] at mem
      exact mem (eq ▸ hz)
    · rintro ⟨⟨y,hy,rfl⟩,hnot⟩
      have hd : y∉slab := fun h => hnot ⟨y,h,rfl⟩
      obtain ⟨z,rfl⟩ := (show y∈range E.F by rw [body]; exact hd)
      exact ⟨z,hy,E.material z⟩

/-- The complete signed band and its marking lie on the originally
embedded vacuum sheet. Only physical coverage by that sheet and the
original boundary mark are required. -/
theorem TrimmedBridgeEnd.signed_on_annulus (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
    (K : Set M) (hk : IsCompact K) (hi : InjOn f.map K)
    {r : ℝ} (hr : 0<r) (hra : r≤a) (hrδ : r≤δ) (hδR : δ+r<R)
    (face : ∀n, f.boundary.inclusion (j n)∈K)
    (contains : ∀n t, t∈Icc 0 (δ+r) → f.boundaryMap (j n)-t • ν.map (j n)∈f.map '' K) :
    (∀z, E.e.map (WorkingCollar.original E.g.boundary a (E.g.boundary.inclusion (j z)))∈WorkingCollar.original f.boundary a '' K) ∧
    MapsTo (E.e.map ∘ rightCutPoint E.v j) {p : Slab A a | p.2.val∈Icc (-r) r}
      (WorkingCollar.original f.boundary a '' K) ∧
    ∀ z t, t∈Icc (-r) r → E.g.boundaryMap (j z)-t • E.ν.map (j z)∈f.map '' K := by
  have stay := ray_at_depth_from_original u j K hk hi face (show 0≤δ+r by linarith) hδR contains
  have move (p : Slab A a) (hp : p.2.val∈Icc (-r) r) :
      E.e.map (rightCutPoint E.v j p)∈WorkingCollar.original f.boundary a '' K := by
    rw [E.track]
    exact mem_image_of_mem _ (stay p.1 (δ+p.2.val) ⟨by linarith [hp.1],by linarith [hp.2]⟩)
  refine ⟨?_,fun p hp => move p hp,?_⟩
  · intro z
    let p : Slab A a := (z,⟨0,by linarith,ha.le⟩)
    have hz := move p (show p.2.val∈Icc (-r) r from ⟨by change -r≤0; linarith,hr.le⟩)
    have eq : rightCutPoint E.v j p=WorkingCollar.original E.g.boundary a (E.g.boundary.inclusion (j z)) := by
      rw [rightCutPoint,dif_pos (show 0≤p.2.val from le_rfl)]
      change WorkingCollar.original E.g.boundary a (E.v.chart (j z,inwardHalf 0))=_
      rw [inwardHalf_eq_zero le_rfl,E.v.boundary_eq]
    rwa [eq] at hz
  · intro z t ht
    rw [E.marked,E.normal_eq]
    have hv := contains z (δ+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [add_smul] at hv
    convert hv using 1 <;> abel

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.TrimmedBridgeEnd.retained_material,
   ``ExtendibilityPaper.SectionNine.ReversePhysical.TrimmedBridgeEnd.signed_on_annulus] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax}"
