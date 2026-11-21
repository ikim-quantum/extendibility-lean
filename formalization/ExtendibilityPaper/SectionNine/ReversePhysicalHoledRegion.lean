import ExtendibilityPaper.SectionNine.ReversePhysicalInwardCollar
import ExtendibilityPaper.SectionNine.ReversePhysicalReference

/-! One-sided reach on the retained side of the inner hole suffices at
the original physical scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry SmoothHoledBall
variable {d : ℕ} [NeZero d]

private theorem one_sided_normalMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E→ℝ} (hg : ContDiff ℝ ∞ g)
    {w L r : ℝ} {c : E} (hL : 0<L) (hhole : {z | g z≤w}⊆ball c L)
    (hreg : ∀z : {z : E | g z=w}, 0<‖fderiv ℝ g z.val‖)
    (hr : 0<r) (hrL : 2*r≤L)
    (hdepth : {z | g z=w}⊆closedBall c (L-2*(2*r)))
    (hInnerTube : InjOn (NormalTube.normalMap (fun z : {z : E | g z=w} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Icc 0 r)) :
    InjOn (NormalTube.normalMap (fun z : {z : E | definingFunction g w c L z=0} => z.val)
      (fun z => SmoothLevel.normal (definingFunction g w c L) z.val))
      (univ ×ˢ Icc (-r) 0) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  have hx : x.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact x.property
  have hy : y.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact y.property
  have hnear : dist x.val y.val < 2*(2*r) := normal_collision_dist_lt
    (SmoothLevel.norm_normal _ (norm_fderiv_pos_zero hg hL hhole hreg x))
    (SmoothLevel.norm_normal _ (norm_fderiv_pos_zero hg hL hhole hreg y))
    (by rw [abs_of_nonpos ht.2]; linarith [ht.1]) (by rw [abs_of_nonpos hs.2]; linarith [hs.1]) he
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have he' : NormalTube.normalMap (fun z : {z : E | g z = w} => z.val)
        (fun z => SmoothLevel.normal g z.val) (⟨x.val,hx⟩,-t) =
      NormalTube.normalMap (fun z : {z : E | g z = w} => z.val)
        (fun z => SmoothLevel.normal g z.val) (⟨y.val,hy⟩,-s) := by
      simpa only [NormalTube.normalMap,normal_inner hg hL hhole hx,
        normal_inner hg hL hhole hy,smul_neg,neg_smul] using he
    have heq := hInnerTube (x₁ := (⟨x.val,hx⟩,-t)) (x₂ := (⟨y.val,hy⟩,-s))
      ⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩
      ⟨mem_univ _,by constructor <;> linarith [hs.1,hs.2]⟩ he'
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : {z : E | g z = w} × ℝ => z.1.val) heq
    · have hts := congrArg Prod.snd heq
      exact neg_injective hts
  · exact (not_lt_of_ge (inner_sphere_separated hdepth hx hy) hnear).elim
  · have hfar := inner_sphere_separated hdepth hy hx
    rw [dist_comm] at hfar
    exact (not_lt_of_ge hfar hnear).elim
  · have he' : NormalTube.normalMap (fun z : sphere c L => z.val)
        (fun z => L⁻¹ • (z.val-c)) (⟨x.val,hx⟩,t) =
      NormalTube.normalMap (fun z : sphere c L => z.val)
        (fun z => L⁻¹ • (z.val-c)) (⟨y.val,hy⟩,s) := by
      simpa only [NormalTube.normalMap,normal_outer hg hL hhole hx,
        normal_outer hg hL hhole hy] using he
    have heq := sphere_normalMap_injOn hL hrL
      (x₁ := (⟨x.val,hx⟩,t)) (x₂ := (⟨y.val,hy⟩,s)) ⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩
        ⟨mem_univ _,by constructor <;> linarith [hs.1,hs.2]⟩ he'
    exact Prod.ext (Subtype.ext (congrArg (fun z : sphere c L × ℝ => z.1.val) heq))
      (congrArg (fun z : sphere c L × ℝ => z.2) heq)


omit [NeZero d] in
private theorem inward_mem {f : Ambient d→ℝ} (hf : ContDiff ℝ ∞ f) {a R : ℝ}
    (hR : 0<R) (reg : ∀z : {z : Ambient d | f z=a},0<‖fderiv ℝ f z.val‖)
    (hi : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | f z=a} => z.val)
      (fun z => SmoothLevel.normal f z.val)) (univ ×ˢ Icc (-R) 0))
    (n : {z : Ambient d | f z=a}) (t : ℝ) (ht : t∈Icc 0 R) :
    f (n.val-t • SmoothLevel.normal f n.val)≤a := by
  obtain he | hp := ht.1.eq_or_lt
  · subst t; simpa using n.property.le
  have h := SmoothLevel.value_lt_of_hasDerivAt_pos_of_no_return
    (h:=fun u : ℝ => f (n.val+u • SmoothLevel.normal f n.val))
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    (SmoothLevel.hasDerivAt_normal_offset hf (reg n)) (reg n) (neg_lt_zero.mpr hp) (by
      intro u hu he
      have hz : f (n.val+u • SmoothLevel.normal f n.val)=a := by
        simpa only [zero_smul,add_zero,(show f n.val=a from n.property)] using he
      let z : {z : Ambient d | f z=a} := ⟨_,hz⟩
      have eq := hi (x₁:=(n,u)) (x₂:=(z,0))
        ⟨trivial,by constructor <;> linarith [hu.1,hu.2,ht.2]⟩ ⟨trivial,by simp [hR.le]⟩
        (by simp [NormalTube.normalMap,z])
      exact hu.2.ne (congrArg Prod.snd eq))
  simpa only [neg_smul,←sub_eq_add_neg,zero_smul,sub_zero,add_zero,
    (show f n.val=a from n.property)] using h.le

/-- The native holed region is tame at width Q from the physical
one-sided reach of the hole, its curvature, and an enclosing buffer.
The normal strip inside the hole is unrestricted. -/
theorem isTame_of_outward_hole_strip {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g)
    {a L Q r : ℝ} {c : Ambient d} (hL : 0<L) (hhole : {z | g z≤a}⊆ball c L)
    (reg : ∀z : {z : Ambient d | g z=a},0<‖fderiv ℝ g z.val‖)
    (hQ : 0<Q) (hQr : Q<r) (hrL : 2*r≤L)
    (hdepth : {z | g z=a}⊆closedBall c (L-4*r))
    (hi : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=a} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Icc 0 r))
    (hshape : ∀z : Ambient d, g z=a → ∀v : Ambient d, fderiv ℝ g z v=0 →
      Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖) :
    letI := sourceChartedSpace hg hL hhole reg
    letI := boundaryChartedSpace hg hL hhole reg
    (immersedRegion hg hL hhole reg).IsTame Q := by
  classical
  let := sourceChartedSpace hg hL hhole reg
  let := boundaryChartedSpace hg hL hhole reg
  let := source_isManifold hg hL hhole reg
  let := boundary_isManifold hg hL hhole reg
  let : CompactSpace (Boundary g a c L) := isCompact_iff_compactSpace.mp (isCompact_zero_level hg hL hhole)
  let f := immersedRegion hg hL hhole reg
  let ν := unitNormal hg hL hhole reg
  let B := Boundary g a c L
  let φ := definingFunction g a c L
  have hφ := contDiff_definingFunction hg a c L
  have hregφ := norm_fderiv_pos_zero hg hL hhole reg
  have hr := hQ.trans hQr
  have hn := one_sided_normalMap hg hL hhole reg hr hrL
    (by simpa only [show 2*(2*r)=4*r by ring] using hdepth) hi
  let T (p : B×ℝ) := p.1.val-p.2 • SmoothLevel.normal φ p.1.val
  let F (p : B×ℝ) : Source g a c L := if h : φ (T p)≤0 then ⟨T p,h⟩ else f.boundary.inclusion p.1
  have hval (n : B) (t : ℝ) (ht : t∈Icc 0 r) : (F (n,t)).val=T (n,t) := by
    have h := inward_mem hφ hr hregφ hn n t ht
    simp [F,show φ (T (n,t))≤0 from h]
  have hT : ContMDiff ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ T :=
    (f.boundaryMap.contMDiff.comp contMDiff_fst).sub
      (contMDiff_snd.smul (ν.map.contMDiff.comp contMDiff_fst))
  have hF : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ F (univ ×ˢ Icc 0 r) := by
    have hco : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞
        (fun p => (F p).val) (univ ×ˢ Icc 0 r) :=
      hT.contMDiffOn.congr (fun p hp => hval p.1 p.2 hp.2)
    exact fun p hp => SmoothSublevel.contMDiffWithinAt_sublevel_of_coe hφ hregφ (hco p hp)
  obtain ⟨b,hb,hbL,hdep,htube,hcurv⟩ := exists_normal_geometry_lt hg hL hhole reg hL
  have hshape' (z : Ambient d) (hz : g z=a) (v : Ambient d) (_ : fderiv ℝ g z v=0) :
      b*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖ := by
    calc _ ≤ b*(‖fderiv ℝ (SmoothLevel.normal g) z‖*‖v‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm _) hb.le
         _ ≤ _ := by
           rw [←mul_assoc]
           exact mul_le_of_le_one_left (norm_nonneg _) (hcurv z hz)
  let u := normalCollar hg hL hhole reg hb (hbL.le.trans (min_le_right ..)) hdep htube hshape'
  have hc := curvatureBound hg hL hhole reg hQ.le (by linarith : Q≤L) hshape
  refine ⟨hQ,ν,hc,exists_collar_of_inward_rays u hb Subtype.val_injective hr hQ hQr le_rfl hc F hF ?_ hval⟩
  rintro ⟨n,t⟩ ⟨_,ht⟩ ⟨m,s⟩ ⟨_,hs⟩ he
  have h := hn (x₁:=(n,-t)) (x₂:=(m,-s))
    ⟨trivial,by constructor <;> linarith [ht.1,ht.2]⟩ ⟨trivial,by constructor <;> linarith [hs.1,hs.2]⟩ (by
      change n.val-t • SmoothLevel.normal φ n.val=m.val-s • SmoothLevel.normal φ m.val at he
      simpa only [NormalTube.normalMap,neg_smul,←sub_eq_add_neg] using he)
  have hang := congrArg (fun z : B×ℝ => z.1) h
  have hd := congrArg (fun z : B×ℝ => z.2) h
  exact Prod.ext hang (neg_injective hd)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.isTame_of_outward_hole_strip do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
