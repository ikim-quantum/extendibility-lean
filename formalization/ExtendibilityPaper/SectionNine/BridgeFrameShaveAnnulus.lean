import ExtendibilityPaper.SectionNine.BridgeFrameSlidingRim
import ExtendibilityPaper.SectionNine.BridgeFramePrecomposeCaps

/-! Shave a disk-shaped pad from an annulus into the material tube.
The physical immersion and its outer disk remain fixed, along with the
entire outer half of the annular collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

def annularCoords (z : RoundAnnulus.Source d) : Ambient d × ℝ := (z.1.val,z.2.val)

theorem annularCoords_smooth : ContMDiff (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) ∞ (annularCoords (d:=d)) := by
  have sm := ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d)
  exact (((RoundBall.contMDiff_boundary_coe d).comp contMDiff_fst).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).comp sm

theorem annularCoords_regular (z : RoundAnnulus.Source d) :
    Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) annularCoords z) := by
  let p (x : Ambient d × ℝ) := (0:Ambient d)+(2-1*x.2) • x.1
  have sm : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have eq : p ∘ annularCoords=RoundAnnulus.physicalMap d 0 2 1 := rfl
  have D := mfderiv_comp z (sm.contMDiff.mdifferentiableAt (by simp)) (annularCoords_smooth.mdifferentiableAt (by simp))
  rw [eq] at D
  intro v w h
  apply RoundAnnulus.physicalMap_derivative_injective_half d 0 2 1 (by norm_num) (by norm_num) z
  rw [D]; exact congrArg (mfderiv 𝓘(ℝ,Ambient d × ℝ) (𝓡 d) p _) h

private theorem annularCoords_injective : Injective (annularCoords (d:=d)) :=
  fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

structure AnnularShaving (h : Ambient d→ℝ) (cut : ℝ := 1/2) where
  cut_le_one : cut≤1
  map : ℝ → RoundAnnulus.Source d → RoundAnnulus.Source d
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry map)
  regular : ∀ t z, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (map t) z)
  embedded : ∀ t, Injective (map t)
  start : ∀ z, map 0 z=z
  outer_collar : ∀ t z, cut≤z.2.val → map t z=z
  inner_face : ∀ t n, (map t (n,0)).1=n ∧ (map t (n,0)).2.val=Real.smoothTransition t*h n.val
  occupied : ∀ t, range (map t)={z | Real.smoothTransition t*h z.1.val≤z.2.val}

theorem shave_annular_coordinates_below (h : Ambient d→ℝ) (hs : ContDiff ℝ ∞ h)
    (K : Set (Ambient d)) (hc : IsCompact K) (supp : EqOn h (fun _ => 0) Kᶜ)
    {B cut : ℝ} (hB : B<cut) (hcut : cut≤1) (bounds : ∀ x, 0≤h x ∧ h x≤B) : Nonempty (AnnularShaving h cut) := by
  let O := {z : Ambient d × ℝ | z.2<cut}
  obtain ⟨F,hF,_,h₀,fix,fst,mono,hit,_⟩ := slide_rim (fun _ => 0) h contDiff_const hs K hc supp O
    (isOpen_lt continuous_snd continuous_const) (fun t ht x _ => by change 0+t*(h x-0)<cut; nlinarith [mul_le_mul_of_nonneg_right ht.2 (bounds x).1,(bounds x).2])
  have start (t : ℝ) (x : Ambient d) : (F t (x,0)).2=Real.smoothTransition t*h x := by
    simpa [rimHeight] using congrArg Prod.snd (hit t x)
  have outer (t : ℝ) (x : Ambient d) {s : ℝ} (h : cut≤ s) : F t (x,s)=(x,s) := fix _ _ (not_lt.mpr h)
  have mem (t : ℝ) (z : RoundAnnulus.Source d) : (F t (annularCoords z)).2∈Icc (0:ℝ) 1 := by
    constructor
    · exact (mul_nonneg (Real.smoothTransition.nonneg _) (bounds _).1).trans
        ((start t z.1.val) ▸ (mono t z.1.val).monotone z.2.property.1)
    · exact ((mono t z.1.val).monotone z.2.property.2).trans (le_of_eq (congrArg Prod.snd (outer t z.1.val hcut)))
  let D (t : ℝ) (z : RoundAnnulus.Source d) : RoundAnnulus.Source d := (z.1,⟨_,mem t z⟩)
  have phys (t : ℝ) (z : RoundAnnulus.Source d) : annularCoords (D t z)=F t (annularCoords z) := Prod.ext (fst t (annularCoords z)).symm rfl
  have smoothD : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry D) := by
    let I := 𝓘(ℝ,ℝ).prod (𝓡∂ d)
    have coords : ContMDiff I 𝓘(ℝ,Ambient d × ℝ) ∞ (fun z : ℝ × RoundAnnulus.Source d => F z.1 (annularCoords z.2)) :=
      hF.contMDiff.comp (contMDiff_fst.prodMk_space (annularCoords_smooth.comp contMDiff_snd))
    have angular : ContMDiff I (𝓡 (d-1)) ∞ (fun z : ℝ × RoundAnnulus.Source d => z.2.1) :=
      contMDiff_fst.comp ((ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d)).comp contMDiff_snd)
    have depth : ContMDiff I (𝓡∂ 1) ∞ (fun z : ℝ × RoundAnnulus.Source d => (D z.1 z.2).2) :=
      contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨(continuous_snd.comp coords.continuous).subtype_mk _,contDiff_snd.contMDiff.comp coords⟩
    exact (ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp (angular.prodMk depth)
  refine ⟨⟨hcut,D,smoothD,fun t z => ?_,fun t x y he => annularCoords_injective ((F t).injective
    ((phys _ _).symm.trans ((congrArg annularCoords he).trans (phys _ _)))),
    fun z => annularCoords_injective ((phys 0 z).trans (h₀ _)),
    fun t z hz => annularCoords_injective ((phys t z).trans (outer t z.1.val hz)),
    fun t n => ⟨rfl,start t n.val⟩,fun t => ?_⟩⟩
  · have sd : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (D t) := smoothD.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
    have eq : annularCoords ∘ D t=(F t) ∘ annularCoords := funext (phys t)
    have L := mfderiv_comp z (annularCoords_smooth.mdifferentiableAt (by simp)) (sd.mdifferentiableAt (by simp))
    have R := mfderiv_comp z ((F t).contMDiff.mdifferentiableAt (by simp)) (annularCoords_smooth.mdifferentiableAt (by simp))
    rw [eq,R] at L
    intro u v h
    apply annularCoords_regular z
    apply ((F t).mfderivToContinuousLinearEquiv (by simp) _).injective
    change ((mfderiv 𝓘(ℝ,Ambient d × ℝ) 𝓘(ℝ,Ambient d × ℝ) (F t) _).comp (mfderiv (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) annularCoords z)) u=((mfderiv 𝓘(ℝ,Ambient d × ℝ) 𝓘(ℝ,Ambient d × ℝ) (F t) _).comp (mfderiv (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) annularCoords z)) v
    rw [L]; exact congrArg (mfderiv (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) annularCoords _) h
  · ext z; constructor
    · rintro ⟨y,rfl⟩
      change Real.smoothTransition t*h y.1.val≤(F t (annularCoords y)).2
      rw [←start]; exact (mono t y.1.val).monotone y.2.property.1
    · intro hz
      let y := (F t).symm (annularCoords z)
      have fy : F t y=annularCoords z := (F t).apply_symm_apply _
      have y₁ : y.1=z.1.val := (fst t y).symm.trans (congrArg Prod.fst fy)
      have yy : F t (z.1.val,y.2)=annularCoords z := (congrArg (F t) (show (z.1.val,y.2)=y from Prod.ext y₁.symm rfl)).trans fy
      have y₂ : y.2∈Icc (0:ℝ) 1 := by
        constructor
        · apply (mono t z.1.val).le_iff_le.mp; change (F t (z.1.val,0)).2≤(F t (z.1.val,y.2)).2; rw [start,yy]; exact hz
        · apply (mono t z.1.val).le_iff_le.mp; change (F t (z.1.val,y.2)).2≤(F t (z.1.val,1)).2
          rw [yy,outer _ _ hcut]; exact z.2.property.2
      exact ⟨(z.1,⟨y.2,y₂⟩),annularCoords_injective ((phys _ _).trans yy)⟩

theorem shave_annular_coordinates (h : Ambient d→ℝ) (hs : ContDiff ℝ ∞ h)
    (K : Set (Ambient d)) (hc : IsCompact K) (supp : EqOn h (fun _ => 0) Kᶜ)
    (bounds : ∀ x, 0≤h x ∧ h x≤1/4) : Nonempty (AnnularShaving h) :=
  shave_annular_coordinates_below h hs K hc supp (by norm_num : (1:ℝ)/4<1/2) (by norm_num) bounds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

def AnnularShaving.endAt {h : Ambient d→ℝ} {cut : ℝ} (D : AnnularShaving h cut) (a : MarkedAnnularEnd f) (t : ℝ) : MarkedAnnularEnd f := by
  let sm : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (D.map t) := D.smooth.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
  let A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
    ⟨a.annulus.boundary,⟨a.annulus.map ∘ D.map t,a.annulus.map.contMDiff.comp sm⟩,fun x => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (a.annulus.map ∘ D.map t) x)
      rw [mfderiv_comp x (a.annulus.map.contMDiff.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))]
      exact (a.annulus.differential_injective _).comp (D.regular _ _)⟩
  refine ⟨A,a.embedded.comp (D.embedded t),a.mark.comp ⟨D.map t,sm.continuous⟩,fun z => a.physical _,a.outer,?_,?_⟩
  · rintro _ ⟨z,rfl⟩; exact a.contained (mem_range_self _)
  · rw [a.outer_face]; apply congrArg range; funext n
    change a.annulus.map (n,1)=a.annulus.map (D.map t (n,1))
    rw [D.outer_collar t _ D.cut_le_one]

@[simp] theorem AnnularShaving.same_filling {h : Ambient d→ℝ} {cut : ℝ} (D : AnnularShaving h cut) (a : MarkedAnnularEnd f) (t : ℝ) :
    (D.endAt a t).outer=a.outer := rfl

theorem AnnularShaving.protected_collar {h : Ambient d→ℝ} {cut : ℝ} (D : AnnularShaving h cut) (a : MarkedAnnularEnd f) (t : ℝ)
    (z : RoundAnnulus.Source d) (hz : cut≤z.2.val) : (D.endAt a t).mark z=a.mark z :=
  congrArg a.mark (D.outer_collar t z hz)

end ExtendibilityPaper.SectionNine.BridgeFrame
