import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import Mathlib.Topology.Order.IntermediateValue

/-! Move a rounded rim while fixing the complement of an arbitrarily
prescribed neighborhood. This identifies the whole source boundary
hypograph, allowing the inner material marking to slide. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def rimHeight (g h : E→ℝ) (t : ℝ) (x : E) := g x+t*(h x-g x)
def belowRim (g : E→ℝ) := {z : E × ℝ | z.2≤g z.1}

private theorem ordered_fibers (F : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hfst : ∀ z,(F z).1=z.1)
    {R : ℝ} (hR : 0<R) (fix : ∀ z, z∉ball 0 R → F z=z) (x : E) :
    StrictMono (fun y : ℝ => (F (x,y)).2) := by
  have c : Continuous (fun y : ℝ => (F (x,y)).2) := continuous_snd.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have i : Injective (fun y : ℝ => (F (x,y)).2) := fun y z he =>
    congrArg Prod.snd (F.injective (Prod.ext ((hfst (x,y)).trans (hfst (x,z)).symm) he))
  rcases c.strictMono_of_inj i with m|m
  · exact m
  · have out (y : ℝ) (hy : R≤y) : (x,y)∉ball 0 R := by
      rw [mem_ball,dist_zero_right,Prod.norm_def,not_lt]
      exact hy.trans ((le_abs_self y).trans (le_max_right ..))
    have h := m (show R<R+1 by linarith)
    dsimp only at h
    rw [fix _ (out _ (by linarith)),fix _ (out _ le_rfl)] at h
    exact False.elim (by change R+1<R at h; linarith)

/-- A finite-dimensional vertical isotopy, supported inside O, follows
every graph point and carries the entire closed side at every time.
The two profiles may have unrelated flat contact at their marked rims. -/
theorem slide_rim (g h : E→ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (K : Set E) (hK : IsCompact K)
    (eq : EqOn h g Kᶜ) (O : Set (E × ℝ)) (ho : IsOpen O)
    (track : ∀ t∈Icc (0:ℝ) 1, ∀ x∈K, (x,rimHeight g h t x)∈O) :
    ∃ F : ℝ → (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
      ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => F z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => (F z.1).symm z.2) ∧
      (∀ x, F 0 x=x) ∧ (∀ t x, x∉O → F t x=x) ∧ (∀ t x,(F t x).1=x.1) ∧
      (∀ t x, StrictMono (fun s : ℝ => (F t (x,s)).2)) ∧
      (∀ t x, F t (x,g x)=(x,rimHeight g h (Real.smoothTransition t) x)) ∧
      ∀ t, F t '' belowRim g=belowRim (rimHeight g h (Real.smoothTransition t)) := by
  let wall (t : ℝ) (x : E) := (x,rimHeight g h t x)
  have cw : Continuous (uncurry wall) := continuous_snd.prodMk ((hg.continuous.comp continuous_snd).add
    (continuous_fst.mul ((hh.continuous.comp continuous_snd).sub (hg.continuous.comp continuous_snd))))
  let S := (uncurry wall) '' (Icc (0:ℝ) 1 ×ˢ K)
  have hs : IsCompact S := (isCompact_Icc.prod hK).image cw
  obtain ⟨R,hR,hB⟩ := hs.isBounded.subset_ball_lt 0 0
  let U := O∩ball 0 R
  obtain ⟨χ,hχ,_,supp,χone⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) (ho.inter isOpen_ball) hs.isClosed
    (show S⊆U from by rintro _ ⟨⟨t,x⟩,ht,rfl⟩; exact ⟨track t ht.1 x ht.2,hB (mem_image_of_mem _ ht)⟩)
  have χzero (z : E × ℝ) (hz : z∉U) : χ z=0 := notMem_support.mp (supp ▸ hz)
  let G (a b : ℝ) (z : E × ℝ) := (z.1,z.2+χ z*((b-a)*(h z.1-g z.1)))
  have sG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (E × ℝ) => G z.1.1 z.1.2 z.2) := by
    unfold G; fun_prop
  have ident (a b : ℝ) (z : E × ℝ) (hz : z∉U) : G a b z=z := by simp [G,χzero _ hz]
  let Z := E ⊕ (Uᶜ : Set (E × ℝ))
  let P (a : ℝ) : Z→E × ℝ := Sum.elim (wall a) Subtype.val
  obtain ⟨F,hF,hF₀,hfst,hp⟩ := realize_increments_preserving Prod.fst G P sG (fun a z => by simp [G])
    R (fun a b x hx => ident _ _ _ (fun hu => (not_lt.mpr hx.le) (by simpa only [mem_ball,dist_zero_right] using hu.2)))
    (fun _ _ _ => rfl) (fun a ha b hb z => by
      cases z with
      | inr z => exact ident _ _ _ z.property
      | inl x =>
        change G a b (wall a x)=wall b x
        refine Prod.ext (show (G a b (wall a x)).1=(wall b x).1 from rfl) ?_
        change rimHeight g h a x+χ (wall a x)*((b-a)*(h x-g x))=rimHeight g h b x
        by_cases hx : x∈K
        · have χw : χ (wall a x)=1 := (χone _).mp (mem_image_of_mem (uncurry wall) (show (a,x)∈Icc (0:ℝ) 1 ×ˢ K from ⟨ha,hx⟩))
          rw [χw]
          unfold rimHeight; ring
        · simp only [eq hx,rimHeight,sub_self,mul_zero,add_zero])
  -- Outside the unit interval the construction uses boundedTime. Its
  -- action on the protected set follows by replacing time with the smooth clock.
  let A (t : ℝ) := F (Real.smoothTransition t)
  have hA : ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => A z.1 z.2) :=
    hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have stationary (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : E × ℝ) (hx : x∉U) : F t x=x :=
    hp t ht (.inr ⟨x,hx⟩)
  have graphs (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : E) : F t (x,g x)=wall t x := by
    have hw := hp t ht (.inl x)
    change F t (wall 0 x)=wall t x at hw; simpa [wall,rimHeight] using hw
  have clock (t : ℝ) : Real.smoothTransition t∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have order (t : ℝ) (x : E) := ordered_fibers (A t) (hfst _) hR (fun z hz => stationary _ (clock t) z (fun h => hz h.2)) x
  refine ⟨A,hA,Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family A hA,fun x => by simpa [A] using hF₀ x,
    fun t x hx => stationary _ (clock t) _ (fun hu => hx hu.1),fun t => hfst _,order,fun t => graphs _ (clock t),?_⟩
  intro t
  ext y
  obtain ⟨z,rfl⟩ := (A t).surjective y
  change A t z∈(A t) '' belowRim g ↔ A t z∈belowRim (rimHeight g h (Real.smoothTransition t))
  rw [(show Injective (A t : (E × ℝ)→E × ℝ) from (A t).injective).mem_set_image]
  change z.2≤g z.1 ↔ (A t z).2≤rimHeight g h (Real.smoothTransition t) (A t z).1
  rw [show (A t z).1=z.1 from hfst _ _]
  have m := order t z.1
  have ht : (A t (z.1,g z.1)).2=rimHeight g h (Real.smoothTransition t) z.1 := congrArg Prod.snd (graphs _ (clock t) z.1)
  rw [←ht]
  exact m.le_iff_le.symm

end ExtendibilityPaper.SectionNine.BridgeFrame
