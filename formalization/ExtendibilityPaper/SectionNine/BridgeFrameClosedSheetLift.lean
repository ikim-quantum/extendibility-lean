import ExtendibilityPaper.SectionNine.BridgeFrameMaterialPinchLift

/-! Lift coordinate motions through each of the original compact material
sheets and paste the lifts over the attaching faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

structure CoordinateSheetLift (S : Set X) (f : X → Y) (G : ℝ → Y → Y) where
  map : ℝ → X → X
  continuous : ContinuousOn (uncurry map) ((univ : Set ℝ) ×ˢ S)
  stays : ∀ t, MapsTo (map t) S S
  realize : ∀ t x, x∈S → f (map t x)=G t (f x)

theorem lift_closed_sheet {S : Set X} {f : X → Y} (hc : IsClosed S) (hf : ContinuousOn f S) (hi : InjOn f S)
    (G : ℝ → Y → Y) (hg : Continuous (uncurry G)) (maps : ∀ t, MapsTo (G t) (f '' S) (f '' S)) :
    Nonempty (CoordinateSheetLift S f G) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  let e := Equiv.Set.imageOfInjOn f S hi
  have he : Continuous (e : S → f '' S) := (continuousOn_iff_continuous_restrict.mp hf).subtype_mk _
  let A := he.homeoOfEquivCompactToT2
  let K (t : ℝ) (x : X) := if hx : x∈S then (A.symm ⟨G t (f x),maps t (mem_image_of_mem _ hx)⟩).val else x
  refine ⟨⟨K,?_,fun t x hx => by simp only [K,dite_eq_left hx]; exact Subtype.property _,fun t x hx => ?_⟩⟩
  · let T := (univ : Set ℝ) ×ˢ S
    apply continuousOn_iff_continuous_restrict.mpr
    let map (x : T) : f '' S := ⟨G x.val.1 (f x.val.2),maps _ (mem_image_of_mem _ x.property.2)⟩
    have co : Continuous (fun x : T => (⟨x.val.2,x.property.2⟩ : S)) := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have cm : Continuous map := (hg.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuousOn_iff_continuous_restrict.mp hf).comp co))).subtype_mk _
    apply (continuous_subtype_val.comp (A.symm.continuous.comp cm)).congr
    intro x; simp [K,uncurry,map,x.property.2]
  · let y : f '' S := ⟨_,maps t (mem_image_of_mem _ hx)⟩
    have h := congrArg Subtype.val (A.apply_symm_apply y)
    change f (A.symm y).val=G t (f x) at h
    simpa only [K,dite_eq_left hx] using h

variable {F D T : Set X} {f : X → Y} {H J : ℝ → Y → Y}

theorem CoordinateSheetLift.surjOn (K : CoordinateSheetLift F f H) (hi : InjOn f F)
    (t : ℝ) (onto : H t '' (f '' F)=f '' F) : SurjOn (K.map t) F F := by
  intro x hx
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := (show f x∈H t '' (f '' F) from by rw [onto]; exact mem_image_of_mem f hx)
  exact ⟨y,hy,hi (K.stays _ hy) hx ((K.realize _ _ hy).trans he)⟩

theorem paste_closed_sheet_lifts (hF : IsClosed F) (hD : IsClosed D) (hT : IsClosed T)
    (dis : Disjoint F D) (cover : ∀ x, x∈F ∨ x∈D ∨ x∈T)
    (L R K : ℝ → X → X) (hL : ContinuousOn (uncurry L) ((univ : Set ℝ) ×ˢ F))
    (hR : ContinuousOn (uncurry R) ((univ : Set ℝ) ×ˢ D)) (hK : ContinuousOn (uncurry K) ((univ : Set ℝ) ×ˢ T))
    (eqL : ∀ t x, x∈F∩T → K t x=L t x) (eqR : ∀ t x, x∈D∩T → K t x=R t x) :
    ∃ P : ℝ → X → X, Continuous (uncurry P) ∧ (∀ t, EqOn (P t) (L t) F) ∧
      (∀ t, EqOn (P t) (R t) D) ∧ ∀ t, EqOn (P t) (K t) T := by
  classical
  let P (t : ℝ) (x : X) := if x∈T then K t x else if x∈F then L t x else R t x
  have lf (t) : EqOn (P t) (L t) F := fun x hx => by
    by_cases h : x∈T
    · simp [P,h,eqL t x ⟨hx,h⟩]
    · simp [P,h,hx]
  have rf (t) : EqOn (P t) (R t) D := fun x hx => by
    by_cases h : x∈T
    · simp [P,h,eqR t x ⟨hx,h⟩]
    · simp [P,h,disjoint_left.mp dis.symm hx]
  have tf (t) : EqOn (P t) (K t) T := fun x hx => by simp [P,hx]
  have cl : ContinuousOn (uncurry P) ((univ : Set ℝ) ×ˢ F) := hL.congr (fun x hx => lf _ hx.2)
  have cr : ContinuousOn (uncurry P) ((univ : Set ℝ) ×ˢ D) := hR.congr (fun x hx => rf _ hx.2)
  have ct : ContinuousOn (uncurry P) ((univ : Set ℝ) ×ˢ T) := hK.congr (fun x hx => tf _ hx.2)
  have un : ((univ : Set ℝ) ×ˢ F) ∪ (univ ×ˢ D) ∪ (univ ×ˢ T)=univ := eq_univ_iff_forall.mpr (fun z => by
    rcases cover z.2 with h|h|h
    · exact .inl (.inl ⟨mem_univ _,h⟩)
    · exact .inl (.inr ⟨mem_univ _,h⟩)
    · exact .inr ⟨mem_univ _,h⟩)
  exact ⟨P,continuousOn_univ.mp (un ▸ (cl.union_of_isClosed cr (isClosed_univ.prod hF)
    (isClosed_univ.prod hD)).union_of_isClosed ct ((isClosed_univ.prod hF).union (isClosed_univ.prod hD))
    (isClosed_univ.prod hT)),lf,rf,tf⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
