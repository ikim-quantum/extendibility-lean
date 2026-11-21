import ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity

/-! A uniform strip on a compact part of a sheet, using only local
injectivity in its parent and injectivity of the selected zero section. -/
open Set Topology Filter Function
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity
theorem compact_component_strip {P N X Y : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [TopologicalSpace N] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (T : P → N × ℝ → Y) (j : X → N) (hj : Continuous j) (hji : Injective j)
    (hc : Continuous (fun z : (P × N) × ℝ => T z.1.1 (z.1.2,z.2)))
    (base : ∀ p, Injective (fun x => T p (j x,0)))
    (loc : ∀ p x, ∃ V, IsOpen V ∧ (j x,(0:ℝ))∈V ∧ ∀ᶠ q in 𝓝 p, InjOn (T q) V) :
    ∃ r : ℝ, 0<r ∧ ∀ p, InjOn (fun z : X × ℝ => T p (j z.1,z.2)) (univ ×ˢ Ioo (-r) r) := by
  let S (p : P) (z : X × ℝ) := T p (j z.1,z.2)
  have hs : Continuous (totalMap S) := continuous_fst.fst.prodMk
    (hc.comp ((continuous_fst.fst.prodMk (hj.comp continuous_fst.snd)).prodMk continuous_snd))
  obtain ⟨r,hr,_,strip⟩ := exists_uniform_slice_strip (isCompact_univ : IsCompact (univ : Set P)) S
    (fun _ _ _ => hs.continuousAt) (fun t _ => base t) (by
      intro t _ n
      obtain ⟨V,vo,hv,hi⟩ := loc t n
      let W := {q : P | InjOn (T q) V}
      have hW : W∈𝓝 t := hi
      let U := (fun z : (P × X) × ℝ => z.1.1) ⁻¹' W ∩ (fun z : (P × X) × ℝ => (j z.1.2,z.2)) ⁻¹' V
      have nh : U∈𝓝 ((t,n),(0:ℝ)) := inter_mem (continuous_fst.fst.continuousAt hW)
        (((hj.comp continuous_fst.snd).prodMk continuous_snd).continuousAt (vo.mem_nhds hv))
      refine ⟨U,nh,?_⟩
      rintro ⟨⟨p,x⟩,a⟩ ⟨hp,hx⟩ ⟨⟨q,y⟩,b⟩ ⟨_,hy⟩ e
      have ep : p=q := congrArg Prod.fst e
      subst q
      have eq : (j x,a)=(j y,b) := hp hx hy (congrArg Prod.snd e)
      rcases Prod.mk.inj eq with ⟨ex,rfl⟩
      obtain rfl := hji ex
      rfl)
  exact ⟨r,hr,fun p => strip p (mem_univ _)⟩
end ExtendibilityPaper.SectionNine.BridgeFrame
