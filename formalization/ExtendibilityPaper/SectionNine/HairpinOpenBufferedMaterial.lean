import ExtendibilityPaper.SectionNine.HairpinFixedBridgeMaterial

/-! # A uniform physical buffer beyond the unrounded hairpin window

The same local material inverse can be centered at nearby material points.
Halving the buffer therefore covers an open material neighborhood of the
entire closed window and keeps the sheet at the center of every inverse. -/
noncomputable section
open Set Metric Function Filter Topology
namespace ExtendibilityPaper.SectionNine.GlobalSeed
variable {Q V : Type*} [TopologicalSpace Q] [MetricSpace V] (π : Q → V)

/-- An inverse of the physical projection through the indicated material point. -/
def BufferedAt (q : Q) (r : ℝ) (hr : 0≤r) : Prop :=
  ∃ s : C(closedBall (π q) r,Q), (∀ v, π (s v)=v.val) ∧ s ⟨π q,mem_closedBall_self hr⟩=q

theorem bufferedAt_half_nearby (cπ : Continuous π) (lπ : IsLocallyInjective π)
    {q : Q} {r : ℝ} (hr : 0<r) (h : BufferedAt π q r hr.le) :
    ∀ᶠ z in 𝓝 q, BufferedAt π z (r/2) (half_pos hr).le := by
  obtain ⟨s,inv,center⟩ := h
  obtain ⟨U,op,hq,one⟩ := lπ q
  let B := π ⁻¹' ball (π q) (r/2)
  have ob : IsOpen B := isOpen_ball.preimage cπ
  have qb : q∈B := mem_ball_self (half_pos hr)
  let read (z : B) : closedBall (π q) r :=
    ⟨π z.val,mem_closedBall.mpr ((mem_ball.mp z.property).le.trans (half_le_self hr.le))⟩
  have cr : Continuous read := (cπ.comp continuous_subtype_val).subtype_mk _
  let W := Subtype.val '' ((s ∘ read) ⁻¹' U)
  have ow : IsOpen W := ob.isOpenMap_subtype_val _ (op.preimage (s.continuous.comp cr))
  have qw : q∈W := ⟨⟨q,qb⟩,show s (read ⟨q,qb⟩)∈U from center.symm ▸ hq,rfl⟩
  filter_upwards [ow.mem_nhds qw,op.mem_nhds hq] with z hz inU
  obtain ⟨b,hb,rfl⟩ := hz
  let recenter (v : closedBall (π b.val) (r/2)) : closedBall (π q) r := by
    refine ⟨v.val,mem_closedBall.mpr ?_⟩
    have a := mem_closedBall.mp v.property
    have c := mem_ball.mp b.property
    linarith [dist_triangle v.val (π b.val) (π q)]
  have cont : Continuous recenter := continuous_subtype_val.subtype_mk _
  refine ⟨⟨s ∘ recenter,s.continuous.comp cont⟩,fun z => inv _,?_⟩
  exact one hb inU (inv (read b))

end ExtendibilityPaper.SectionNine.GlobalSeed
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open GlobalSeed
variable {d : ℕ} (S : BridgeShape d)

theorem exists_open_buffered_window (localShape : IsLocallyInjective S.shapeMap) :
    ∃ η : ℝ, ∃ hη : 0<η, ∃ U : Set S.Material, IsOpen U ∧ S.window⊆U ∧
      ∀ z∈U, BufferedAt S.shapeMap z η hη.le := by
  obtain ⟨r,hr,buf⟩ := S.exists_window_buffer
  let η := r/2
  have pos : 0<η := half_pos hr
  let G := {z | BufferedAt S.shapeMap z η pos.le}
  refine ⟨η,pos,interior G,isOpen_interior,?_,fun _ h => (interior_subset (s:=G)) h⟩
  intro z hz
  exact mem_interior_iff_mem_nhds.mpr
    (bufferedAt_half_nearby S.shapeMap S.continuous_shapeMap localShape hr (buf z hz))

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_open_buffered_window
