import ExtendibilityPaper.SectionNine.BridgeFrameMaterialStraight
import ExtendibilityPaper.SectionNine.BridgeFrameSheetMatch

/-! Physical sheet and incidence comparison for the protected affine
terminal tube obtained from two different material bridge sources. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual compact material sheets carried inside the open source charts. -/
structure HandlePieces (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V) where
  left : Set M
  right : Set M
  tube : Set M
  closed_left : IsClosed left
  closed_right : IsClosed right
  closed_tube : IsClosed tube
  cover : ∀ x, x∈left ∨ x∈right ∨ x∈tube
  in_left : left⊆C.left
  in_right : right⊆C.right
  dense_neck : tube⊆closure (tube∩C.neck)
  continuous_tube : ContinuousOn C.chart tube
  left_embedded : InjOn f.map left
  right_embedded : InjOn f.map right
  tube_chart : InjOn C.chart tube

namespace HandlePieces
variable {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
def piece (S : HandlePieces f C) : Fin 3 → Set M := ![S.left,S.right,S.tube]
theorem closed_piece (S : HandlePieces f C) (i : Fin 3) : IsClosed (S.piece i) := by
  fin_cases i <;> first | exact S.closed_left | exact S.closed_right | exact S.closed_tube
theorem covers (S : HandlePieces f C) (x : M) : ∃ i, x∈S.piece i := by
  rcases S.cover x with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
theorem disjoint_ends (S : HandlePieces f C) : Disjoint S.left S.right :=
  C.disjoint.mono S.in_left S.in_right
end HandlePieces

def terminalTube {g : ℝ × V → Ambient d} (P : AffinePorts g) (k : ℝ) (v : V) (T : ℝ) (z : ℝ × V) :=
  g 0+P.first (compress k z)+(weight (P.width/3) (2*P.width/3) z.1*T) • P.first (0,v)

/-- Every terminal tube is embedded on the whole coordinate space. -/
theorem terminalTube_injective {g : ℝ × V → Ambient d} (P : AffinePorts g) {k : ℝ} (hk : k≠0) (v : V) (T : ℝ) :
    Injective (terminalTube P k v T) := by
  let w (s : ℝ) := weight (P.width/3) (2*P.width/3) s*T
  have he (x : ℝ × V) : terminalTube P k v T x=g 0+P.first (x.1,k • x.2+w x.1 • v) := by
    change g 0+P.first (compress k x)+w x.1 • P.first (0,v)=_
    rw [add_assoc,←map_smul,←map_add]
    congr 2
    ext <;> simp [compress]
  rintro ⟨s,x⟩ ⟨t,y⟩ hh
  rw [he,he] at hh
  have h := P.first.injective (add_left_cancel hh)
  obtain ⟨rfl,h'⟩ := Prod.mk.inj h
  exact Prod.ext rfl ((smul_right_injective _ hk) (add_right_cancel h'))

variable {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
  {g : ℝ × V → Ambient d} {P : AffinePorts g} {k δ : ℝ} {F D : Set (Ambient d)}

/-- If the neck chart is open only on the interior of the cylinder,
its exact terminal formula extends to the two closed attaching faces. -/
theorem terminal_on_closed_tube (m : StraightenedHandle f C P k F D δ) (S : HandlePieces f C) :
    EqOn (m.path 1).map (terminalTube P k m.vector m.length ∘ C.chart) S.tube := by
  have cont : Continuous (terminalTube P k m.vector m.length) := by unfold terminalTube compress weight; fun_prop
  exact (show EqOn (m.path 1).map (terminalTube P k m.vector m.length ∘ C.chart) (S.tube∩C.neck) from
    fun _ hx => m.endpoint _ hx.2).of_subset_closure (m.path 1).map.contMDiff.continuous.continuousOn
      (cont.comp_continuousOn S.continuous_tube) inter_subset_left S.dense_neck

theorem terminal_piece_embedded (m : StraightenedHandle f C P k F D δ) (S : HandlePieces f C)
    (hk : k≠0) (i : Fin 3) : InjOn (m.path 1).map (S.piece i) := by
  fin_cases i
  · intro x hx y hy h
    rw [m.left_track 1 _ (S.in_left hx),m.left_track 1 _ (S.in_left hy)] at h
    exact S.left_embedded hx hy ((m.left 1).injective h)
  · intro x hx y hy h
    rw [m.right_track 1 _ (S.in_right hx),m.right_track 1 _ (S.in_right hy)] at h
    exact S.right_embedded hx hy ((m.right 1).injective h)
  · intro x hx y hy h
    rw [terminal_on_closed_tube m S hx,terminal_on_closed_tube m S hy] at h
    exact S.tube_chart hx hy (terminalTube_injective P hk m.vector m.length h)

variable {f' : ImmersedRegion d M' N'} {C' : HandleCharts (d:=d) M' V}
  {g' : ℝ × V → Ambient d} {P' : AffinePorts g'}

/-- Incidence matching is checked on the original physical annuli and on
the original material coordinate sets, before comparing the two endpoint
immersions. No global injectivity of either bridge is needed. -/
theorem matched_terminal_incidence (m : StraightenedHandle f C P k F D δ)
    (m' : StraightenedHandle f' C' P' k F D δ) (S : HandlePieces f C) (S' : HandlePieces f' C')
    (hL : f.map '' S.left=f'.map '' S'.left) (hR : f.map '' S.right=f'.map '' S'.right)
    (hT : C.chart '' S.tube=C'.chart '' S'.tube)
    (hLT : C.chart '' (S.left∩S.tube)=C'.chart '' (S'.left∩S'.tube))
    (hRT : C.chart '' (S.right∩S.tube)=C'.chart '' (S'.right∩S'.tube))
    (hcapL : ∀ x, m.left 1 x=m'.left 1 x) (hcapR : ∀ x, m.right 1 x=m'.right 1 x)
    (htube : terminalTube P k m.vector m.length=terminalTube P' k m'.vector m'.length) :
    ∀ i j, (m.path 1).map '' (S.piece i∩S.piece j)=(m'.path 1).map '' (S'.piece i∩S'.piece j) := by
  have left : (m.path 1).map '' S.left=(m'.path 1).map '' S'.left := by
    rw [show (m.path 1).map '' S.left=(m.left 1 ∘ f.map) '' S.left from
      EqOn.image_eq (fun x hx => m.left_track _ _ (S.in_left hx)),
      show (m'.path 1).map '' S'.left=(m'.left 1 ∘ f'.map) '' S'.left from
        EqOn.image_eq (fun x hx => m'.left_track _ _ (S'.in_left hx)),image_comp,image_comp,hL,funext hcapL]
  have right : (m.path 1).map '' S.right=(m'.path 1).map '' S'.right := by
    rw [show (m.path 1).map '' S.right=(m.right 1 ∘ f.map) '' S.right from
      EqOn.image_eq (fun x hx => m.right_track _ _ (S.in_right hx)),
      show (m'.path 1).map '' S'.right=(m'.right 1 ∘ f'.map) '' S'.right from
        EqOn.image_eq (fun x hx => m'.right_track _ _ (S'.in_right hx)),image_comp,image_comp,hR,funext hcapR]
  have tube (U : Set M) (U' : Set M') (hu : U⊆S.tube) (hu' : U'⊆S'.tube)
      (hc : C.chart '' U=C'.chart '' U') : (m.path 1).map '' U=(m'.path 1).map '' U' := by
    rw [show (m.path 1).map '' U=(terminalTube P k m.vector m.length ∘ C.chart) '' U from
      EqOn.image_eq ((terminal_on_closed_tube m S).mono hu),
      show (m'.path 1).map '' U'=(terminalTube P' k m'.vector m'.length ∘ C'.chart) '' U' from
        EqOn.image_eq ((terminal_on_closed_tube m' S').mono hu'),image_comp,image_comp,hc,htube]
  have lr := S.disjoint_ends.inter_eq
  have lr' := S'.disjoint_ends.inter_eq
  intro i j
  fin_cases i <;> fin_cases j
  · change _ '' (S.left ∩ S.left) = _ '' (S'.left ∩ S'.left)
    simpa only [inter_self] using left
  · change _ '' (S.left ∩ S.right) = _ '' (S'.left ∩ S'.right)
    simp only [lr,lr',image_empty]
  · exact tube _ _ inter_subset_right inter_subset_right hLT
  · change _ '' (S.right ∩ S.left) = _ '' (S'.right ∩ S'.left)
    simp only [inter_comm S.right,inter_comm S'.right,lr,lr',image_empty]
  · change _ '' (S.right ∩ S.right) = _ '' (S'.right ∩ S'.right)
    simpa only [inter_self] using right
  · exact tube _ _ inter_subset_right inter_subset_right hRT
  · change _ '' (S.tube ∩ S.left) = _ '' (S'.tube ∩ S'.left)
    rw [inter_comm S.tube,inter_comm S'.tube]
    exact tube _ _ inter_subset_right inter_subset_right hLT
  · change _ '' (S.tube ∩ S.right) = _ '' (S'.tube ∩ S'.right)
    rw [inter_comm S.tube,inter_comm S'.tube]
    exact tube _ _ inter_subset_right inter_subset_right hRT
  · change _ '' (S.tube ∩ S.tube) = _ '' (S'.tube ∩ S'.tube)
    simpa only [inter_self] using tube _ _ Subset.rfl Subset.rfl hT

end ExtendibilityPaper.SectionNine.BridgeFrame
