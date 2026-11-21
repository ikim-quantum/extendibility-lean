import ExtendibilityPaper.SectionEight.GluedExtensionQuantum

/-! Geometric placements of the two oriented shell circuits. All inclusions
refer to the actual parent and projected occurrence registers. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum
open Set ImmersedConstraints
variable {E P X : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace X] [CompactSpace P] [CompactSpace X]
  {s : Source H P} {t : Source H X}

structure ShellContext (e : SourceEmbedding s t) (W : Set P) (L R B : Set X) where
  T : Set P
  I : Set P
  O : Set P
  input : I ⊆ T
  output : O ⊆ T
  inside : T ⊆ W
  input_sites : t.regionSites B = t.regionSites (e.map '' I)
  output_sites : t.regionSites (L ∩ R) ⊆ t.regionSites (e.map '' O)
  half : B ⊆ L ∩ R
  exclusive : Disjoint (L \ R) (e.map '' T)
end ExtendibilityPaper.SectionEight.BoundaryQuantum
