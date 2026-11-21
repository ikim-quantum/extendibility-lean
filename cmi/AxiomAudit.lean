import Extendibility

-- These reports traverse the entire proof dependency graph, including imports.
#print axioms Sᵥₙ_strong_subadditivity
#print axioms Extendibility.conditionalMutualInformation_eq_qcmi
#print axioms Extendibility.conditionalMutualInformation_nonneg
#print axioms Extendibility.qcmi_nonnegative

-- Show the exact statement as well: SSA must not be a hidden hypothesis.
#check @Extendibility.conditionalMutualInformation_nonneg
