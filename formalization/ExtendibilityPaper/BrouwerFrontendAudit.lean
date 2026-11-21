import ExtendibilityPaper.Degree.Audit
import ExtendibilityPaper.MainBrouwerTransport
import ExtendibilityPaper.MainBrouwerLargeSmoothRecovery
import ExtendibilityPaper.MainBrouwerLargerMicroRecovery

/-! # Concrete manuscript frontend

The imported modules check their public declarations for existence and reject
all transitive axioms except `propext`, `Classical.choice`, and `Quot.sound`.
The linking degree is the constructed integer Brouwer degree, with signed
regular-fiber normalization. No degree theory is a premise of these exports.
-/
