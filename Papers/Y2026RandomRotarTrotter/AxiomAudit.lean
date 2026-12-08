import Papers.Y2026RandomRotarTrotter.Statements

/-!
# Tier 3 Axiom Audit for `Papers.Y2026RandomRotarTrotter`

Verifies that all 7 public theorems in `Statements.lean` depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`.
-/

namespace Papers.Y2026RandomRotarTrotter

#print axioms rotar_global_bound
#print axioms rotar_chars_unit_bounds
#print axioms rotar_char_equiv
#print axioms trotter_ibp_bound
#print axioms random_rotar_trotter_rate
#print axioms trotter_kolmogorov_smoothing
#print axioms random_rotar_kolmogorov_rate
#print axioms random_rotar_wasserstein_kappa_rate

end Papers.Y2026RandomRotarTrotter
