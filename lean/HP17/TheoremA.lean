import HP17.RegisterExists
import HP17.LiftUpcycle

/-!
# Theorem A

For every `d ≥ 3` there is a binary universal partial cycle with window length `4d` and length
`2 ^ (3 d)` whose wildcards are exactly the positions `0 mod 4`; every window then has `d`
wildcards.
-/

namespace HP17

/-- **Theorem A.** -/
theorem theorem_A (d : ℕ) (hd : 3 ≤ d) :
    ∃ u : ℤ → Option (Fin 2), IsUpcycle (4 * d) 2 (2 ^ (3 * d)) u ∧
      (∀ k : ℤ, u k = none ↔ (4 : ℤ) ∣ k) ∧ ∀ i : ℤ, wildcards u (4 * d) i = d := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨φ, hφ⟩ := exists_admissible d hd
  obtain ⟨u, hu, hw, -⟩ := admissible_gives_upcycle hφ
  refine ⟨u, hu, hw, fun i => ?_⟩
  unfold wildcards
  simp only [hw]
  exact card_mult4 d i

end HP17

#print axioms HP17.exists_admissible
#print axioms HP17.admissible_gives_upcycle
#print axioms HP17.theorem_A
