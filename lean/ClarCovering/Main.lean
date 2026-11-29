module

public import ClarCovering.Lower6

/-!
# The log-concave conjecture for Clar covering polynomials is false

The hexagonal system `C52` has `c(C52, 27) = 1`, `c(C52, 26) ≤ 201` and `c(C52, 25) ≥ 57957`.
Thus `c(C52, 26)^2 ≤ 40401 < 57957 ≤ c(C52, 25) c(C52, 27)`.

Credit and licence. The plan of the proof (a lower bound from a list of bit masks, an upper bound
from a complete enumeration that the kernel evaluates) is adapted from the file
`proofs/arxiv-1912.03680.lean` of pull request 81549 of lefttosolve2/open-math-agents (author:
GitHub user xor2k, licence Apache-2.0). `lowerAll` has the role of `L20` of that file. The
theorem statements of this file are new. Licence of this file: MIT, with Apache-2.0 for the
adapted parts.
-/

@[expose] public section

namespace ClarCovering

open Finset

/-- The bit masks of all 57957 sets of 25 pairwise disjoint hexagons of `C52`. -/
def lowerAll : List ℕ := lower1 ++ lower2 ++ lower3 ++ lower4 ++ lower5 ++ lower6

theorem lowerAll_good : GoodList 25 0 4503599627370496 lowerAll := by
  have h := good_append lower1_good lower2_good
  have h := good_append h lower3_good
  have h := good_append h lower4_good
  have h := good_append h lower5_good
  have h := good_append h lower6_good
  exact h

theorem lowerAll_length : lowerAll.length = 57957 := by
  simp only [lowerAll, List.length_append, lower1_length, lower2_length, lower3_length,
    lower4_length, lower5_length, lower6_length]

/-- The enumeration for 27 hexagons gives at most 1 Clar cover. -/
theorem enum27_sum :
    (((enumParts adjB partsL 0 []).filter fun l => decide (l.toFinset.card = 27)).map
      fun l => pmCount nbF 210 (restL l)).sum ≤ 1 := by
  decide +kernel

/-- The lists of 26 pairwise disjoint hexagons from the enumeration. -/
def E26 : List (List ℕ) :=
  (enumParts adjB partsL 1 []).filter fun l => decide (l.toFinset.card = 26)

/-- The bound for the number of perfect matchings outside the hexagons of the list `l`. -/
def w26 (l : List ℕ) : ℕ := pmCount nbF 210 (restL l)

theorem sum_split (g : List ℕ → ℕ) (l : List (List ℕ)) (n : ℕ) :
    (l.map g).sum = ((l.take n).map g).sum + ((l.drop n).map g).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-! The kernel calculates the sum in four parts. This keeps the memory use small. -/

theorem e26_0 : ((E26.take 44).map w26).sum ≤ 45 := by
  decide +kernel

theorem e26_1 : (((E26.drop 44).take 44).map w26).sum ≤ 49 := by
  decide +kernel

theorem e26_2 : ((((E26.drop 44).drop 44).take 44).map w26).sum ≤ 47 := by
  decide +kernel

theorem e26_3 : ((((E26.drop 44).drop 44).drop 44).map w26).sum ≤ 60 := by
  decide +kernel

/-- The enumeration for 26 hexagons gives at most 201 Clar covers. -/
theorem enum26_sum : (E26.map w26).sum ≤ 201 := by
  have h0 := sum_split w26 E26 44
  have h1 := sum_split w26 (E26.drop 44) 44
  have h2 := sum_split w26 ((E26.drop 44).drop 44) 44
  have a0 := e26_0
  have a1 := e26_1
  have a2 := e26_2
  have a3 := e26_3
  omega

/-- `C52` has 52 hexagons. -/
theorem C52_card : C52.card = 52 := by
  exact card_C52

/-- The graph of `C52` has 210 vertices. -/
theorem C52_verts_card : (verts C52).card = 210 := by
  exact verts_card

/-- The graph of `C52` has 261 edges. Each edge occurs in the two directions. -/
theorem C52_dedges_card : (dedges C52).card = 522 := by
  exact dedges_card

/-- `C52` is a hexagonal system. -/
theorem C52_isHexagonalSystem : IsHexagonalSystem C52 := by
  exact hex0

/-- `C52` has a Kekulé structure. -/
theorem clarCount_C52_zero_pos : 0 < clarCount C52 0 := by
  exact lower_bound 0 [0] (List.pairwise_singleton _ _) (by decide +kernel)

/-- `c(C52, 27) = 1`. -/
theorem clarCount_C52_27 : clarCount C52 27 = 1 := by
  apply le_antisymm
  · exact (upper_bound 27 0 (by omega)).trans enum27_sum
  · exact lower_bound 27 [top27] (List.pairwise_singleton _ _) (by decide +kernel)

/-- `c(C52, 26) ≤ 201`. -/
theorem clarCount_C52_26_le : clarCount C52 26 ≤ 201 := by
  exact (upper_bound 26 1 (by omega)).trans enum26_sum

/-- `c(C52, 25) ≥ 57957`. -/
theorem le_clarCount_C52_25 : 57957 ≤ clarCount C52 25 := by
  rw [← lowerAll_length]
  exact lower_bound 25 lowerAll lowerAll_good.2.1 fun m hm => (lowerAll_good.2.2 m hm).2.2

/-- The coefficients of the Clar covering polynomial of `C52` are not log-concave at the
index 26. -/
theorem C52_not_logConcave : clarCount C52 26 ^ 2 < clarCount C52 25 * clarCount C52 27 := by
  have h1 : clarCount C52 26 ^ 2 ≤ 201 ^ 2 := Nat.pow_le_pow_left clarCount_C52_26_le 2
  have h2 := le_clarCount_C52_25
  rw [clarCount_C52_27]
  omega

/-- **The log-concave conjecture for Clar covering polynomials is false.** -/
theorem clarLogConcaveConjecture_false : ¬ ClarLogConcaveConjecture := by
  intro h
  have h1 : clarCount C52 25 * clarCount C52 27 ≤ clarCount C52 26 ^ 2 :=
    h C52 C52_isHexagonalSystem clarCount_C52_zero_pos 25
  exact absurd h1 (not_le.mpr C52_not_logConcave)

end ClarCovering

end
