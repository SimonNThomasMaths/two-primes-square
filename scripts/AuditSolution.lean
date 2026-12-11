module

import Solution

/-! # Dependency audit for all Comparator targets

Each target should depend only on `propext`, `Classical.choice`, and `Quot.sound`.
This module imports Solution, never Challenge.
-/

#print axioms TwoPrimesSquareChallenge.isTwoPrimesSq_iff
#print axioms TwoPrimesSquareChallenge.isTwoPrimesSq_of_large
#print axioms TwoPrimesSquareChallenge.isTwoPrimesSq_of_small
