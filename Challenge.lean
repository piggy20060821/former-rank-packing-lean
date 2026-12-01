module

public import PackingStatement

public section

namespace FormerRankPacking

/-- A bound on the shortest reset word from the two-point packing number and a rank gap. -/
theorem reset_bound {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ rank step w → r ≤ rank step w)
    (sync : ∃ w : List A, ∃ q : Q, ∀ x, run step w x = q) :
    ∃ w : List A, ∃ q : Q,
      w.length ≤ ((Fintype.card Q - 1) / (r - 1)) * packingNumber Q r ∧
      ∀ x, run step w x = q := by
  sorry

/-- The bound in Rodaro's Open Problem 1, with zero action on augmentation. -/
theorem radical_word_bound {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ rank step w → r ≤ rank step w)
    (sync : ∃ w : List A, ∃ q : Q, ∀ x, run step w x = q) :
    ∃ w : List A, w.length ≤ (Fintype.card Q - 1) * packingNumber Q r ∧
      zeroOnAugmentation step w := by
  sorry

end FormerRankPacking
