module

public import Mathlib

@[expose] public section

namespace FormerRankPacking

-- Palomar compiles this file independently of the submitted project's modules.
-- The definitions below must match those in PackingStatement.lean.

/-- The state reached by reading the given word in its original order. -/
def run {A Q : Type} (step : A → Q → Q) : List A → Q → Q
  | [], q => q
  | a :: w, q => run step w (step a q)

/-- The number of states in the image of the whole state set under a word. -/
def rank {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (w : List A) : ℕ :=
  (Finset.univ.image (run step w)).card

/-- The greatest size of a family of r-subsets with pairwise intersections of size at most one. -/
noncomputable def packingNumber (Q : Type) [DecidableEq Q] (r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ sets : Fin k → Finset Q, (∀ i, (sets i).card = r) ∧
    (∀ i j, i ≠ j → (sets i ∩ sets j).card ≤ 1)}

/-- Linear push-forward along a word kills every zero-sum complex state vector. -/
def zeroOnAugmentation {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (w : List A) : Prop :=
  ∀ f : Q → ℂ, (∑ x, f x) = 0 → ∀ y, (∑ x, if run step w x = y then f x else 0) = 0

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
