module

public import Mathlib

@[expose] public section

namespace FormerRankPacking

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

end FormerRankPacking
