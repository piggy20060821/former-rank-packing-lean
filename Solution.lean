module

public import PackingStatement
import CernyOpenProblems.Round67.Rodaro

public section

namespace FormerRankPacking

private theorem run_eq {A Q : Type} (step : A → Q → Q) (w : List A) (x : Q) :
    run step w x = Cerny58.run step w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simpa only [run, Cerny58.run] using ih (step a x)

private theorem rank_eq {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (w : List A) : rank step w = Cerny67.FormerQuotient.rank step w := by
  simp only [rank, Cerny67.FormerQuotient.rank, Cerny58.imageOf]
  rw [show run step w = Cerny58.run step w from funext (run_eq step w)]

/-- A bound on the shortest reset word from the two-point packing number and a rank gap. -/
theorem reset_bound {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ rank step w → r ≤ rank step w)
    (sync : ∃ w : List A, ∃ q : Q, ∀ x, run step w x = q) :
    ∃ w : List A, ∃ q : Q,
      w.length ≤ ((Fintype.card Q - 1) / (r - 1)) * packingNumber Q r ∧
      ∀ x, run step w x = q := by
  have originalGap : ∀ w : List A, 2 ≤ Cerny67.FormerQuotient.rank step w →
      r ≤ Cerny67.FormerQuotient.rank step w := by
    simpa only [rank_eq] using gap
  have originalSync : ∃ w : List A, ∃ q : Q, ∀ x, Cerny58.run step w x = q := by
    simpa only [run_eq] using sync
  simpa only [run_eq, packingNumber, Cerny67.Rodaro.packingNumber, Cerny67.Rodaro.packingSizes] using
    Cerny67.Rodaro.reset_packing_bound step r hr originalGap originalSync

/-- The bound in Rodaro's Open Problem 1, with zero action on augmentation. -/
theorem radical_word_bound {A Q : Type} [Fintype Q] [DecidableEq Q]
    (step : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ rank step w → r ≤ rank step w)
    (sync : ∃ w : List A, ∃ q : Q, ∀ x, run step w x = q) :
    ∃ w : List A, w.length ≤ (Fintype.card Q - 1) * packingNumber Q r ∧
      zeroOnAugmentation step w := by
  have originalGap : ∀ w : List A, 2 ≤ Cerny67.FormerQuotient.rank step w →
      r ≤ Cerny67.FormerQuotient.rank step w := by
    simpa only [rank_eq] using gap
  have originalSync : ∃ w : List A, ∃ q : Q, ∀ x, Cerny58.run step w x = q := by
    simpa only [run_eq] using sync
  simpa only [zeroOnAugmentation, Cerny67.Rodaro.ZeroOnAugmentation, run_eq, packingNumber,
    Cerny67.Rodaro.packingNumber, Cerny67.Rodaro.packingSizes] using
    Cerny67.Rodaro.open_problem_one step r hr originalGap originalSync

end FormerRankPacking

#print axioms FormerRankPacking.reset_bound
#print axioms FormerRankPacking.radical_word_bound
