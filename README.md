# A packing bound for reset words at fixed former-rank

The Lean project formalizes the first bound in Theorem 1 of the preprint and the conclusion for Emanuele Rodaro's Open Problem 1. It proves the existence of a reset word over the original alphabet, with length at most `floor((n - 1)/(r - 1)) * D(2,r,n)`. Here `D(2,r,n)` is the greatest size of a family of `r`-subsets of the state set with any two different members sharing at most one point. The Lean hypothesis on `r` is a lower bound on the ranks of all nonconstant words, which holds for the former-rank.

The second theorem gives a word of length at most `(n - 1) * D(2,r,n)` acting as zero on the complex augmentation space. The synchronized algebra contains the zero operator in its Jacobson radical, so this word is radical in the sense of the stated question.

- Preprint and verification archive: [Zenodo version 1.0.1](https://doi.org/10.5281/zenodo.24707138)
- Source question: [Rodaro, Open Problem 1](https://doi.org/10.1007/s10801-018-0851-1)
- Earlier Lean snapshot: [pinned GitHub source](https://github.com/piggy20060821/lean4-proofs-cerny-groups-and-automata-rendezvous/tree/3f8142596ad8ded9898b6276e94d338dff2a5d45/cerny/five-open-problems)

## Replay

```sh
lake exe cache get
lake build Solution
```

`PackingStatement.lean` specifies the definitions for both sides of comparison.
`Challenge.lean` states the two results with placeholders for the comparator.
`Solution.lean` proves the theorems and prints their transitive axioms, which
are standard Lean axioms. `comparator.json` selects both theorems and four
definitions.

OpenAI Codex assisted with development of the proof, Lean formalization,
and preparation of the accompanying preprint.
