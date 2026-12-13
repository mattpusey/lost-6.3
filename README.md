# Unbiased decompositions in every dimension

This repository contains

* [`pusey-rudolph-proof.tex`](pusey-rudolph-proof.tex) — a proof of the Pusey–Rudolph
  conjecture that any two density operators admit an *unbiased* pair of pure-state
  decompositions, `|ψ_i^* φ_j|^2 = tr(ρσ)` for all `i, j`, together with a counterexample to
  the stronger "simultaneously minimal" conjecture. **The proof in the tex file is due to
  6.3 Astra.**
* [`PuseyRudolph/`](PuseyRudolph) — a Lean 4 / Mathlib formalisation of that proof.

## Building

```
lake exe cache get
lake build
```

(Lean `v4.36.0`, Mathlib `v4.36.0`.)
