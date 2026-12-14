# Lane–Emden in Lean 4

[Main theorem](LaneEmden/MainTheorem.lean) · [Examples](CheckMain.lean) · [Axiom audit](Audit.lean)

For every real index $n$, the Lane–Emden equation has a unique regular solution germ at the center with the normalization

$$
\theta''(x)+\frac{2}{x}\theta'(x)+\theta(x)^n=0,
\qquad \theta(0)=1,\quad \theta'(0)=0.
$$

This project proves that the normalized germ is elementary if and only if it is Liouvillian over $\mathbb{C}(x)$, and that this happens exactly for $n\in\{0,1,5\}$.

The human-readable proof follows. KM has read the article through Lemma 3.6 and has repeatedly asked ChatGPT to make the exposition easier to follow. The remaining sections will be harder to read.

[Japanese](lane-emden-ja-github.pdf) / [English](lane-emden-en-github.pdf)

## Try the main result

```lean
import LaneEmden
open LaneEmden.Plane

example (n : ℝ) : ∃! z : MerGerm 0, IsCentralGerm n z :=
  centralGerm_unique n

example (n : ℝ) : ElementaryGerm (theta n) ↔ n = 0 ∨ n = 1 ∨ n = 5 :=
  thetaElementaryIff n

#print axioms LaneEmden.Plane.laneEmdenComplete
```

## Reproduce the checks

Use [Lean via elan](https://lean-lang.org/install/) and run the following commands from the repository root. The project pins Lean and Mathlib to v4.36.0. The first build needs network access. Keep the committed `lake-manifest.json` for a reproducible build.

```sh
lake exe cache get
lake build LaneEmden
lake env lean -DwarningAsError=true CheckMain.lean
lake env lean -DwarningAsError=true Audit.lean
```

The [workflow](.github/workflows/lean.yml) fetches a smaller cache using the Mathlib imports in [imports.txt](imports.txt). It checks the public examples, then passes Lean's axiom report to [a Python 3 script](scripts/check_axioms.py). The script allows only `propext`, `Classical.choice`, and `Quot.sound`. It checks the declarations explicitly listed in `Audit.lean` and requires the main results to be present. Add any new public theorems to the audit.

## What the formal statements mean

- [Central](LaneEmden/Disc.lean) describes an analytic function on a complex disc around zero. Its image satisfies $|\theta-1|<1$, fixing the branch of the complex power. The equation holds off the origin. The result concerns local solutions.
- [ElementaryGerm](LaneEmden/Canonical.lean) uses [finite chains](LaneEmden/Branches.lean) of algebraic adjunctions, exponentials and local logarithms in the field of meromorphic germs.
- [LiouvillianGerm](LaneEmden/Necessity.lean) permits [differential towers](LaneEmden/Tower.lean) with algebraic elements, primitives and exponentials of primitives. The existential statement uses ambient fields in Lean's `Type`. [Central.necessaryIndices](LaneEmden/Main.lean) also applies to ambient fields in higher universes.
- [thetaComparison](LaneEmden/MainTheorem.lean) connects comparison at the center with comparison at any admissible point. [laneEmdenComplete](LaneEmden/MainTheorem.lean) includes existence, uniqueness, parity, the real Taylor expansion, a remainder estimate and the classification.

## Proof map

| Stage | Start here |
| --- | --- |
| Local existence and uniqueness | [Existence](LaneEmden/Existence.lean), [Conclusion](LaneEmden/Conclusion.lean) |
| Invariant polynomials | [Classification](LaneEmden/Classification.lean) |
| Algebraic independence and rational functions | [Orbit](LaneEmden/Orbit.lean), [Primitive](LaneEmden/Primitive.lean), [Eigen](LaneEmden/Eigen.lean) |
| Differential towers | [TransStep](LaneEmden/TransStep.lean), [Reduction](LaneEmden/Reduction.lean) |
| Necessity and the three exceptional indices | [Necessity](LaneEmden/Necessity.lean), [Equivalence](LaneEmden/Equivalence.lean) |

## Development

This formalization was developed with substantial assistance from OpenAI's ChatGPT. Lean checks the formal statements against the definitions above. Review of the mathematical definitions and their interpretation is welcome.
