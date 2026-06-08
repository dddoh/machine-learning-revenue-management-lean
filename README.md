# Machine Learning Revenue Management: Lean Formalization

This repository contains a Lean 4 formalization companion for the Machine Learning
Revenue Management project.
The formalization focuses on the mathematical objects and proof patterns behind
the paper's oracle stopping, threshold analysis, and discrete-continuous
comparison results.

The Lean module namespace is `MLRM`.

## Why Lean?

Natural-language proofs can be ambiguous, omit steps, or hide assumptions.
Lean lets us write theorem statements and proofs as rigorous code, and then
automatically checks whether the code derives the stated theorem.

For readers who want to audit a result, the main workflow is:

1. Compare the Lean theorem statement with the corresponding paper statement.
2. Run the Lean build.
3. If the file builds, Lean has checked the formal proof of that statement.

The goal is to make the theoretical arguments easier to verify, reuse, and
extend.

Beyond checking the results in this paper, this repository is also meant to
make selected proof patterns reusable. The formalization covers tools that
arise in related OR/OM work, including stopping-time comparisons, continuous
relaxations, threshold characterization, asymptotic bounds, and regret
decompositions.

By making these arguments machine-checkable in Lean, we hope this repository can
serve as a reference for related projects and help broaden the use of formal
verification in the OR/OM community.

## Scope

This is a work in progress. The current formalization covers part of the paper,
with an emphasis on the oracle problem and the associated threshold and
continuous-approximation arguments. Additional parts of the paper will be
formalized in future updates.

## Build

Install Lean through `elan`, then build the project from the repository root:

```bash
lake build MLRM
```

The project is pinned by:

- `lean-toolchain`
- `lakefile.toml`
- `lake-manifest.json`

For a fresh checkout, you may also fetch mathlib cache files before building:

```bash
lake exe cache get
lake build MLRM
```

## Repository Layout

```text
MLRM/
  Model.lean
  Model/
    Basic.lean
    ScalingLaw.lean
    Revenue.lean
    Revenue/
      AtDataSize.lean
      Bounds.lean
      Concavity.lean
      Exponential.lean
      Regularity.lean

  Oracle.lean
  Oracle/
    DiscreteProfit.lean
    FrontLoading.lean
    ProfitScaling.lean
    ContinuousProfit.lean
    ContinuousProfit/
      Calculus.lean
      FOC.lean
      Optimizers.lean
      WellPosed.lean
      Asymptotics.lean
    ContinuousApproximation.lean
    ContinuousApproximation/
      PointwiseError.lean
      Rounding.lean
      ValueGap.lean

  Paper.lean
  Paper/
    Section1.lean
    Section2.lean
```

## Organization Principles

- Reusable mathematical definitions and lemmas live under the object they are
  about.
- `MLRM.Paper.*` files are paper-facing API layers: they collect statements in
  a form that is easier to compare with the paper.
- Facade files such as `MLRM.Model`, `MLRM.Oracle`, and `MLRM.Paper` are
  convenience entrypoints.
- Lower-level files use more precise imports whenever possible.

## Current Status

The project currently builds with:

```bash
lake build MLRM
```

At release preparation time, this command completed successfully.
