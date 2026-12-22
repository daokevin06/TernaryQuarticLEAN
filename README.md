# The maximum real Waring rank of a ternary quartic


This is a Lean 4 formalization of a proof that the maximum real Waring rank of a ternary quartic is at most 7.

A human-readable PDF will be provided once it is done being edited.

## Start here

Open [Polynomial.lean](TernaryQuartics/Polynomial.lean) for the statement in the polynomial ring. All declarations below are in the namespace `TernaryQuartics`.

```lean
theorem polynomial_maximum_rank_seven :
    (∀ F : TernaryPolynomial, F.IsHomogeneous 4 → PolynomialLength F 7) ∧
      ∃ F : TernaryPolynomial, F.IsHomogeneous 4 ∧ PolynomialLength F 7 ∧
        ¬ PolynomialLength F 6
```

Here `TernaryPolynomial` is `MvPolynomial (Fin 3) ℝ`. The statement `PolynomialLength F n` means there are real coefficients and linear forms satisfying the identity

$$
F = \sum_{i=1}^n c_i (a_{i0} X_0 + a_{i1} X_1 + a_{i2} X_2)^4.
$$

The coefficients may have either sign. Zero coefficients allow padding, so the length predicate expresses an upper bound. The example attaining seven is $(X_0^2+X_1^2-X_2^2)^2$. The theorem `witness_exact` says that it has a decomposition with $n$ slots if and only if $7\leq n$.

[Main.lean](TernaryQuartics/Main.lean) presents the proof in terms of symmetric four-linear forms. The main declarations are `line_section`, `geometric_alternative`, `upper_bound` and `maximum_rank_seven`. The bridge to polynomial identities is `polynomialLength_iff`. It uses extensionality of polynomials over the infinite field of real numbers.

## Setup in VS Code

1. Install [Git](https://git-scm.com/downloads) and [VS Code](https://code.visualstudio.com/). On Windows, use the same environment for Git, Lean and your terminal. WSL with Ubuntu works for the shell scripts.
2. In VS Code install the official [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4). Open the **∀** menu, select **Documentation → Docs: Show Setup Guide** and follow the guide to install Elan. Restart the terminal so that it sees Elan. The [official Lean guide](https://lean-lang.org/install/) also describes manual installation.
3. Sign in to GitHub with an account that has read access to this repository. Clone it and open the directory containing `lakefile.toml` as your workspace.

```sh
git clone https://github.com/daokevin06/TernaryQuarticsLEAN.git
cd TernaryQuarticsLEAN
code .
```

If `code` is unavailable, use **File → Open Folder** in VS Code. Run these commands in **Terminal → New Terminal**, in the repository root.

```sh
lean --version
lake exe cache get
lake build
lake env lean Audit.lean
```

Elan reads `lean-toolchain` and installs Lean 4.24.0 on first use. The committed manifest pins Mathlib and its dependencies. The cache command downloads compiled Mathlib modules. Allow several GB of disk space. Avoid `lake update` for a reproducible checkout because it can change the manifest.

Open [Main.lean](TernaryQuartics/Main.lean) to navigate the proof, or [Audit.lean](Audit.lean) to see the dependency reports. Put the cursor on a line of a proof to see its local hypotheses and current goal in Lean Infoview. If VS Code was open before the dependencies finished downloading, run **Lean 4: Restart File** from the Command Palette.

## Checking changes

Check an individual module with its dependencies, for example

```sh
lake build TernaryQuartics.Binary
```

To run the same checks as CI, install Python 3 and Bash and use

```sh
bash scripts/check.sh
```

This scans the Lean sources for proof shortcuts, builds the project, runs the named dependency checks in `Audit.lean` and rejects unexpected axioms. The allowlist consists of `propext`, `Classical.choice` and `Quot.sound`. The Python script uses only the standard library. The Lean build itself needs neither Python nor Bash.

A successful run ends with a count of the audited declarations. Check the entries for `maximum_rank_seven` and `polynomial_maximum_rank_seven`. The three allowed foundational principles are propositional extensionality, classical choice and soundness of quotients. Lean checks the proofs themselves. The source scan additionally rejects placeholders, new axioms and modules that are missing from the import graph.

### Using the result in Lean

From a file in this project, the following example checks the universal statement directly.

```lean
import TernaryQuartics

open TernaryQuartics

example (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous 4) :
    PolynomialLength F 7 :=
  polynomial_upper_bound F hF

#print axioms TernaryQuartics.polynomial_maximum_rank_seven
```

The result proves existence of coefficients. It does not evaluate a numerical decomposition algorithm on input data.
