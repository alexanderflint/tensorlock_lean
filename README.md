# Tensorlock security statements in Lean 4

This folder holds a Lean 4 formalization of the Tensorlock security claims. The claim is that an attacker holding the ciphertext and labels learns nothing beyond the Gram matrix of the padded data, and cannot identify the plaintext dimension or the signal coordinates.

**Status (2026-12-09): all stated theorems proved, and the key distribution constructed.** T1 through T9 are fully proved, a key distribution satisfying `IsHaarKey` is constructed, the project contains no `sorry`, and every theorem depends only on Lean's three standard axioms. One hypothesis remains assumed: the training equivariance `EquivariantInLaw` that T8 uses.

The ten headline theorems also pass an independent check with Lean's comparator, in a sandbox, under six proof-checking kernels. See "Independent check with the comparator" below.

## Model

A plaintext dataset is padded, perturbed, and multiplied by a secret orthogonal key: `Z = g(Pad(X)) A`. Padding values are arbitrary, which covers PCA-score bootstrap padding. The perturbation is any map that moves each coordinate by at most `ε`, which covers the ±5% nonlinear generator. The fixed index shuffle is absorbed into the key.

All arithmetic is over the real numbers. Floating-point behavior, key generation from a seed, and timing are outside the model.

## Files

| File | Contents |
|:--|:--|
| `Tensorlock/Basic.lean` | Definitions: `gram`, `encrypt`, `pad`, `perturb`, `BoundedBy`, `InBox`, `Explanation`. |
| `Tensorlock/Algebra.lean` | T1 Gram leak, T5 non-identifiability (classes H0 and H1), T6 counting, T7 perturbation floor. |
| `Tensorlock/Geometry.lean` | T2: equal Gram matrices imply an orthogonal relation. |
| `Tensorlock/Probability.lean` | T3 Haar invariance, T4 simulation (the ciphertext law depends only on the Gram matrix). |
| `Tensorlock/Oracle.lean` | T8 key-independence of the label oracle, T9 bound on bits per query. |
| `Tensorlock/HaarKey.lean` | Construction of the key distribution `haarKey` (Haar measure on the orthogonal group), proof that it satisfies `IsHaarKey`, and T3 and T4 restated for it without hypotheses on the key law. |

`TensorlockSingleFile.lean` is a generated bundle of the six files above, joined in import order, for pasting into live.lean-lang.org. It is not part of the `lake build` target. Regenerate it after any change to the originals, and check it with `lake env lean TensorlockSingleFile.lean`.

Further generated files support the comparator check:

| File or folder | Contents |
|:--|:--|
| `TensorlockSingleFileChallenge.lean` | The Challenge: the definitions, word for word, and the ten headline theorems with each proof replaced by `sorry`. `TensorlockSingleFile.lean` is the matching Solution. |
| `ComparatorRun/` | A self-contained project for the sandboxed run: `Challenge.lean` and `Solution.lean` (copies of the two files above), `comparator.json`, the Lake files, and the recorded output of three runs. |
| `ComparatorRun/Challenge-Clean.lean` | The Challenge with every comment and docstring removed: 172 lines of definitions and the ten theorem statements, for readers who want the statements without commentary. It is not an input to the sandboxed run. |

## Attacker classes

- **H0:** no plaintext knowledge. Any real data and any mechanism are possible.
- **H1:** the attacker also knows all values lie in `[0, 1]`. Only a lower bound on the ambiguity is stated.
- **H2:** the attacker knows the padding and perturbation mechanism. This case is open and is not stated here.

## Assumptions that are not proved

- The key is drawn from `haarKey` independently of the data and labels. A key generated from a short seed does not meet this.
- Training is orthogonally equivariant in law (`EquivariantInLaw`), which T8 requires.
- The oracle answers inputs of every size in a way that does not reveal the plaintext dimension. This is a design requirement and has no Lean statement.
- The combined ciphertext-plus-oracle attack is outside the proofs. T9 only bounds the bits the oracle can reveal.

## Independent check with the comparator

Lean's comparator (`lake comparator`) takes a Challenge file and a Solution file. It confirms that the Solution proves the Challenge's statements over identical definitions, that the proofs use only the permitted axioms, and that a proof-checking kernel accepts them. To audit the results, a reader needs to read only the Challenge, or its comment-free form `ComparatorRun/Challenge-Clean.lean`.

**The ten theorems checked:** `gram_encrypt` (T1), `exists_orthogonal_of_gram_eq` (T2), `haarKey_law_encrypt_eq_of_gram_eq` and `haarKey_law_view_eq_of_gram_eq` (T4), `nonidentifiable_H0` and `nonidentifiable_H1` (T5), `card_signal_sets_1176` (T6), `perturbation_floor` (T7), `oracle_law_key_independent` (T8), and `ncard_answers_le` (T9), all in the namespace `Tensorlock`. The permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`.

### Results (2026-12-09)

All three runs used Lean `v4.37.0-rc2` with bubblewrap 0.12.0, on a Debian 13 (arm64) virtual machine separate from the development container. The sandbox was on in every run.

| Run | Starting state | Kernels | Verdict | Output |
|:--|:--|:--|:--|:--|
| Rehearsal | Mathlib's prebuilt cache | Lean default | accepted | `ComparatorRun/rehearsal-output.txt` |
| Strict | no `.lake` folder; 8,744 Mathlib modules built from source | Lean default | accepted | `ComparatorRun/comparator-output.txt` |
| Paranoid | the build left by the strict run | Lean paranoid, lean4lean, nanoda, con-leche, con-ron, and Lean default | accepted by all six | `ComparatorRun/paranoid-output.txt` |

The external kernels each rechecked about 34,800 declarations: the ten theorems and every Mathlib result they depend on.

### Limits of the check

- The comparator checks proofs against statements. It cannot judge whether the Challenge statements say what the manuscript intends.
- `EquivariantInLaw` remains a hypothesis of T8, and the other items under "Assumptions that are not proved" still apply.
- The exit codes were read from the terminal and are not recorded in the output files. Each file ends with "Your solution is okay!".

### Reproducing the check

The run needs a Linux machine with about 8 GB of memory and 15 GB of free disk. It does not work inside a default Docker container: Docker masks parts of `/proc`, and the sandbox then fails with "Can't mount proc". A virtual machine or a physical machine works.

1. Install the tools:
   ```
   sudo apt-get install -y git curl bubblewrap
   curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
   source ~/.elan/env
   sudo mkdir -p /run/user
   ```
2. Copy the six input files from `ComparatorRun/` to a new folder on the machine's own disk, and change to that folder. Leave behind the three output files and `Challenge-Clean.lean`. The folder must contain no `.lake` folder.
3. Run the strict check. It builds Mathlib from source, which took under an hour on 9 cores:
   ```
   lake comparator 2>&1 | tee comparator-output.txt
   echo "exit code: ${PIPESTATUS[0]}"
   ```
4. Run the external kernels, reusing that build:
   ```
   lake comparator --paranoid 2>&1 | tee paranoid-output.txt
   echo "exit code: ${PIPESTATUS[0]}"
   ```

Success is exit code 0 and a final line "Your solution is okay!". A line reading "WARNING: Sandbox disabled" must not appear.

### The public web comparator

The web comparator was tested with smaller Challenge and Solution pairs of one to four theorems each, cut from the files above; those pairs are not included here. It accepted eight of the ten theorems: T1, T2, both T5 results, T6, T7, T8, and T9. It failed with an empty message on every form of T4. Those are the checks with the largest exports (182 MB and more, against 167 MB for the largest that passed), which suggests a resource limit on the site. That cause is not confirmed. The sandboxed runs above accept T4.

After any change to the Lean sources, regenerate the single file, the Challenge, the copies in `ComparatorRun/`, and `Challenge-Clean.lean`, and repeat the check.

## Building

Install `elan`, then run from this folder:

```
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` (Lean `v4.37.0-rc2`, with the matching Mathlib release). The files import each other in a chain so that they build one at a time. Building several Mathlib-importing files in parallel exceeded the open-file limit of the development container.
