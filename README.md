# Cycle Type Is an Inversion-Graph Invariant for $\mathrm{Av}(3421, 4312)$

Andres Aguilera · [ORCID 0009-0006-3160-0684](https://orcid.org/0009-0006-3160-0684)

Manuscript and Lean 4 formalization resolving Conjectures 8.3 and 8.5 of Sean Mandrick, Bridget Eileen Tenner, and Vincent Vatter in [*Reflections in graphs*](https://arxiv.org/abs/2611.33575).

The [version 1.0.0 preprint and Lean sources](https://doi.org/10.5281/zenodo.24618754) are archived on Zenodo.

## Main Results

We prove the cycle-type result in its equivalent conjugacy form for all $n \ge 0$:

1. **Main Conjugacy Theorem (`MTV.Perm.av3421_4312_graphIso_conjugate`):**
   For all $\sigma, \tau \in \mathrm{Av}(3421, 4312)$ of length $n$, if their inversion graphs are isomorphic ($G_\sigma \cong G_\tau$), then $\sigma$ and $\tau$ are **conjugate in $S_n$**.
2. **Conjecture 8.5 (`MTV.Perm.mandrick_tenner_vatter_conjecture_8_5`):**
   Cycle type is an inversion-graph invariant for $\mathrm{Av}(3421, 4312)$ (proved for both value-labeled `ValGraphIso` and position-labeled `GraphIso` conventions).
3. **Conjecture 8.3 (`MTV.Perm.mandrick_tenner_vatter_conjecture_8_3`):**
   The number of permutation cycles $c(\sigma)$ and reflection length $\ell'(\sigma) = n - c(\sigma)$ are inversion-graph invariants for $\mathrm{Av}(3421, 4312)$.
4. **Maximality for Questions 8.2 & 8.4 (`MTV.Perm.av3421_4312_inclusion_maximal`):**
   $\mathrm{Av}(3421, 4312)$ is inclusion-maximal among all permutation classes on which cycle count or cycle type is an inversion-graph invariant, explicitly witnessed by $4231 \in \mathrm{Av}(3421, 4312)$ sharing the diamond graph $K_4 - e$ with both $3421$ and $4312$ while $c(4231) = 3 \ne 1 = c(3421) = c(4312)$.

## Proof Structure

Strong induction on $n$ via the modular decomposition of inversion graphs:
- **Base case ($n \le 1$):** $\sigma = \tau$.
- **Case 1 ($G_\sigma$ disconnected):** Connected components are shift-$0$ direct-sum interval blocks; matched components conjugate by IH and glue globally.
- **Case 2 ($\overline{G_\sigma}$ disconnected):** Skew-sum co-components avoid $3421, 4312$, leaving four exact families: $D_n$, $I_a \ominus I_b$ (unique up to inverse), $1 \ominus \alpha \ominus 1$ (IH + shift-$0$ gluing), and $\alpha \ominus 1$ / $1 \ominus \alpha$ (normalized via reverse-complement to $\alpha' \ominus 1$ with $\alpha' \in \mathrm{Av}(231, 4312)$, handled by shift-$+1$ equivalence + gluing).
- **Case 3 ($G_\sigma$ and $\overline{G_\sigma}$ both connected):**
  1. Every maximal proper module is a contiguous interval block (`maxMod_isBlock`).
  2. The quotient permutation $\pi_\sigma \in S_k$ has a prime inversion graph (`exists_prime_quotient`).
  3. **Gallai's Theorem (1967)** (formalized from scratch via the chains proof of Brignall–Mandrick–Vatter, `arXiv:2609.08057`) aligns $\tau$ via $\{\mathrm{id}, \mathrm{rc}, \cdot^{-1}, (\cdot^{rc})^{-1}\}$ so that $\pi_\sigma = \pi_{\tau'}$ and every block $i \in [k]$ has identical $(p_i, v_i, m_i)$ and $G_{A_i} \cong G_{B_i}$.
  4. **Miracle Lemma:** Every non-monotone block satisfies $v_i - p_i = |\mathrm{SE}| - |\mathrm{NW}|$ with $|\mathrm{NW}|, |\mathrm{SE}| \in \{0, 1\}$, forcing shift $\delta \in \{0, +1, -1\}$ and restricting shift-$+1$ (resp. shift-$-1$) blocks to $\mathrm{Av}(231, 4312)$ (resp. $\mathrm{Av}(312, 3421)$), where apex + layered-interior-clique decomposition yields explicit shift-$\pm 1$ intertwining bijections (`av231_4312_shiftPlusEquiv`).
  5. Chaining $k$ local block replacements via the Shift-$0$/$+1$/$-1$ Gluing Lemmas proves $\sigma \sim \tau' \sim \tau$.

## Repository Structure

Pure **Lean 4.36.0** and its bundled standard library — **ZERO Mathlib / external dependencies**:

| File | Lines | Contents |
|---|---:|---|
| `MandrickTennerVatter/PermBasics.lean` | 904 | Permutations, conjugacy, $\sigma \sim \sigma^{-1}$, cycle type, pattern avoidance, inversion graphs |
| `MandrickTennerVatter/GallaiPrime.lean` | 1,010 | Modular decomposition root & self-contained chains proof of Gallai's theorem |
| `MandrickTennerVatter/Av231Shift.lean` | 1,888 | Exact structure of $\mathrm{Av}(231, 4312)$, shift-$\pm 1$ equivalence, layered conjugacy |
| `MandrickTennerVatter/BlockStructure.lean` | 1,655 | Interval blocks, Shift-$0$/$+1$/$-1$ Gluing Lemmas, Cases 1 & 2 |
| `MandrickTennerVatter/PrimeDecomposition.lean` | 1,732 | Interval Lemma, prime quotients, symmetry alignment, Miracle Lemma, Case 3 |
| `MandrickTennerVatter/MainTheorem.lean` | 273 | Main theorem, Conjectures 8.3 and 8.5, and inclusion-maximality |
| `MandrickTennerVatter.lean` | 6 | Root module |
| `paper.tex` | — | Self-contained arXiv/journal-ready LaTeX manuscript |
| **Total Lean 4** | **7,468** | **0 `sorry`, 0 warnings, standard axioms only** |

## Reproducing the Formal Verification

The included `lean-toolchain` pins Lean 4.36.0. With `elan` installed, run the commands below from the repository root.

```bash
lake build
```

Verify zero `sorry` / custom axioms / `native_decide`:

```bash
! grep -rn "sorry\|axiom \|native_decide" MandrickTennerVatter/ MandrickTennerVatter.lean
```

Inspect exact foundational axioms used by the kernel:

```bash
lake env lean --stdin <<'EOF'
import MandrickTennerVatter
#print axioms MTV.Perm.av3421_4312_graphIso_conjugate
#print axioms MTV.Perm.mandrick_tenner_vatter_conjecture_8_5
#print axioms MTV.Perm.mandrick_tenner_vatter_conjecture_8_5_pos
#print axioms MTV.Perm.mandrick_tenner_vatter_conjecture_8_3
#print axioms MTV.Perm.av3421_4312_maximal
#print axioms MTV.Perm.av3421_4312_inclusion_maximal
EOF
```

Expected output:

```text
'MTV.Perm.av3421_4312_graphIso_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MTV.Perm.mandrick_tenner_vatter_conjecture_8_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'MTV.Perm.mandrick_tenner_vatter_conjecture_8_5_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'MTV.Perm.mandrick_tenner_vatter_conjecture_8_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MTV.Perm.av3421_4312_maximal' depends on axioms: [propext, Quot.sound]
'MTV.Perm.av3421_4312_inclusion_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building the manuscript

Run pdfLaTeX twice from the repository root to resolve references.

```bash
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
