# Proper-Position Order, Principal-Minor Fibers, and Loewner Rigidity for Determinantal Polynomials

**Author:** Lluis Eriksson  
**License:** MIT  
**Target Open Problem:** Borcea, Branden, and Liggett, *"Negative dependence and the geometry of polynomials"*, *J. Amer. Math. Soc.* **22** (2009), no. 2, 521-567 (`arXiv:0707.2340`), **Question 4.1** (`\label{q-pos-d}`).

## Summary of Main Results

For an $n \times n$ Hermitian positive semidefinite matrix $A \in \mathrm{PSD}_n(\mathbb{C})$, set $f_A(z_1, \dots, z_n) := \det(I + A Z)$ where $Z = \mathrm{diag}(z_1, \dots, z_n)$, and write $\tilde{f}_A := f_A / \det(I + A)$. Borcea, Branden, and Liggett (2009, Proposition 4.15) proved that $A \le B$ in the Loewner order implies $\tilde{f}_A \unlhd \tilde{f}_B$ in the proper-position partial order $\unlhd$, and asked in Question 4.1 whether the converse holds.

We resolve the modulo-symmetry converse completely over real symmetric matrices across all dimensions $n \ge 1$, resolve it over complex Hermitian matrices for $n = 1, 2$ and all $n \ge 4$ (with an exact reduction of the remaining open $n = 3$ complex case), and prove an exact infinitesimal connectedness dichotomy for all $n \ge 1$:

1. **Theorem 3.1 (Exact $n = 2$ Classification).** Single-step proper position $f_A \ll f_B$ holds if and only if $B - U A U^* \succeq 0$ of rank at most $1$ for some $U \in \mathcal{U}_2^{\mathrm{diag}}$, equivalently $b_1 \ge a_1$, $b_2 \ge a_2$, and $(|\alpha| - |\beta|)^2 \le (b_1 - a_1)(b_2 - a_2) \le (|\alpha| + |\beta|)^2$. Both $\unlhd'$ and its topological closure $\unlhd$ coincide with $U A U^* \le B$ for some $U \in \mathcal{U}_2^{\mathrm{diag}}$ (equivalently $A^+ \le B^+$).
2. **Theorem 3.3 (Complete Resolution over $\mathrm{PSD}_n(\mathbb{R})/\mathcal{S}_n$ and Real-vs-Complex Split at $n = 3$).** Over real symmetric PSD matrices modulo real sign conjugation $\mathcal{S}_n = \{\pm 1\}^n$, the converse holds if and only if $n \le 2$. For all $n \ge 3$, $A_n^{\mathbb{R}} = A_3 \oplus I_{n-3}$ and $B_n^{\mathbb{R}} = B_3 \oplus I_{n-3}$ satisfy single-step $f_{A_n^{\mathbb{R}}} \ll f_{B_n^{\mathbb{R}}}$ yet $\max_{S \in \mathcal{S}_n} \lambda_{\min}(B_n^{\mathbb{R}} - S A_n^{\mathbb{R}} S) = -1 < 0$. Over $\mathbb{C}$, the cube-root-of-unity gauge $U_+ = \mathrm{diag}(1, e^{i\pi/3}, e^{-i\pi/3})$ yields a rank-1 PSD difference $B_3 - U_+ A_3 U_+^* = v_+ v_+^*$.
3. **Theorem 4.1 (Principal-Minor Fiber Threshold at $n = 4$).** Under $\mathcal{G}_n := \mathcal{U}_n^{\mathrm{diag}} \rtimes \{I, T\}$, $\mathcal{F}(A) = \mathcal{G}_n \cdot A$ for all $n \le 3$, and splits at $n = 4$ via the Gaussian-integer pair $(C_4, \widetilde{C}_4) \in \mathbb{Z}[i]^{4 \times 4}$ (identical principal minors $(4, 15, 52, 161)$ and distinct Bargmann 3-cycle invariants) and at $n = 5$ via a cut-vertex bowtie pair $(C_5, \widetilde{C}_5)$.
4. **Theorem 5.1 & Corollary 5.2 (Global Refutation Modulo $\mathcal{G}_n$ on Fiber-Rigid Endpoints for All $n \ge 4$).** For every $n \ge 4$, the complete-graph rational Gaussian-integer matrices $A_n = C_n - \epsilon_n v_n v_n^T$ and $B_n = \widetilde{C}_n + \epsilon_n v_n v_n^T$ ($\epsilon_n = \frac{1}{10(n+11)}$) are proved directly to satisfy $\mathcal{F}(A_n) = \mathcal{G}_n \cdot A_n$ and $\mathcal{F}(B_n) = \mathcal{G}_n \cdot B_n$ for all $n \ge 4$, obey the strict length-2 chain $f_{A_n} \ll f_{C_n} = f_{\widetilde{C}_n} \ll f_{B_n}$, and satisfy the uniform spectral obstruction
   $$\max\!\big(\lambda_{\min}(B_n - U A_n U^*),\; \lambda_{\min}(B_n - U A_n^T U^*)\big) \le -\frac{41}{75} < 0 \qquad \forall U \in \mathcal{U}_n^{\mathrm{diag}}.$$
   Via $K = M(I + M)^{-1}$, the corresponding determinantal probability measure kernels refute the converse modulo $\mathcal{G}_n$ for all $n \ge 4$.
5. **Theorem 6.1 (Infinitesimal Connectedness Dichotomy for All $n \ge 1$).** For every $A \in \mathrm{PSD}_n(\mathbb{R})$, the first-order cone $\mathcal{K}_{\mathrm{inf}}(A)$ equals $\mathrm{PSD}_n(\mathbb{R})$ if and only if the support graph $G(A)$ is connected, in which case $\operatorname{conv}(\mathcal{T}_{\ll}(A)) = \mathcal{K}_{\mathrm{inf}}(A) = \mathrm{PSD}_n(\mathbb{R})$ for the actual single-step proper-position tangent cone $\mathcal{T}_{\ll}(A)$.

The complex modulo-$\mathcal{G}_3$ case at $n = 3$ remains open and is reduced in Proposition 7.1 to single-step proper position and non-determinantal 4-variable real stable polynomials.

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** Exact arithmetic over $\mathbb{Q}$, $\mathbb{Z}[i]$, and $\mathbb{Q}(\omega)$ (AST `(0, 0, 0)`). Emits `verify/exact_manifest.json`.
- **Layer 2 (`verify/hp_check.py`):** 50-digit `mpmath` verification (`HP_ALL_PASS`).
- **Layer 3 (`tests/test_adversarial.py`):** `pytest -W error` suite (9 tests: AST audit, exact manifest, adversarial controls for all theorems, and manuscript constant-parity audit).
- **Layer 4 (`lean/BBLLoewner.lean`, `lean/AuditAxioms.lean`):** Pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`, zero external libraries, zero `sorry`/`admit`/`native_decide`, all 15 audited declarations using standard axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$).
- **Layer 5 (`paper/main.tex`, `paper/main.pdf`):** Complete manuscript with Lean 4 scope table and self-contained certificate appendix.

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```
