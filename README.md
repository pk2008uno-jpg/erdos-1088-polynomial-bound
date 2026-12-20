# A polynomial bound for distinct-distance subsets in high dimension

- **Project initiator and responsible maintainer** — Pardhu Kandipati
- **Mathematical argument, Lean formalization, exposition and local checks** — OpenAI Codex multi-agent session
- **License** — [MIT](LICENSE)

## Result

Let $n \ge 3$, $m = \binom{n}{2}$ and $h = n\binom{n-1}{2}$. Every finite set of at least

$$4+\binom{m}{2}\binom{d+h-1}{h-1}$$

distinct points in $\mathbb{R}^d$ contains $n$ points whose unordered pairs have different Euclidean distances. For fixed $n$, the bound is polynomial in $d$.

The theorem addresses the stronger polynomial-growth question associated with [Erdős problem 1088](https://www.erdosproblems.com/1088). The historical subexponential question already had an affirmative answer. The [earlier work by Friedrich Eibl](https://github.com/friedrich-eibl/math/blob/45febcc/erdos-1088/paper/Erdos1088.tex) identifies the polynomial-growth question in the discussion after Theorem 1.

The argument here uses signed moment weights, a polynomial selection procedure for distinct inner products, and a finite counting argument to pass back to distances. The compared Lean theorem concerns the explicit threshold for finite sets of points in real coordinate space. Equality of squared distances is equivalent to equality of Euclidean distances. The exact sharp growth exponent remains undetermined here. The stronger four-point estimate and full interpolation statement in the paper have not been included among the compared declarations.

## Proof and formalization

- [Research paper (PDF)](paper/Erdos-1088.pdf) and [LaTeX source](paper/Erdos-1088.tex).
- [Challenge.lean](Challenge.lean) is the standalone statement with the intentional Comparator theorem stub.
- [Solution.lean](Solution.lean) proves the same statement, `erdos1088_polynomial`.
- [comparator.json](comparator.json) identifies the theorem and permitted standard Lean axioms.
- [formalization.yaml](formalization.yaml) records attribution, provenance, sources, scope and AI involvement.

## Reproduce the local checks

Use Linux with Bash, Git, curl, Python 3, Bubblewrap and Elan. The project pins Lean 4.37.1 and exact versions of Mathlib and its dependencies.

```bash
bash verify.sh
```

The script fetches precompiled dependencies, builds both Lean modules and runs Comparator with Lean, Nanoda and con-ron. [verification.txt](verification.txt) contains the successful recorded local results, including SHA-256 hashes of the Lean files. The Palomar reusable mechanical preflight is configured under GitHub Actions.

## Credit and review status

Pardhu Kandipati initiated the research and is the responsible project maintainer. OpenAI Codex agents selected the question and produced the mathematical argument, Lean formalization, written exposition and local verification. The original backend model IDs and cost were unrecorded.

Machine checks passed locally. Independent mathematical review, novelty assessment and Palomar review are pending. The repository is licensed under MIT. For attribution, use the project title and Pardhu Kandipati (project maintainer) and retain the AI contribution disclosure.
