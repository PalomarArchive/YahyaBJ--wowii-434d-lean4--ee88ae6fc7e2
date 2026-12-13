# Written on the Wall II: Conjecture 434d

This repository contains a standalone Lean 4.36.0 and Mathlib v4.36.0 proof of Conjecture 434d from E. DeLaViña's *Written on the Wall II (Conjectures of Graffiti.pc)*.

## Theorem statement

Let $G$ be a finite simple connected graph on $n > 3$ vertices. Let $i(G)$ be the independent domination number of $G$, $\mathrm{SW}(G^c)$ the Szekeres-Wilf number (maximum minimum degree of a nonempty induced subgraph) of the complement $G^c$, $B$ the set of vertices of maximum eccentricity, $N[B]$ the closed neighborhood of $B$, and $c(G[N[B]])$ the number of connected components of the induced subgraph on $N[B]$. Then

$$i(G) \le \mathrm{SW}(G^c) - c(G[N[B]]) + 2.$$

In Lean (`Challenge.lean`), this is stated verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture434d.lean`, commit `f35ed296fa0afc69dbb1706cc6f8f0120698d24e`) as `WrittenOnTheWallII.GraphConjecture434d.conjecture434d`, together with the five verbatim `SimpleGraph` definitions copied from `FormalConjecturesForMathlib`.

## Proof outline

Set $q = \mathrm{SW}(G^c)$ and $k = c(G[N[B]])$. We rewrite the target as the natural-number inequality $i(G) + k \le q + 2$.

By definition of $q = \mathrm{SW}(G^c)$, every nonempty subset $S \subseteq V(G)$ contains a vertex $v \in S$ with at most $q$ non-neighbors in $S \setminus \{v\}$ (helper `hSW_step`). Because $G$ is connected with $n > 3$, every vertex has at least one neighbor (`hAdj_exists`).

If $k = 0$, pick $v \in V(G)$ from `hSW_step` on all of $V(G)$ and extend $\{v\}$ to a maximal independent set $I$ of $G$ (`hextend_max_indep`). Every vertex of $I \setminus \{v\}$ is a non-neighbor of $v$, so $|I| - 1 \le q$ and $i(G) \le |I| \le q + 1 \le q + 2$.

When $k \ge 1$, index the connected components of $G[N[B]]$ by $r \in \{0, \dots, k - 1\}$. Each component contains some periphery vertex $b_r \in B$, and $b_r$ has at least one neighbor $a_r \in N(b_r)$. Every vertex of $N_G[b_r]$ belongs to $N[B]$ and lies in component $r$. Hence for $r_1 \ne r_2$, the closed neighborhoods $N_G[b_{r_1}]$ and $N_G[b_{r_2}]$ are disjoint and have no edges between them (`hdisj_N`). In particular, $\{b_0, \dots, b_{k-1}\}$ is a 3-packing of $G$, so the same argument gives $i(G) + \rho_3(G) \le \mathrm{SW}(G^c) + 2$ whenever $\delta(G) \ge 1$.

We prove by strong induction on $|U|$ (`hind`) that any subset $U \subseteq V(G)$ satisfying three invariants admits an independent dominating set $I$ of $G$ with $|I| + k \le q + 2$:

1. Both $a_r$ and $b_r$ lie in $U$ for all $r$.
2. Any $x \notin U$ lies outside $N_G[b_r]$ for all $r$.
3. Every $x \notin U$ is adjacent to $a_r$ for at least two indices $r$.

At the induction step, choose $v \in U$ via `hSW_step` so that $M = \{u \in U : u \ne v \text{ and } \neg G.\mathrm{Adj}\ v\ u\}$ has $|M| \le q$. Let $J = \{r : a_r \in M \text{ and } b_r \in M\}$.

- Case 1 ($|J| \ge k - 1$): Set $S_0 = \{v\} \cup \{a_r : r \in J\} \subseteq U$. Since no $a_r$ ($r \in J$) is adjacent to $v$ and distinct $N_G[b_r]$ have no edges between them, $S_0$ is independent. Extend $S_0$ to a maximal independent set $I$ of $G[U]$. By maximality, $I$ dominates every $x \in U$. For any $x \notin U$, invariant 3 gives at least two neighbors of $x$ among $\{a_r\}$, and because $|J| \ge k - 1$, pigeonhole yields some $r \in J$ with $a_r \in I$ adjacent to $x$. Thus $I$ dominates all of $G$. Both $I \setminus \{v\}$ and $\{b_r : r \in J\}$ lie inside $M$ and are disjoint (each $b_r$ is adjacent to $a_r \in I$), while $r \mapsto b_r$ is injective on $J$. Therefore $(|I| - 1) + |J| \le |M| \le q$, which with $|J| \ge k - 1$ gives $|I| + k \le q + 2$.
- Case 2 ($|J| < k - 1$): If $v$ belonged to $N_G[b_{r_0}]$ for some $r_0$, then `hdisj_N` would put $a_r, b_r \in M$ for every $r \ne r_0$, so $|J| \ge k - 1$, a contradiction. Thus $v \notin N_G[b_r]$ for all $r$, so $v \ne a_r$ for all $r$. Any index $r \notin J$ must then have $a_r \notin M$, which means $G.\mathrm{Adj}\ v\ (a_r)$. Hence $v$ is adjacent to $a_r$ for $k - |J| \ge 2$ indices $r$. Deleting $v$ from $U$ preserves all three invariants and strictly decreases $|U|$, so the induction hypothesis applies.

Applying `hind` to $U = V(G)$ completes the proof.

## Verification

- Toolchain: `leanprover/lean4:v4.36.0` with `mathlib4` pinned to `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Both `Challenge.lean` and `Solution.lean` use Lean's `module` system and compile with zero warnings under `-DwarningAsError=true`.
- `#print axioms WrittenOnTheWallII.GraphConjecture434d.conjecture434d` reports only `[propext, Classical.choice, Quot.sound]`.
- Local Comparator checks ran Lean 4.36.0's kernel in two modes of the same implementation (default and paranoid) alongside four independent external checkers (`lean4lean`, `NanoDa`, `con-leche`, and `con-ron`).
- Separately, Palomar's mechanical verification workflow checks the submission using Lean's default kernel, `con-ron`, and `NanoDa` (passing on these identical Lean sources at commit `dbfddd2b1255159e7b4598b76e383450f2ebfa31` and triggered on each push via `.github/workflows/palomar-preflight.yml`).

## Authorship and AI disclosure

Yahya Baher Al-Askary (`YahyaBJ`, ORCID `0009-0002-6783-9102`) directed the problem selection, mathematical workflow, verification pipeline, and submission. Google Antigravity (Gemini) was used for computational testing, proof discovery, and writing the Lean 4 formalization. The proof was checked mechanically by the Lean 4.36.0 kernel (in default and paranoid modes) and the external checkers listed above; no external human mathematical review has been carried out yet.

## License

Apache License 2.0 (see `LICENSE`).
