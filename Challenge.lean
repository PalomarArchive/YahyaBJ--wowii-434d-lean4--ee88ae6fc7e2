/-
Copyright 2026 The Formal Conjectures Authors.
Proof copyright 2026 Yahya Baher Al-Askary.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II: Conjecture 434d

Standalone Lean 4 / Mathlib v4.36.0 statement of Conjecture 434d from E. DeLaVina,
*Written on the Wall II, Conjectures of Graffiti.pc*. The theorem and the five graph
definitions below are copied verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture434d.lean` and
`FormalConjecturesForMathlib`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- A finite set `D` is an independent dominating set of size `n` in `G` if `D` is
independent, dominates `G`, and has cardinality `n`. -/
@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)` is the minimum cardinality of an independent
dominating set of `G`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- The Szekeres–Wilf number of `G`: the largest minimum degree of a nonempty induced subgraph.
Taking all subgraphs instead of induced ones gives the same value. It is `0` when `G` has no
vertices. -/
def szekeresWilfNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.powerset.sup fun S =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (G.Adj v)).card else 0

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture434d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 434d](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - c(G[N[B]]) + 2,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $G^c$ is the complement of $G$, $\mathrm{SW}(H)$ is the Szekeres–Wilf number (the largest
minimum degree of a subgraph of $H$), $B$ is the set of vertices of maximum eccentricity, $N[B]$ is
the closed neighbourhood of $B$, and $c(H)$ is the number of connected components of $H$.
-/
theorem conjecture434d (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (G.indepDominationNumber : ℤ) ≤
      Gᶜ.szekeresWilfNumber - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture434d
