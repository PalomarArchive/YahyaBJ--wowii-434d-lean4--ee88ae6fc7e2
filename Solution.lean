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
  intro B NB
  let q : ℕ := Gᶜ.szekeresWilfNumber
  -- Helper 1: Every nonempty subset S has a vertex with at most q non-neighbors in S.
  have hSW_step : ∀ S : Finset α, S.Nonempty →
      ∃ v ∈ S, (S.filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤ q := by
    intro S hS
    have hinf : S.inf' hS (fun v => (S.filter (Gᶜ.Adj v)).card) ≤ q := by
      have hle : (if hT : S.Nonempty then S.inf' hT fun v => (S.filter (Gᶜ.Adj v)).card else 0) ≤
          Finset.univ.powerset.sup (fun T : Finset α =>
            if hT : T.Nonempty then T.inf' hT fun v => (T.filter (Gᶜ.Adj v)).card else 0) :=
        Finset.le_sup
          (f := fun T : Finset α =>
            if hT : T.Nonempty then T.inf' hT fun v => (T.filter (Gᶜ.Adj v)).card else 0)
          (Finset.mem_powerset.mpr (Finset.subset_univ S))
      have heq : (if hT : S.Nonempty then S.inf' hT fun v => (S.filter (Gᶜ.Adj v)).card else 0) =
          S.inf' hS fun v => (S.filter (Gᶜ.Adj v)).card := by
        simp only [hS, dite_true]
      rw [heq] at hle
      exact hle
    obtain ⟨v, hvS, hv_eq⟩ :=
      Finset.exists_mem_eq_inf' hS (fun v => (S.filter (Gᶜ.Adj v)).card)
    refine ⟨v, hvS, ?_⟩
    have hfilt : S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) = S.filter (Gᶜ.Adj v) := by
      refine Finset.filter_congr fun u _ => ?_
      simp only [SimpleGraph.compl_adj, ne_comm]
    rw [hfilt, ← hv_eq]
    exact hinf
  -- Helper 2: Every vertex has at least one neighbor (connected graph on > 3 vertices).
  have hAdj_exists : ∀ v : α, ∃ w : α, G.Adj v w := by
    intro v
    have hgt : 1 < (Finset.univ : Finset α).card := by
      simpa only [Finset.card_univ] using (by omega : 1 < Fintype.card α)
    obtain ⟨x, -, y, -, hxy⟩ := Finset.one_lt_card.mp hgt
    have hother : ∃ z : α, z ≠ v := by
      by_cases hxv : x = v
      · exact ⟨y, fun hy => hxy (hxv.trans hy.symm)⟩
      · exact ⟨x, hxv⟩
    obtain ⟨z, hzv⟩ := hother
    obtain ⟨p⟩ := h v z
    cases p with
    | nil => exact (hzv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  -- Helper 3: Extending any independent set S inside U to a maximal independent set of U.
  have hextend_max_indep : ∀ (U S : Finset α), S ⊆ U → G.IsIndepSet (S : Set α) →
      ∃ M : Finset α, S ⊆ M ∧ M ⊆ U ∧ G.IsIndepSet (M : Set α) ∧
        ∀ x ∈ U, x ∈ M ∨ ∃ y ∈ M, G.Adj x y := by
    intro U S hSU hS
    classical
    let cands : Finset (Finset α) :=
      U.powerset.filter fun M => S ⊆ M ∧ G.IsIndepSet (M : Set α)
    have hne : cands.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, Finset.Subset.refl S, hS⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hne
    have hM_sub : M ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
    obtain ⟨hSM, hM_ind⟩ := (Finset.mem_filter.mp hM_mem).2
    refine ⟨M, hSM, hM_sub, hM_ind, fun x hxU => ?_⟩
    by_cases hxM : x ∈ M
    · exact Or.inl hxM
    · right
      by_contra hno
      push Not at hno
      let M' := insert x M
      have hM'_ind : G.IsIndepSet (M' : Set α) := by
        intro u hu v hv hne hadj
        simp only [M', Finset.coe_insert, Set.mem_insert_iff] at hu hv
        rcases hu with rfl | huM <;> rcases hv with rfl | hvM
        · exact hne rfl
        · exact hno v (Finset.mem_coe.mp hvM) hadj
        · exact hno u (Finset.mem_coe.mp huM) hadj.symm
        · exact hM_ind huM hvM hne hadj
      have hM'_mem : M' ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxU hM_sub),
          Finset.Subset.trans hSM (Finset.subset_insert x M), hM'_ind⟩
      have hle : M'.card ≤ M.card := hM_max M' hM'_mem
      rw [Finset.card_insert_of_notMem hxM] at hle
      omega
  -- Reduce the integer inequality to the natural-number inequality i(G) + k ≤ q + 2.
  let k : ℕ := Nat.card (G.induce NB).ConnectedComponent
  suffices hmain : G.indepDominationNumber + k ≤ q + 2 by
    have hZ : (G.indepDominationNumber : ℤ) + (k : ℤ) ≤ (q : ℤ) + 2 := by exact_mod_cast hmain
    change (G.indepDominationNumber : ℤ) ≤ (q : ℤ) - (k : ℤ) + 2
    omega
  -- Handle k = 0 directly (picking one min-degree vertex in Gᶜ suffices).
  by_cases hk0 : k = 0
  · rw [hk0, add_zero]
    have huniv_ne : (Finset.univ : Finset α).Nonempty := by
      have hpos : 0 < (Finset.univ : Finset α).card := by
        rw [Finset.card_univ]; omega
      exact Finset.card_pos.mp hpos
    obtain ⟨v, -, hv_le⟩ := hSW_step Finset.univ huniv_ne
    obtain ⟨I, hvI, -, hI_ind, hI_dom⟩ := hextend_max_indep Finset.univ {v}
      (Finset.subset_univ _) (by simp [SimpleGraph.IsIndepSet])
    have hi_le : G.indepDominationNumber ≤ I.card :=
      Nat.sInf_le ⟨I, ⟨hI_ind, fun x => by
        rcases hI_dom x (Finset.mem_univ x) with hx | ⟨y, hy, hadj⟩
        · exact Or.inl (Finset.mem_coe.mpr hx)
        · exact Or.inr ⟨y, Finset.mem_coe.mpr hy, hadj⟩, rfl⟩⟩
    have hv_in : v ∈ I := hvI (Finset.mem_singleton_self v)
    have hsub : I.erase v ⊆ Finset.univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u := by
      intro u hu
      have ⟨huv, huI⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, fun hadj => ?_⟩
      exact hI_ind (Finset.mem_coe.mpr hv_in) (Finset.mem_coe.mpr huI) huv.symm hadj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_in] at hcard
    have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, hv_in⟩
    omega
  -- Now k ≥ 1. Enumerate the connected components of G.induce NB via Fin k.
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have : Finite (G.induce NB).ConnectedComponent :=
    Finite.of_surjective (G.induce NB).connectedComponentMk (fun c => Quot.exists_rep c)
  have : Fintype (G.induce NB).ConnectedComponent := Fintype.ofFinite _
  have hk_eq : Fintype.card (G.induce NB).ConnectedComponent = k :=
    (Nat.card_eq_fintype_card (α := (G.induce NB).ConnectedComponent)).symm
  let e : (G.induce NB).ConnectedComponent ≃ Fin k :=
    (Fintype.equivFin (G.induce NB).ConnectedComponent).trans (finCongr hk_eq)
  -- In every component c = e.symm r of G.induce NB, choose b r ∈ B in c and a r ∈ N(b r) in c.
  have hex_b : ∀ r : Fin k, ∃ u : α, ∃ huB : u ∈ B,
      (G.induce NB).connectedComponentMk ⟨u, Or.inl huB⟩ = e.symm r := by
    intro r
    obtain ⟨⟨x, hxNB⟩, hx_eq⟩ := Quot.exists_rep (e.symm r)
    rcases hxNB with hxB | ⟨u, huB, hux⟩
    · exact ⟨x, hxB, hx_eq⟩
    · refine ⟨u, huB, ?_⟩
      have hreach : (G.induce NB).Reachable ⟨u, Or.inl huB⟩ ⟨x, Or.inr ⟨u, huB, hux⟩⟩ :=
        SimpleGraph.Adj.reachable hux
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hx_eq
  choose b hbB hb_comp using hex_b
  choose a hba using fun r : Fin k => hAdj_exists (b r)
  -- Every vertex in N_G[b r] lies in NB and belongs to component e.symm r.
  have hNB_comp : ∀ (r : Fin k) (x : α), (x = b r ∨ G.Adj (b r) x) →
      ∃ hxNB : x ∈ NB, (G.induce NB).connectedComponentMk ⟨x, hxNB⟩ = e.symm r := by
    intro r x hx
    rcases hx with rfl | hbx
    · exact ⟨Or.inl (hbB r), hb_comp r⟩
    · refine ⟨Or.inr ⟨b r, hbB r, hbx⟩, ?_⟩
      have hreach : (G.induce NB).Reachable ⟨x, Or.inr ⟨b r, hbB r, hbx⟩⟩ ⟨b r, Or.inl (hbB r)⟩ :=
        SimpleGraph.Adj.reachable hbx.symm
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans (hb_comp r)
  -- Distinct components have disjoint and non-adjacent closed neighborhoods N_G[b r].
  have hdisj_N : ∀ (r1 r2 : Fin k), r1 ≠ r2 → ∀ (x y : α),
      (x = b r1 ∨ G.Adj (b r1) x) → (y = b r2 ∨ G.Adj (b r2) y) →
      x ≠ y ∧ ¬ G.Adj x y := by
    intro r1 r2 hne x y hx hy
    obtain ⟨hxNB, hxc⟩ := hNB_comp r1 x hx
    obtain ⟨hyNB, hyc⟩ := hNB_comp r2 y hy
    constructor
    · rintro rfl
      have : e.symm r1 = e.symm r2 := hxc.symm.trans hyc
      exact hne (e.symm.injective this)
    · intro hxy
      have hreach : (G.induce NB).Reachable ⟨x, hxNB⟩ ⟨y, hyNB⟩ :=
        SimpleGraph.Adj.reachable hxy
      have : e.symm r1 = e.symm r2 :=
        hxc.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hyc)
      exact hne (e.symm.injective this)
  -- Strong induction on U.card to construct an independent dominating set I of size ≤ q - k + 2.
  have hind : ∀ (m : ℕ) (U : Finset α), U.card = m →
      (∀ r : Fin k, a r ∈ U ∧ b r ∈ U) →
      (∀ x : α, x ∉ U → ∀ r : Fin k, x ≠ b r ∧ ¬ G.Adj x (b r)) →
      (∀ x : α, x ∉ U → 2 ≤ (Finset.univ.filter fun r : Fin k => G.Adj x (a r)).card) →
      ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧ G.IsDominating (I : Set α) ∧
        I.card + k ≤ q + 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U hU_card hInv1 hInv2 hInv3
      have hU_ne : U.Nonempty := ⟨a ⟨0, hk_pos⟩, (hInv1 ⟨0, hk_pos⟩).1⟩
      obtain ⟨v, hvU, hv_le⟩ := hSW_step U hU_ne
      let M : Finset α := U.filter fun u => u ≠ v ∧ ¬ G.Adj v u
      have hM_le : M.card ≤ q := hv_le
      let Js : Finset (Fin k) := Finset.univ.filter fun r : Fin k => a r ∈ M ∧ b r ∈ M
      by_cases hJs : k - 1 ≤ Js.card
      · -- Case 1: v has ≥ k - 1 pairs {a r, b r} inside M = U \ N_G[v].
        let S0 : Finset α := insert v (Js.image a)
        have hS0_sub : S0 ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxImg
          · exact hvU
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxImg
            exact (hInv1 r).1
        have hS0_ind : G.IsIndepSet (S0 : Set α) := by
          intro x hx y hy hxy hadj
          simp only [S0, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
            Finset.mem_image] at hx hy
          rcases hx with rfl | ⟨r1, hr1, rfl⟩ <;> rcases hy with rfl | ⟨r2, hr2, rfl⟩
          · exact hxy rfl
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).2.1).2.2 hadj
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).2.1).2.2 hadj.symm
          · have hr12 : r1 ≠ r2 := fun heq => hxy (congrArg a heq)
            exact (hdisj_N r1 r2 hr12 (a r1) (a r2)
              (Or.inr (hba r1)) (Or.inr (hba r2))).2 hadj
        obtain ⟨I, hS0_I, hI_U, hI_ind, hI_domU⟩ := hextend_max_indep U S0 hS0_sub hS0_ind
        have hI_dom : G.IsDominating (I : Set α) := by
          intro x
          by_cases hxU : x ∈ U
          · rcases hI_domU x hxU with hxI | ⟨y, hyI, hxy⟩
            · exact Or.inl (Finset.mem_coe.mpr hxI)
            · exact Or.inr ⟨y, Finset.mem_coe.mpr hyI, hxy⟩
          · right
            let X : Finset (Fin k) := Finset.univ.filter fun r : Fin k => G.Adj x (a r)
            have hX2 : 2 ≤ X.card := hInv3 x hxU
            have hInter_ne : (X ∩ Js).Nonempty := by
              by_contra hemp
              have hdisj : Disjoint X Js :=
                Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
              have hle_univ := Finset.card_le_card (Finset.subset_univ (X ∪ Js))
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hle_univ
              omega
            obtain ⟨r, hr⟩ := hInter_ne
            have hrX : r ∈ X := (Finset.mem_inter.mp hr).1
            have hrJ : r ∈ Js := (Finset.mem_inter.mp hr).2
            have haI : a r ∈ I :=
              hS0_I (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a hrJ))
            exact ⟨a r, Finset.mem_coe.mpr haI, (Finset.mem_filter.mp hrX).2⟩
        have hvI : v ∈ I := hS0_I (Finset.mem_insert_self v _)
        have hI_sub_M : I.erase v ⊆ M := by
          intro x hx
          have ⟨hxv, hxI⟩ := Finset.mem_erase.mp hx
          refine Finset.mem_filter.mpr ⟨hI_U hxI, hxv, fun hadj => ?_⟩
          exact hI_ind (Finset.mem_coe.mpr hvI) (Finset.mem_coe.mpr hxI) hxv.symm hadj
        have hB_sub_M : Js.image b ⊆ M := by
          intro x hx
          obtain ⟨r, hrJ, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hrJ).2.2
        have hIB_disj : Disjoint (I.erase v) (Js.image b) := by
          rw [Finset.disjoint_left]
          intro x hxI hxB
          have hxI' : x ∈ I := (Finset.mem_erase.mp hxI).2
          obtain ⟨r, hrJ, rfl⟩ := Finset.mem_image.mp hxB
          have haI : a r ∈ I :=
            hS0_I (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a hrJ))
          exact hI_ind (Finset.mem_coe.mpr hxI') (Finset.mem_coe.mpr haI)
            (G.ne_of_adj (hba r)) (hba r)
        have hb_inj : Set.InjOn b (Js : Set (Fin k)) := by
          intro r1 _ r2 _ heq
          by_contra hne
          exact (hdisj_N r1 r2 hne (b r1) (b r2) (Or.inl rfl) (Or.inl rfl)).1 heq
        have hB_card : (Js.image b).card = Js.card := Finset.card_image_of_injOn hb_inj
        have hU_le := Finset.card_le_card (Finset.union_subset hI_sub_M hB_sub_M)
        rw [Finset.card_union_of_disjoint hIB_disj, Finset.card_erase_of_mem hvI, hB_card] at hU_le
        have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, hvI⟩
        exact ⟨I, hI_ind, hI_dom, by omega⟩
      · -- Case 2: Js.card < k - 1; delete v from U and recurse.
        have hv_not_N : ∀ r : Fin k, v ≠ b r ∧ ¬ G.Adj v (b r) := by
          intro r0
          by_contra hhit
          have hv_in_N0 : v = b r0 ∨ G.Adj (b r0) v := by
            by_cases hvb : v = b r0
            · exact Or.inl hvb
            · right
              by_contra hna
              exact hhit ⟨hvb, fun h => hna h.symm⟩
          have herase_sub : (Finset.univ.erase r0 : Finset (Fin k)) ⊆ Js := by
            intro r hr
            have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
            have ha_disj := hdisj_N r r0 hne (a r) v (Or.inr (hba r)) hv_in_N0
            have hb_disj := hdisj_N r r0 hne (b r) v (Or.inl rfl) hv_in_N0
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨(hInv1 r).1, ha_disj.1, fun h => ha_disj.2 h.symm⟩
            · exact Finset.mem_filter.mpr ⟨(hInv1 r).2, hb_disj.1, fun h => hb_disj.2 h.symm⟩
          have hc := Finset.card_le_card herase_sub
          rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin] at hc
          omega
        have hv_ne_a : ∀ r : Fin k, v ≠ a r := by
          intro r hva
          exact (hv_not_N r).2 (hva ▸ (hba r).symm)
        have hv_deg2 : 2 ≤ (Finset.univ.filter fun r : Fin k => G.Adj v (a r)).card := by
          let X : Finset (Fin k) := Finset.univ.filter fun r : Fin k => G.Adj v (a r)
          have hdisj : Disjoint X Js := by
            rw [Finset.disjoint_left]
            intro r hrX hrJ
            have hadj : G.Adj v (a r) := (Finset.mem_filter.mp hrX).2
            have hna : ¬ G.Adj v (a r) := (Finset.mem_filter.mp (Finset.mem_filter.mp hrJ).2.1).2.2
            exact hna hadj
          have hunion : X ∪ Js = Finset.univ := by
            ext r
            simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            by_cases hadj : G.Adj v (a r)
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj⟩)
            · right
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨(hInv1 r).1, (hv_ne_a r).symm, hadj⟩
              · exact Finset.mem_filter.mpr ⟨(hInv1 r).2, (hv_not_N r).1.symm, (hv_not_N r).2⟩
          have hc : X.card + Js.card = k := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
          change 2 ≤ X.card
          omega
        have hlt : (U.erase v).card < m := by
          have hm_pos : 0 < m := hU_card ▸ Finset.card_pos.mpr ⟨v, hvU⟩
          rw [Finset.card_erase_of_mem hvU, hU_card]
          omega
        refine ih (U.erase v).card hlt (U.erase v) rfl ?_ ?_ ?_
        · intro r
          exact ⟨Finset.mem_erase.mpr ⟨(hv_ne_a r).symm, (hInv1 r).1⟩,
            Finset.mem_erase.mpr ⟨(hv_not_N r).1.symm, (hInv1 r).2⟩⟩
        · intro x hx r
          by_cases hxv : x = v
          · exact hxv ▸ hv_not_N r
          · have hxU : x ∉ U := fun hU => hx (Finset.mem_erase.mpr ⟨hxv, hU⟩)
            exact hInv2 x hxU r
        · intro x hx
          by_cases hxv : x = v
          · exact hxv ▸ hv_deg2
          · have hxU : x ∉ U := fun hU => hx (Finset.mem_erase.mpr ⟨hxv, hU⟩)
            exact hInv3 x hxU
  -- Apply the strong induction to U = Finset.univ.
  obtain ⟨I, hI_ind, hI_dom, hI_card⟩ := hind (Finset.univ : Finset α).card Finset.univ rfl
    (fun r => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x hx => (hx (Finset.mem_univ x)).elim)
    (fun x hx => (hx (Finset.mem_univ x)).elim)
  have hi_le : G.indepDominationNumber ≤ I.card :=
    Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom, rfl⟩⟩
  omega

end WrittenOnTheWallII.GraphConjecture434d
