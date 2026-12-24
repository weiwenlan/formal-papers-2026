/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghan Ma, Buze Guo, Qinghai Liu,
   Yanmei Hong, "Rainbow pancyclicity in a graph collection under Ore's condition",
   arXiv:2612.38343 (v1), https://arxiv.org/abs/2612.38343. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2612_38343.Lem41c

/-!
# Theorem 1.2, Problem 1.1 and Theorem 1.1

* `theorem_1_2`: the main theorem of the paper (a rainbow version of Bondy's theorem): if
  `σ₂(Gᵢ) ≥ n` for every `i`, then `G` is rainbow pancyclic, or `n` is even and
  `G₁ = ⋯ = Gₙ = K_{n/2,n/2}`.
* `Problem_1_1` and `problem_1_1_answer`: Problem 1.1 (rainbow Ore problem) has an affirmative
  answer, by Theorem 3.1.
* `theorem_1_1`: Bondy's theorem (Theorem 1.1, cited in the paper), recovered as the special
  case `G₁ = ⋯ = Gₙ = G` of Theorem 1.2.

The paper proves Theorem 1.2 from the largest `k ∈ [3, n-1]` without a rainbow `k`-cycle; here
the same argument is run as a downward induction on the cycle length, starting from the rainbow
Hamiltonian cycle of Theorem 3.1 and descending with Lemma 4.1.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph

universe u

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- One descent step: unless `G` is the exceptional bipartite collection, a rainbow `r`-cycle
with `4 ≤ r ≤ n` yields a rainbow `(r-1)`-cycle (by Lemma 4.1). -/
theorem hasRainbowCycle_pred {n : ℕ} (hV : Fintype.card V = n) (G : Fin n → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (hσ : ∀ i, (n : ℕ∞) ≤ sigma2 (G i))
    (hB : ¬ (Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      ∀ i, G i = completeBipartiteOn A)) {r : ℕ} (hr4 : 4 ≤ r) (hrn : r ≤ n)
    (h : HasRainbowCycle G r) : HasRainbowCycle G (r - 1) := by
  by_contra hno
  obtain ⟨u, C, hC, hCr, hCR⟩ := h
  exact hB (lemma_4_1 hV G hσ hr4 hrn C hC hCr hCR
    fun u' C' h1 h2 h3 _ => hno ⟨u', C', h1, h2, h3⟩)

/-- Downward induction: unless `G` is the exceptional bipartite collection, there is a rainbow
`(n - d)`-cycle for every `d ≤ n - 3`. -/
theorem hasRainbowCycle_sub {n : ℕ} (hn : 3 ≤ n) (hV : Fintype.card V = n)
    (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hσ : ∀ i, (n : ℕ∞) ≤ sigma2 (G i))
    (hB : ¬ (Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      ∀ i, G i = completeBipartiteOn A)) (d : ℕ) (hd : d + 3 ≤ n) :
    HasRainbowCycle G (n - d) := by
  induction d with
  | zero =>
    obtain ⟨u, C, hC, hR⟩ := theorem_3_1 hn hV G hσ
    exact ⟨u, C, hC.isCycle, by rw [hC.length_eq, hV, Nat.sub_zero], hR⟩
  | succ d ih =>
    have h := hasRainbowCycle_pred hV G hσ hB (r := n - d) (by omega) (by omega) (ih (by omega))
    rwa [show n - d - 1 = n - (d + 1) by omega] at h

/-- **Theorem 1.2.** Let `n ≥ 3` and let `G = {G₁, …, Gₙ}` be a collection of not necessarily
distinct `n`-vertex graphs with the same vertex set `V`. If `σ₂(Gᵢ) ≥ n` for each `i ∈ [n]`,
then either `G` is rainbow pancyclic or `n` is even and `G₁ = ⋯ = Gₙ = K_{n/2,n/2}`, that is,
there is a partition `(A, B)` of `V` with `|A| = |B| = n/2` and `Gᵢ = K_{A,B}` for every `i`. -/
theorem theorem_1_2 {n : ℕ} (hn : 3 ≤ n) (hV : Fintype.card V = n) (G : Fin n → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (hσ : ∀ i, (n : ℕ∞) ≤ sigma2 (G i)) :
    IsRainbowPancyclic G ∨ (Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      ∀ i, G i = completeBipartiteOn A) := by
  by_cases hB : Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      ∀ i, G i = completeBipartiteOn A
  · exact Or.inr hB
  · refine Or.inl fun k hk3 hkn => ?_
    rw [hV] at hkn
    have h := hasRainbowCycle_sub hn hV G hσ hB (n - k) (by omega)
    rwa [Nat.sub_sub_self hkn] at h

/-- **Theorem 1.1** (Bondy, cited in the paper). Let `G` be a graph of order `n ≥ 3`. If
`σ₂(G) ≥ n`, then either `G` is pancyclic or `n` is even and `G = K_{n/2,n/2}`. It is the case
`G₁ = ⋯ = Gₙ = G` of Theorem 1.2. -/
theorem theorem_1_1 {n : ℕ} (hn : 3 ≤ n) (hV : Fintype.card V = n) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hσ : (n : ℕ∞) ≤ sigma2 G) :
    IsPancyclic G ∨ (Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      G = completeBipartiteOn A) := by
  rcases theorem_1_2 hn hV (fun _ => G) (fun _ => hσ) with h | ⟨he, A, h1, h2, hA⟩
  · refine Or.inl fun k hk3 hkn => ?_
    obtain ⟨u, C, hC, hl, φ, -, hφ⟩ := h k hk3 hkn
    have hE : ∀ e ∈ C.edges, e ∈ G.edgeSet := fun e he => hφ e (List.mem_toFinset.mpr he)
    exact ⟨u, C.transfer G hE, (Walk.isCycle_transfer hE).mpr hC,
      by rw [Walk.length_transfer, hl]⟩
  · exact Or.inr ⟨he, A, h1, h2, hA ⟨0, by omega⟩⟩

/-- **Problem 1.1.** Let `n ≥ 3` and let `G = {G₁, …, Gₙ}` be a collection of not necessarily
distinct `n`-vertex graphs with the same vertex set `V`. If `σ₂(Gᵢ) ≥ n` for each `i ∈ [n]`,
does `G` contain a rainbow Hamiltonian cycle? (The proposition "yes" for vertex types in
universe `u`.) -/
@[expose] def Problem_1_1 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (n : ℕ), 3 ≤ n → Fintype.card V = n →
    ∀ (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
      (∀ i, (n : ℕ∞) ≤ sigma2 (G i)) →
      ∃ (u : V) (C : (⊤ : SimpleGraph V).Walk u u),
        C.IsHamiltonianCycle ∧ IsRainbow G C.edges.toFinset

/-- Problem 1.1 has an affirmative answer: this is Theorem 3.1. -/
theorem problem_1_1_answer : Problem_1_1.{u} :=
  fun _ _ _ _ hn hV G _ hσ => theorem_3_1 hn hV G hσ

end Papers.arxiv_2612_38343
