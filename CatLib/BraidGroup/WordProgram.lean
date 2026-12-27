/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Garside/WordProblem/Proofs.
-/
module

public import CatLib.BraidGroup.Conjugacy
public import CatLib.GroupTheory.Garside.Representative
public import CatLib.BraidGroup.Garside.Correctness
public import CatLib.BraidGroup.Garside.Biautomatic
public import CatLib.Computability.RAM.Code
public import CatLib.BraidGroup.WordProgram.Sort

@[expose] public section

/-!
# Proof: a quadratic-time solution of the word problem of the braid groups

The program is `CatLib.RAM.program 28 8 CatLib.RAM.WordProgram.main`: a prologue that moves the word out of
the way of the variables, the statement `CatLib.RAM.WordProgram.main` of the language of
`CatLib.Computability.RAM.Code`, which carries out Thurston's algorithm in the form of
`CatLib.BraidGroup.Garside.WordAlgorithm`, and the copy of the answer to the cell `0`.
-/

namespace CatLib.ArtinBraid

open CatLib.RAM CatLib.RAM.WordProgram

/-- **Polynomial-time solution of the word problem** (Epstein et al., Proposition 9.5.1, as
quoted by Birman, Ko and Lee), proved, with the program `CatLib.RAM.program 28 8 CatLib.RAM.WordProgram.main`.

Route: Thurston's algorithm, as in chapter 9 of Epstein et al. It rests on Garside's theorems on
the positive braids, which have cancellation and least common multiples
(`CatLib.ArtinBraid.garsideSystem_positive`). The word is turned, letter by letter, into a power of `Δ` times a
left-weighted list of simple braids, which are kept as tables of permutations
(`CatLib.ArtinBraid.WordAlgorithm.mk_eq_permState`). The simple braid of a new
letter is pushed through the list by the rule that the first factor of a product of two simple
braids is its greatest common left divisor with `Δ`
(`Garside.Perm.GarsideSystem.isGcd_permBraid_mul`,
`Garside.Perm.GarsideSystem.isPadded_cascadePerm`), a meet in the lattice of the statement;
on two permutations this meet is found by Thurston's merge sort with running maxima and
minima (`CatLib.Garside.WeakMeet.exists_perm_sort`,
`CatLib.ArtinBraid.WordAlgorithm.exists_isGreatestAdmissible_pairStep`), which makes at most
`Nat.log 2 n + 1` passes of linear cost. The word is trivial exactly when the list is that of
a power of `Δ` (`Garside.Perm.GarsideSystem.prod_map_permBraid_eq_pow_iff`,
`CatLib.ArtinBraid.WordAlgorithm.accepts_iff`). The braid group is biautomatic by the language of these
normal forms (`CatLib.ArtinBraid.isBiautomatic_braidGroup`, from `Garside.Summit.Hyp.isBiautomatic`), and
it is a lattice by Garside's least common multiples (`CatLib.ArtinBraid.exists_lattice_positiveSubmonoid`,
from `Garside.Summit.Hyp.exists_lattice`). On the machine, the algorithm is written in a
language with variables and arrays (`CatLib.RAM.WordProgram.main`) and shown to compute the
functions of `CatLib.BraidGroup.Garside.WordAlgorithm` within the time bound
(`CatLib.RAM.WordProgram.main_spec`, `CatLib.RAM.WordProgram.sortsWithin`); the translation to instructions
keeps results and times (`CatLib.RAM.Run.exec`), a prologue moves the word out of the cells of the
variables (`CatLib.RAM.haltsIn_program`), and one constant serves all inputs
(`CatLib.RAM.exists_const_haltsIn_program`, `CatLib.RAM.nested_time_le`). Departures: the word is read from
the right and the simple braid of a letter is multiplied on the left, so that one passage
through the factors per letter suffices; an inverse letter `(σ j)⁻¹` is written
`Δ⁻¹ * (Δ * (σ j)⁻¹)` and the powers of `Δ⁻¹` are collected on the left, which exchanges `j`
and `n - 2 - j` (`CatLib.ArtinBraid.WordAlgorithm.σ_mul_garside_inv_pow`); the list is not trimmed: it
keeps one factor for each letter, with factors `Δ` at its beginning and `1` at its end
(`Garside.Perm.IsPadded`), and the final test compares it with a power of `Δ`; the automatic
structure is not used by the algorithm, whose cost for one letter is bounded by the number of
factors. -/
theorem word_problem_quadratic_time :
    (∃ (P : List (Σ f, CatLib.RAM.Instruction f)) (C : ℕ), ∀ (n : ℕ), 2 ≤ n →
        ∀ W : List (Fin (n - 1) × Bool), W ≠ [] →
          ∃ (t : ℕ) (m' : ℕ → ℤ),
            CatLib.RAM.HaltsIn P
                (fun a => ((n : ℤ) :: (W.length : ℤ) ::
                  W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))).getD a 0)
                t m' ∧
              t ≤ C * (W.length ^ 2 * n * Nat.log 2 n) ∧
              (∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)),
                CatLib.RAM.exec P
                    (fun a => ((n : ℤ) :: (W.length : ℤ) ::
                      W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))).getD
                        a 0)
                    k = some s →
                  ∀ a : ℕ, (s.2 a).natAbs ≤ (n + W.length) ^ C) ∧
              (m' 0 = 1 ∨ m' 0 = 0) ∧
              (m' 0 = 1 ↔ GroupOn.mk n (FreeGroup.mk W) = 1)) ∧
      ∀ n : ℕ, 2 ≤ n →
        Group.IsBiautomatic (GroupOn n) ∧
          ∃ L : Lattice (GroupOn n), ∀ a b : GroupOn n,
            L.le a b ↔ a⁻¹ * b ∈ positiveSubmonoid n := by
  refine ⟨?_, fun n hn => ⟨isBiautomatic_braidGroup n hn, exists_lattice_positiveSubmonoid n hn⟩⟩
  obtain ⟨C, hC⟩ := exists_const_haltsIn_program (main := main) (V := 28) (R := 8) (k := 2)
    (c := 2 * (80 + 12) + 24 + 16 + 21 + 46 + 7) (by norm_num) (by norm_num) rfl
    (fun n w => ∀ x ∈ w, x ≠ 0 ∧ |x| < n)
    (fun n w => if WordAlgorithm.accepts n w = true then 1 else 0)
    (fun n L => L ^ 2 * n * Nat.log 2 n)
    (fun n L hn hL => by
      have hlg : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
      have h₁ : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
      have h₂ : L ^ 2 ≤ L ^ 2 * n := Nat.le_mul_of_pos_right _ (by omega)
      have h₃ : L ^ 2 * n ≤ L ^ 2 * n * Nat.log 2 n := Nat.le_mul_of_pos_right _ hlg
      omega)
    (fun n w B hn hw hok hB s h0 h1 h => by
      have hL : 1 ≤ w.length := List.length_pos_iff.mpr hw
      have hlg : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
      have hfit : Fits n w.length fun _ => (w.length + 2) * (n + 2) :=
        ⟨by nlinarith, by nlinarith, fun _ _ _ => by nlinarith⟩
      have hB' : 2 * n + w.length * n + w.length + 2 ≤ B := by
        refine le_trans ?_ hB
        have e : (n + w.length) ^ 2 = n * n + 2 * (n * w.length) + w.length * w.length := by
          ring
        have h₁ : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
        have h₂ : 2 * w.length ≤ n * w.length := Nat.mul_le_mul_right _ hn
        have h₃ : 1 * 1 ≤ w.length * w.length := Nat.mul_le_mul hL hL
        have h₄ : w.length * n = n * w.length := Nat.mul_comm _ _
        omega
      obtain ⟨s', t, hrun, ht, hs'⟩ := main_spec hfit (sortsWithin hfit (by omega)) h0 h1
        (fun i hi => by rw [zero_add, h i hi, List.getD_eq_getElem _ _ hi]) rfl hok hB'
      refine ⟨s', t, hrun, le_trans ht ?_, hs'⟩
      have e : (Nat.log 2 n + 1) * (80 * n + 12) + 2 + 24 * n + 14 =
          (Nat.log 2 n + 1) * (80 * n + 12) + 24 * n + 16 := by omega
      rw [e]
      exact nested_time_le (by omega) hL hlg)
  refine ⟨program 28 8 main, C, fun n hn W hW => ?_⟩
  have hletters : ∀ x ∈ W.map fun x : Fin (n - 1) × Bool =>
      cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1)), x ≠ 0 ∧ |x| < n := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    have := y.1.isLt
    cases y.2
    · simp only [Bool.cond_false]
      rw [abs_neg, abs_of_nonneg (by omega)]
      omega
    · simp only [Bool.cond_true]
      rw [abs_of_nonneg (by omega)]
      omega
  obtain ⟨t, m', hhalt, ht, hans⟩ := hC n _ hn (by simpa using hW) hletters
    (fun x hx => ⟨(hletters x hx).1, by
      have := (hletters x hx).2
      rw [Int.abs_eq_natAbs] at this
      omega⟩)
  rw [List.length_map] at hhalt ht
  refine ⟨t, m', hhalt.1, ht, hhalt.2, ?_, ?_⟩
  · rw [hans]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hans, ← WordAlgorithm.accepts_iff n hn W]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

end CatLib.ArtinBraid
