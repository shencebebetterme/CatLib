/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.VectorWedge
public import CatLib.Modular.WZW.Realizable

/-! # Simple highest modules in types C and D

The first fundamental representation is minuscule. Alternating its first
`i+1` positive letters realizes the corresponding fundamental highest
weight, up to the spin nodes in D, which are themselves minuscule.
Tensoring these vectors and taking simple constituents realizes every
WZW label of the two families.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType) {k : ℕ}

/-- Wedge the first vector module up to a given node. Only the rows strictly
before the endpoint have to be those of the linear chain. -/
theorem realizable_chain_permuted (π : Equiv.Perm (Fin t.rank)) (i : Fin t.rank) (hk : 1 ≤ k)
    (hc : t.comark (π ⟨0,t.rank_pos⟩) = 1) (hm : t.dualMark (π ⟨0,t.rank_pos⟩) = 1)
    (hA : ∀ l, l < i → ∀ j, t.cartan (π l) (π j) =
      if j = l then 2 else if l.val + 1 = j.val ∨ j.val + 1 = l.val then -1 else 0)
    (hd : ∀ l, l < i → t.d (π l) = 1) : Realizable (t.quantumDatum k) (Pi.single (π i) 1) := by
  let z : Fin t.rank := π ⟨0,t.rank_pos⟩
  let b : Weight t k := ⟨Pi.single z 1, by
    simpa [level, Pi.single_apply, z, hc] using hk⟩
  have hb : b.IsMinuscule := by
    rw [b.minuscule_iff]
    simp [Weight.dualLevel, b, Pi.single_apply, z, hm]
  have h : (b.minusculeOrbit hb).VectorChain (t.quantumDatum k) π i b.orbitTop := by
    refine ⟨?_,hA,?_⟩
    · intro j
      rw [b.minusculeOrbit_top]
      simp [b, z, Pi.single_apply, π.injective.eq_iff, Fin.ext_iff]
    · intro l hl
      change t.q k ^ t.d (π l) = t.q k
      rw [hd l hl, pow_one]
  exact h.realizable

variable {n : ℕ}

/-- The quantum exterior tensors realize all fundamental weights of C. -/
theorem realizable_fundamental_C (hn : 2 ≤ n) (hk : 1 ≤ k) (i : Fin n) :
    Realizable ((C n hn).quantumDatum k) (Pi.single i 1) := by
  apply (C n hn).realizable_chain_permuted (Equiv.refl _) i hk rfl
  · simp [dualMark, dualNode, langlandsDual, mark, comark, corootScale, d,
      lacing, show 1 ≠ n by omega]
  · intro l hl j
    simp only [cartan, CartanMatrix.C, Matrix.of_apply, rank, Equiv.refl_apply] at *
    grind
  · intro l hl
    simp only [d, rank, Equiv.refl_apply] at *
    rw [ite_eq_right (by omega)]

/-- In D the two spin nodes use their minuscule modules. The other
fundamental weights are realized by the vector wedges. -/
theorem realizable_fundamental_D (hn : 4 ≤ n) (hk : 1 ≤ k) (i : Fin n) :
    Realizable ((D n hn).quantumDatum k) (Pi.single i 1) := by
  by_cases hi : n ≤ i.val + 2
  · let b : Weight (.D n hn) k := ⟨Pi.single i 1, by
      change (∑ j : Fin n, (D n hn).comark j * (Pi.single i 1 : Fin n → ℕ) j) ≤ k
      simpa [Pi.single_apply, comark, hi] using hk⟩
    apply b.realizable_minuscule
    rw [b.minuscule_iff]
    change (∑ j : Fin n, (D n hn).dualMark j * (Pi.single i 1 : Fin n → ℕ) j) ≤ 1
    simp [Pi.single_apply, dualMark, dualNode, langlandsDual, mark, comark, hi,
      corootScale, d, lacing]
  apply (D n hn).realizable_chain_permuted (Equiv.refl _) i hk
  · simp [comark]
  · simp [dualMark, dualNode, langlandsDual, mark, comark, corootScale, d, lacing]
  · intro l hl j
    simp only [cartan, CartanMatrix.D, Matrix.of_apply, rank, Equiv.refl_apply] at *
    grind
  · exact fun _ _ => rfl

end DynkinType

namespace Weight
variable {n k : ℕ}

section C
variable {hn : 2 ≤ n} (a : Weight (.C n hn) k)

theorem realizable_C : Realizable ((DynkinType.C n hn).quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i hi =>
    DynkinType.realizable_fundamental_C hn (a.comark_le i hi) i

theorem highestVector_ne_zero_C : a.highestVector ≠ 0 := a.realizable_C.highestVector_ne_zero

theorem exists_simple_C :
    ∃ X : (DynkinType.C n hn).WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_C.simple

end C

section D
variable {hn : 4 ≤ n} (a : Weight (.D n hn) k)

theorem realizable_D : Realizable ((DynkinType.D n hn).quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i hi =>
    DynkinType.realizable_fundamental_D hn
      (((DynkinType.D n hn).comark_pos i).trans_le (a.comark_le i hi)) i

theorem highestVector_ne_zero_D : a.highestVector ≠ 0 := a.realizable_D.highestVector_ne_zero

theorem exists_simple_D :
    ∃ X : (DynkinType.D n hn).WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_D.simple

end D

end Weight
end CatLib.WZW
