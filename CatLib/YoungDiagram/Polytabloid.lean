/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Subrepresentation

@[expose] public section
/-! # Specht modules as spans of polytabloids over a commutative ring -/

open Equiv MonoidAlgebra
open scoped MonoidAlgebra

/-- The place-permutation representation of `Sₙ` on `k[Fin n → X]`: `σ • {f} = {f ∘ σ⁻¹}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
-/
noncomputable def Representation.placePermutationFun (k : Type*) [CommRing k] (n : ℕ) (X : Type*) :
    Representation k (Perm (Fin n)) k[Fin n → X] :=
  letI := arrowAction (G := Perm (Fin n)) (A := Fin n) (B := X)
  Representation.ofMulAction k (Perm (Fin n)) (Fin n → X)

namespace YoungDiagram
variable (k : Type*) [CommRing k] (μ : YoungDiagram)

/-- The tabloid `{t}` of a numbering `t` of the cells of `μ` by `Fin n`, as its row function.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
-/
def tabloid (t : μ.cells ≃ Fin μ.cells.card) : Fin μ.cells.card → ℕ := fun a => (t.symm a).1.1

/-- The polytabloid `e_t = Σ_{π ∈ C_t} sgn(π) {π t}`, `C_t` the column stabiliser of `t`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
-/
noncomputable def polytabloid (t : μ.cells ≃ Fin μ.cells.card) : k[Fin μ.cells.card → ℕ] :=
  ∑ π ∈ Finset.univ.filter fun π : Perm (Fin μ.cells.card) =>
      ∀ a, (t.symm (π a)).1.2 = (t.symm a).1.2,
    (Perm.sign π : ℤ) • single (μ.tabloid (t.trans π)) 1

/-- The Specht module `S^μ` (Lusztig's `π_μ` over a field of characteristic `0`): the span of the
polytabloids, a subrepresentation of the tabloid permutation module, over any commutative ring.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
-/
noncomputable def spechtSubrep :
    Subrepresentation (Representation.placePermutationFun k μ.cells.card ℕ) where
  toSubmodule := Submodule.span k (Set.range (polytabloid k μ))
  apply_mem_toSubmodule σ v hv := by
    have key (t : μ.cells ≃ Fin μ.cells.card) : Representation.placePermutationFun k _ ℕ σ
        (polytabloid k μ t) = polytabloid k μ (t.trans σ) := by
      simp only [polytabloid, map_sum, map_zsmul, Representation.placePermutationFun,
        Representation.ofMulAction_single]
      refine Finset.sum_nbij' (fun π => σ * π * σ⁻¹) (fun π => σ⁻¹ * π * σ) ?_ ?_ ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun π h a => by
          simpa only [symm_trans, Perm.mul_apply, Perm.coe_inv, trans_apply, symm_apply_apply] using
            h (σ.symm a)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun π h a => by
          simpa only [Perm.mul_apply, Perm.coe_inv, symm_trans, trans_apply, symm_apply_apply] using
            h (σ a)
      · intro π _; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      · intro π _; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      · intro π _
        rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self,
          one_mul]
        congr 2; funext a
        show (t.symm (π.symm (σ.symm a))).1.1 = (t.symm (σ.symm ((σ * π * σ⁻¹).symm a))).1.1
        simp only [← Perm.inv_def]
        simp only [Perm.coe_inv, mul_inv_rev, inv_inv, Perm.coe_mul, Function.comp_apply,
          symm_apply_apply]
    have := Submodule.mem_map_of_mem (f := Representation.placePermutationFun k _ ℕ σ) hv
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t.trans σ, (key t).symm⟩

end YoungDiagram
