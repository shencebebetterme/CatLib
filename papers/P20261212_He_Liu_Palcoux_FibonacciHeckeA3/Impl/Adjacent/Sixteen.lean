/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Lift
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Uniqueness at rank sixteen in Proposition 6.2

The regular bimodule row on the four relevant vertices has squared norm
two and meets each of its two neighbors in one summand. The neighbors
have equal rows. This forces a summand supported exactly at the root.
The resulting algebra map avoids any choice of basis in the two-dimensional
multiplication channel of the nonunit summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions.Model
open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- A norm-two row meeting one other row once forces a root column if
all of its other neighbors coincide with that second row. -/
theorem forcesRoot_of_neighbors (r : Model) (p : Fin r.rank)
    (s : r.leftGram r.root r.root = 2)
    (a : r.leftGram r.root p = 1)
    (neigh : ∀ i, i = r.root ∨ r.leftGram r.root i = 0 ∨
      r.leftGram i i - r.leftGram p i - (r.leftGram i p - r.leftGram p p) = 0) :
    r.ForcesRoot := by
  intro J ft F nn gram
  have g (i k) : F i ⬝ᵥ F k = r.leftGram i k :=
    congrArg (fun M : Matrix (Fin r.rank) (Fin r.rank) ℤ => M i k) gram
  have lt : F r.root ⬝ᵥ F p < F r.root ⬝ᵥ F r.root := by rw [g, g, s, a]; decide
  obtain ⟨j, hj⟩ : ∃ j, F p j < F r.root j := by
    by_contra! h
    exact lt.not_ge (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (nn r.root j))
  have bound : F r.root j * F r.root j ≤ 2 :=
    (Finset.single_le_sum (f := fun l => F r.root l * F r.root l)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq ((g _ _).trans s)
  have zero := nn p j
  have one : F r.root j = 1 := by nlinarith
  refine ⟨j, fun i => ?_⟩
  split
  · subst i; exact one
  rename_i ne
  rcases neigh i with h | h | h
  · exact (ne h).elim
  · have le : F r.root j * F i j ≤ 0 :=
      (Finset.single_le_sum (f := fun l => F r.root l * F i l)
        (fun l _ => mul_nonneg (nn _ l) (nn _ l)) (Finset.mem_univ j)).trans_eq
          ((g _ _).trans h)
    rw [one, one_mul] at le
    exact le.antisymm (nn i j)
  · have eq : F i - F p = 0 := by
      apply dotProduct_self_eq_zero.mp
      simp only [sub_dotProduct, dotProduct_sub, g]
      exact h
    have e := congrFun (sub_eq_zero.mp eq) j
    omega

/-- Both endpoint choices satisfy the criterion. -/
theorem forcesRoot_sixteen (r : Model) (rank : r.rank = 16) : r.ForcesRoot := by
  have cases : r = .r16 ∨ r = .r16' :=
    (show ∀ q : Model, q.rank = 16 → q = .r16 ∨ q = .r16' from by
      intro q; cases q <;> decide) _ rank
  rcases cases with rfl | rfl
  · exact forcesRoot_of_neighbors .r16 (1 : Fin 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact forcesRoot_of_neighbors .r16' (1 : Fin 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)

universe v
variable {C : Type*} [Category.{v} C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

include unit sd fusion in
/-- Any two separable multiplications on the same rank-16 carrier
are isomorphic as unital algebras. -/
theorem algebra_iso_sixteen (r : Model) (rank : r.rank = 16)
    (A B : Mon C) (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities e r.profile A.X)
    (ob : GoldenRatio.HasMultiplicities e r.profile B.X) : Nonempty (A ≅ B) :=
  r.algebra_iso_of_gram e unit sd fusion A B sa sb oa ob (r.forcesRoot_sixteen rank)

variable {M N : Type*}
    [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    [Category.{v} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    (sm : ∀ x : M, IsFiniteSemisimple x) (sn : ∀ y : N, IsFiniteSemisimple y)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))

omit [Fintype (SimpleClass M)] [Fintype (SimpleClass N)] in
/-- Module equivalence preserves the labeled row. -/
theorem eq_of_equivalence (r s : Model)
    (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ))
    (g : Fin s.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (s.triple.N c i j : ℤ)) (E : ModuleEquivalence C M N) : r = s := by
  let : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  let d := SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence
  let p := (f.trans d).trans g.symm
  apply (r.isomorphic_iff s).mp
  refine ⟨p, ?_⟩
  intro c i j
  apply Nat.cast_injective (R := ℤ)
  rw [← hf, ← hg]
  simp only [p, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (ModuleEquivalence.moduleActionMatrix_map ℂ E (e (generator c)).rep (f j) (f i)).symm

include unit sd fusion sm sn im inn in
/-- Rank-16 lifts are equivalent exactly when they come from the same
adjacent pair, with colors held fixed. -/
theorem equivalent_iff_sixteen (r s : Model) (rank : r.rank = 16)
    (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ))
    (g : Fin s.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (s.triple.N c i j : ℤ)) :
    Nonempty (ModuleEquivalence C M N) ↔ r = s := by
  refine ⟨fun ⟨E⟩ => eq_of_equivalence e r s f hf g hg E, ?_⟩
  rintro rfl
  exact r.unique_of_gram e unit sd fusion sm sn im inn f hf g hg (r.forcesRoot_sixteen rank)

end CatLib.MoritaClassification.Actions.Model
