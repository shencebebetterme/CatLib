/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:27:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SchurAnnihilator
public import CatLib.CategoryTheory.Monoidal.OrthogonalLines

/-! # Permutation identities persist under symmetric tensor functors

Transport along the tensor-power comparison isomorphism. A vanishing
Schur functor thus bounds the number of independent line summands after
every nonzero extension of scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorPermutation
open CategoryTheory MonoidalCategory BraidedCategory Equiv InvolutiveCrossing AlternatingPower
open AdjacentRelations
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X : C} {n : ℕ}
open scoped MonoidAlgebra
open Limits Functor.LaxMonoidal
variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C ⥤ D) [F.Braided]

theorem functor_adjacent (X : C) (n i : ℕ) (hi : i+1 < n) :
    (tensorCrossing (F.obj X)).adjacent (𝟙_ D) n i ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map ((tensorCrossing X).adjacent (𝟙_ C) n i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | succ i =>
      let c := (comparison F X n).hom
      change (tensorCrossing _).adjacent _ n i ▷ _ ≫ c ▷ _ ≫ μ F _ X =
        (c ▷ _ ≫ μ F _ X) ≫ F.map ((tensorCrossing X).adjacent _ n i ▷ X)
      rw [← comp_whiskerRight_assoc, ih i (by omega), comp_whiskerRight,
        Category.assoc, Category.assoc, μ_natural_left]
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let c := (comparison F X n).hom
        let a := μ F (obj X n) X
        change rightSwap _ _ ≫ (c ▷ _ ≫ a) ▷ _ ≫ μ F _ X =
          ((c ▷ _ ≫ a) ▷ _ ≫ μ F _ X) ≫ F.map (rightSwap X (obj X n))
        have h := (tensorCrossing (F.obj X)).natural c
        change (c ▷ _) ▷ _ ≫ rightSwap _ _ = rightSwap _ _ ≫ (c ▷ _) ▷ _ at h
        unfold a
        rw [comp_whiskerRight, Category.assoc, ← Category.assoc, ← h, Category.assoc,
          AlternatingPower.map_swap, Category.assoc, Category.assoc]

theorem functor_permutation (X : C) (σ : Perm (Fin n)) :
    (permutation (F.obj X) n σ).asHom ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map (permutation X n σ).asHom := by
  have mem : σ ∈ generated n (transposition n) := by rw [generated_transposition]; trivial
  induction mem using Submonoid.closure_induction_left with
  | one => simp
  | mul_left a ha b _ ih =>
    obtain ⟨i,hi,rfl⟩ := ha
    rw [map_mul, map_mul, End.mul_asHom, End.mul_asHom, Category.assoc, F.map_comp]
    unfold permutation at *
    rw [permutationAction_adjacent _ _ _ _ hi, permutationAction_adjacent _ _ _ _ hi,
      functor_adjacent F X n i hi, ← Category.assoc, ih, Category.assoc]

variable (k : Type*) [Field k] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D] [F.Additive] [F.Linear k]

theorem functor_action {ι : Type*} (X : C) (l : ι ≃ Fin n) (a : k[Perm ι]) :
    (action k (F.obj X) l a).asHom ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map (action k X l a).asHom := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b h j =>
    rw [map_add, map_add, End.add_asHom, End.add_asHom, F.map_add, Preadditive.add_comp,
      Preadditive.comp_add, h, j]
  | single g c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def,
      map_smul, map_smul, action_of, action_of, End.smul_asHom, End.smul_asHom,
      F.map_smul, Linear.smul_comp, Linear.comp_smul, functor_permutation]

variable {k}

theorem HasRelation.map (h : HasRelation k X n) : HasRelation k (F.obj X) n := by
  obtain ⟨a,c,ha⟩ := h
  refine ⟨a,c,?_⟩
  apply (End.linearEquiv (R := k)).injective
  rw [map_zero]
  apply (cancel_mono (comparison F X n).hom).mp
  change (action _ _ _ _).asHom ≫ _ = _
  rw [functor_action F k, ha, End.zero_asHom,F.map_zero, comp_zero,zero_comp]

theorem HasRelation.bound [MonoidalPreadditive C] (h : HasRelation k X n)
    (nz : ¬ IsZero (𝟙_ C)) (D : OrthogonalLines X n) : False := by
  obtain ⟨a,c,ha⟩ := h
  have zero : a = 0 := D.faithful_action k (Equiv.refl _) nz (ha.trans (map_zero _).symm)
  rw [zero] at c
  exact zero_ne_one c

end CatLib.TensorPermutation
