/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:40:17 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Tensor

/-! # Matrix coalgebra decompositions in the kernel -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace TensorExactSequence
open MatrixCoefficient UnitHom.Small IsSumOfTensorUnits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L : D ⥤ C} (a : L ⊣ F)
local notation "W" => fiber k (i := i) (F := F)
local notation "J" => i ⋙ F
local notation "T" => a.toMonad
local notation "P" => L.obj (𝟙_ D)
local notation "K" => F.obj (P)
local notation "U" => 𝟙_ D

theorem dual_vectors {V : D} (t : IsSumOfTensorUnits V)
    {n : ℕ} (b : Module.Basis (Fin n) k (space k V)) :
    ∃ (u : Fin n → (𝟙_ D ⟶ V)) (p : Fin n → (V ⟶ 𝟙_ D)),
      (∑ j, p j ≫ u j) = 𝟙 V ∧ (∀ j, coord k V (u j) = b j) ∧
      ∀ j, functional k V (p j) = b.coord j := by
  let u j := (coord k V).symm (b j)
  let z := (dualEquiv k t).trans (coord k V).symm.dualMap
  let p j := z.symm (b.coord j)
  have a (j) : coord k V (u j) = b j := (coord k V).apply_symm_apply _
  have d (j) : functional k V (p j) = b.coord j := z.apply_symm_apply _
  refine ⟨u,p,?_,a,d⟩
  apply t.ext
  intro x
  apply (coord k V).injective
  rw [Preadditive.comp_sum,comp_id,map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (b.sum_repr (coord k V x))
  intro j _
  rw [← assoc,← scalar_smul k (x ≫ p j),Linear.smul_comp,id_comp,map_smul,a]
  have e := functional_coord k V (p j) x
  rw [d] at e
  rw [← e]
  rfl

theorem entry_comul (X : B) :
    ∃ (n : ℕ) (u : Fin n → (𝟙_ D ⟶ F.obj (i.obj X))) (p : Fin n → (F.obj (i.obj X) ⟶ 𝟙_ D)),
      (∑ j, p j ≫ u j) = 𝟙 _ ∧ ∀ f v,
        Coalgebra.comul (R := k) (s.entry k X f v) =
        ∑ j, s.entry k X f (u j) ⊗ₜ[k] s.entry k X (p j) v := by
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  let (Y : B) : FiniteDimensional k ((W).obj Y) := UnitHom.Small.finite k _
  let b := Module.finBasis k ((W).obj X)
  obtain ⟨u,p,r,t,w⟩ := dual_vectors k (s.trivial X) b
  refine ⟨_,u,p,r,fun f v => ?_⟩
  refine (comul_coeff_of_basis (W) X b (functional k _ f) (coord k _ v)).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  erw [← t j,← w j]
  rfl

theorem entry_counit (X : B) (f : F.obj (i.obj X) ⟶ 𝟙_ D) (v : 𝟙_ D ⟶ F.obj (i.obj X)) :
    Coalgebra.counit (R := k) (s.entry k X f v) = scalar k (v ≫ f) := by
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  let (Y : B) : FiniteDimensional k ((W).obj Y) := UnitHom.Small.finite k _
  exact (counit_coeff (W) X (functional k _ f) (coord k _ v)).trans (functional_coord k _ f v)

end TensorExactSequence
end CatLib