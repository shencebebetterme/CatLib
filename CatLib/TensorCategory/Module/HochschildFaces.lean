/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:15:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.Hochschild
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two outer actions and internal faces of the Hochschild differential

With the tensor powers associated to the right, the internal faces multiply
successive factors. The last face moves the last factor past the trailing
tensor unit before applying the right action of the coefficient bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)

/-- Insert the algebra unit in the last bar slot. -/
def insert : (n : ℕ) → power A n ⟶ (barTerm A n).A
  | 0 => η[A.X]
  | n+1 => A.X ◁ insert n

/-- Remove the trailing tensor unit to view the last factor as the bar slot. -/
def trim : (n : ℕ) → power A (n+1) ≅ (barTerm A n).A
  | 0 => ρ_ A.X
  | n+1 => whiskerLeftIso A.X (trim n)

/-- Reassociate to split off the final algebra factor. -/
def splitLast (n : ℕ) : power A (n+1) ≅ power A n ⊗ A.X :=
  trim A n ≪≫ ((rightModuleMonad A.X).forget.mapIso (freeIso A n)).symm

private theorem free_unit (n : ℕ) :
    (rightModuleMonad A.X).η.app (power A n) ≫ (freeIso A n).hom.f = insert A n := by
  induction n with
  | zero =>
    change ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η[A.X]) ≫ (λ_ A.X).hom = η[A.X]
    simp [unitors_equal]
  | succ n ih =>
    change ((ρ_ (A.X ⊗ power A n)).inv ≫ (A.X ⊗ power A n) ◁ η[A.X]) ≫
      (α_ A.X (power A n) A.X).hom ≫ (𝟙 A.X ⊗ₘ (freeIso A n).hom.f) = _
    change ((ρ_ (power A n)).inv ≫ (power A n) ◁ η[A.X]) ≫ (freeIso A n).hom.f = _ at ih
    rw [id_tensorHom,Category.assoc,associator_naturality_right_assoc,rightUnitor_tensor_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change _ = _ ◁ insert A n
    rw [← ih]
    simp only [whiskerLeft_comp,Category.assoc]

section
variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (M : Bimod A A)

@[simp] theorem restrict_bar (n : ℕ) (g : barTerm A n ⟶ (bimodule A M).A) :
    (cochainEquiv A k M n).symm g = insert A n ≫ g.f := by
  change ((rightModuleMonad A.X).adj.homEquiv (power A n) (bimodule A M).A)
    ((freeIso A n).hom ≫ g ≫ 𝟙 _) = _
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Category.comp_id]
  change (rightModuleMonad A.X).η.app (power A n) ≫ (freeIso A n).hom.f ≫ g.f = _
  rw [← Category.assoc,free_unit]

theorem extend_bar (n : ℕ) (f : power A n ⟶ M.X) :
    (cochainEquiv A k M n f).f = (freeIso A n).inv.f ≫ f ▷ A.X ≫ M.actRight := by
  change (((freeIso A n).inv ≫
    (((rightModuleMonad A.X).adj.homEquiv (power A n) (bimodule A M).A).symm f)) ≫ 𝟙 _).f = _
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Category.comp_id]
  rfl

/-- Alternating sum of the internal faces (without the two actions). -/
def middle : (n : ℕ) → power A (n+1) ⟶ power A n
  | 0 => 0
  | n+1 => (show power A (n+2) ⟶ power A (n+1) from (α_ A.X A.X (power A n)).inv ≫ μ[A.X] ▷ power A n) - (show power A (n+2) ⟶ power A (n+1) from A.X ◁ middle n)

private theorem insert_tail (n : ℕ) :
    insert A (n+1) ≫ (MonadBar.tail (leftMonad A) (regular A) n).f =
      middle A n ≫ insert A n + ((-1 : ℤ)^n) • (trim A n).hom := by
  induction n with
  | zero =>
    change (A.X ◁ η[A.X]) ≫ μ[A.X] = (0 : A.X ⊗ 𝟙_ C ⟶ 𝟙_ C) ≫ η[A.X] + ((-1 : ℤ)^0) • (ρ_ A.X).hom
    simp
  | succ n ih =>
    change (A.X ◁ A.X ◁ insert A n) ≫ ((show (barTerm A (n+2)).A ⟶ (barTerm A (n+1)).A from (α_ A.X A.X (barTerm A n).A).inv ≫
      (μ[A.X] ⊗ₘ 𝟙 _)) - (show (barTerm A (n+2)).A ⟶ (barTerm A (n+1)).A from 𝟙 A.X ⊗ₘ (MonadBar.tail (leftMonad A) (regular A) n).f)) =
      (show power A (n+2) ⟶ (barTerm A (n+1)).A from ((show power A (n+2) ⟶ power A (n+1) from (α_ A.X A.X (power A n)).inv ≫ μ[A.X] ▷ power A n) - (show power A (n+2) ⟶ power A (n+1) from A.X ◁ middle A n)) ≫
        (A.X ◁ insert A n)) + (show power A (n+2) ⟶ (barTerm A (n+1)).A from ((-1 : ℤ)^(n+1)) • (A.X ◁ (trim A n).hom))
    rw [tensorHom_id,id_tensorHom,Preadditive.comp_sub,Preadditive.sub_comp,
      associator_inv_naturality_right_assoc,whisker_exchange,Category.assoc]
    simp only [← whiskerLeft_comp]
    change _ - A.X ◁ (insert A (n+1) ≫ _) = _
    rw [ih]
    simp only [MonoidalPreadditive.whiskerLeft_add, pow_succ, mul_neg_one, neg_smul]
    change _ - (_ + (tensorLeft A.X).map _) = _
    rw [Functor.map_zsmul]
    change _ - (_ + ((-1 : ℤ)^n) • (A.X ◁ (trim A n).hom)) = _
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (_ - _)]

/-- Formula (7.79), including multiplication at both ends for regular coefficients. -/
theorem differential_eq (n : ℕ) (f : power A n ⟶ M.X) :
    differential A k M n f = (show power A (n+1) ⟶ M.X from A.X ◁ f ≫ M.actLeft) - (middle A n ≫ f) -
      ((-1 : ℤ)^n) • ((splitLast A n).hom ≫ f ▷ A.X ≫ M.actRight) := by
  let g := cochainEquiv A k M n f
  have hf : insert A n ≫ g.f = f :=
    (restrict_bar A k M n g).symm.trans ((cochainEquiv A k M n).symm_apply_apply f)
  change (cochainEquiv A k M (n+1)).symm
    (MonadBar.linearDifferential (leftMonad A) (regular A) (bimodule A M) k n g) = _
  rw [restrict_bar]
  change insert A (n+1) ≫ ((show (barTerm A (n+1)).A ⟶ M.X from (𝟙 A.X ⊗ₘ g.f) ≫ M.actLeft) -
    (show (barTerm A (n+1)).A ⟶ M.X from (MonadBar.tail (leftMonad A) (regular A) n).f ≫ g.f)) = _
  rw [id_tensorHom,Preadditive.comp_sub,← Category.assoc,← Category.assoc,
    insert_tail,Preadditive.add_comp,Preadditive.zsmul_comp,
    Category.assoc (middle A n) (insert A n) g.f,hf]
  change (A.X ◁ insert A n ≫ A.X ◁ g.f) ≫ M.actLeft - _ = _
  rw [← whiskerLeft_comp,hf,sub_add_eq_sub_sub]
  change _ - ((-1 : ℤ)^n) • ((trim A n).hom ≫ (cochainEquiv A k M n f).f) = _
  rw [extend_bar]
  simp only [splitLast,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_inv,Category.assoc]
  rfl

end
end CatLib.InternalHochschild
