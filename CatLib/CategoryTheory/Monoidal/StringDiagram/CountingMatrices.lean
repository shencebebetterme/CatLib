/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:05:00 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Natural number matrices with Kronecker tensor product

Entries count choices of labels. Composition sums over the intermediate
labels, including labels on wires internal to a closed diagram.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

structure Colors where
  carrier : Type
  [finite : Fintype carrier]

namespace Colors
attribute [instance] finite
instance : CoeSort Colors Type := ⟨carrier⟩

instance : Category.{0} Colors where
  Hom X Y := X → Y → ℕ
  id X i j := if i = j then 1 else 0
  comp f g i j := ∑ k, f i k * g k j
  id_comp f := by funext i j; simp
  comp_id f := by funext i j; simp
  assoc f g h := by
    funext i j
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

variable {W X Y Z : Colors}

def perm (e : X ≃ Y) : X ⟶ Y := fun i j => if e i = j then 1 else 0

theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    (f ≫ g) x z = ∑ y, f x y * g y z := rfl

@[simp] theorem perm_comp (e : X ≃ Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    (perm e ≫ g) x z = g (e x) z := by simp [comp_apply,perm]

@[simp] theorem comp_perm (f : X ⟶ Y) (e : Y ≃ Z) (x : X) (z : Z) :
    (f ≫ perm e) x z = f x (e.symm z) := by
  obtain ⟨y,rfl⟩ := e.surjective z
  simp [comp_apply,perm]

def permIso (e : X ≃ Y) : X ≅ Y where
  hom := perm e
  inv := perm e.symm
  hom_inv_id := by funext i j; rw [perm_comp]; simp only [perm,Equiv.symm_apply_apply]; rfl
  inv_hom_id := by funext i j; rw [perm_comp]; simp only [perm,Equiv.apply_symm_apply]; rfl

def prod (X Y : Colors) : Colors := ⟨X × Y⟩
def tensor (f : W ⟶ X) (g : Y ⟶ Z) : prod W Y ⟶ prod X Z :=
  fun a b => f a.1 b.1 * g a.2 b.2
def singleton : Colors := ⟨Unit⟩

instance : MonoidalCategoryStruct Colors where
  tensorObj := prod
  tensorHom := tensor
  whiskerLeft X _ _ f := tensor (𝟙 X) f
  whiskerRight f Y := tensor f (𝟙 Y)
  tensorUnit := singleton
  associator X Y Z := permIso (Equiv.prodAssoc X Y Z)
  leftUnitor X := permIso (Equiv.punitProd X)
  rightUnitor X := permIso (Equiv.prodPUnit X)

theorem tensor_apply (f : W ⟶ X) (g : Y ⟶ Z) (a : W × Y) (b : X × Z) :
    (f ⊗ₘ g) a b = f a.1 b.1 * g a.2 b.2 := rfl

theorem tensor_perm (e : W ≃ X) (i : Y ≃ Z) :
    perm e ⊗ₘ perm i = perm (X := W ⊗ Y) (Y := X ⊗ Z) (e.prodCongr i) := by
  funext a b
  rw [tensor_apply]
  have t : (e.prodCongr i) a = b ↔ e a.1 = b.1 ∧ i a.2 = b.2 := Prod.ext_iff
  by_cases u : e a.1 = b.1
  · by_cases v : i a.2 = b.2
    · rw [show perm e a.1 b.1 = 1 from ite_eq_left u,show perm i a.2 b.2 = 1 from ite_eq_left v]
      exact (ite_eq_left (t.mpr ⟨u,v⟩)).symm
    · have m := mt (fun q => (t.mp q).2) v
      rw [show perm i a.2 b.2 = 0 from ite_eq_right v,mul_zero]
      exact (ite_eq_right m).symm
  · have m := mt (fun q => (t.mp q).1) u
    rw [show perm e a.1 b.1 = 0 from ite_eq_right u,zero_mul]
    exact (ite_eq_right m).symm

theorem id_perm (X : Colors) : 𝟙 X = perm (Equiv.refl X) := rfl

theorem perm_trans (e : W ≃ X) (i : X ≃ Y) : perm e ≫ perm i = perm (e.trans i) := by
  funext a b
  rw [perm_comp]
  rfl

theorem id_unit (a b : (𝟙_ Colors).carrier) : (𝟙 (𝟙_ Colors)) a b = 1 := by
  change (if a = b then 1 else 0 : ℕ) = 1
  exact ite_eq_left (show (a : Unit) = b from @Subsingleton.elim Unit _ a b)

instance : MonoidalCategory Colors := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun X Y => tensor_perm (Equiv.refl X) (Equiv.refl Y))
  (id_tensorHom := by intros; rfl)
  (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := fun {X Y Z U V R} f g h k => by
    funext a b
    change (∑ i : Y × V, (f a.1 i.1 * g a.2 i.2) * (h i.1 b.1 * k i.2 b.2)) =
      (∑ i, f a.1 i * h i b.1) * (∑ j, g a.2 j * k j b.2)
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm ..)
  (associator_naturality := fun f g h => by
    funext a b
    erw [comp_perm,perm_comp]
    exact mul_assoc _ _ _)
  (leftUnitor_naturality := fun f => by
    funext a b
    erw [comp_perm,perm_comp]
    rw [tensor_apply,id_unit,one_mul]
    rfl)
  (rightUnitor_naturality := fun f => by
    funext a b
    erw [comp_perm,perm_comp]
    rw [tensor_apply,id_unit,mul_one]
    rfl)
  (pentagon := fun W X Y Z => by
    simp only [associator,permIso,id_perm,tensor_perm,perm_trans]
    rfl)
  (triangle := fun X Y => by
    simp only [associator,rightUnitor,leftUnitor,permIso,id_perm,tensor_perm,perm_trans]
    rfl)

end Colors
end CatLib.StringDiagram
