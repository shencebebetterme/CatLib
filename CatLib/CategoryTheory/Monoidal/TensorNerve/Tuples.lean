/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:06:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Cut
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The equivalence between tensor diagrams and tuples of objects

The empty tuple maps to the tensor unit. Adding each successive head
uses the equivalence obtained by cutting the initial interval.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram

/-- The diagram on a single vertex. -/
def empty (C : Type*) [Category* C] [MonoidalCategory C] : Strings C 0 where
  edge _ := 𝟙_ C
  unit _ := Iso.refl _
  mul _ _ := λ_ (𝟙_ C)
  left _ := by simp
  right _ := by simp; monoidal
  assoc _ _ _ := by monoidal

/-- Every length-zero diagram is canonically isomorphic to the chosen one. -/
def emptyIso (X : Strings C 0) : empty C ≅ X := by
  let e : ∀ {i j : Fin 1} (a : i ≤ j), (empty C).edge a ≅ X.edge a := by
    intro i j a
    obtain rfl : i = j := Fin.ext (by omega)
    exact X.unit i
  refine isoOfApp {
    app a := (e a).hom
    unit i := id_comp (X.unit i).hom
    mul := ?_ } (fun a => (e a).isIso_hom)
  intro i j k a b
  obtain rfl : i = j := Fin.ext (by omega)
  obtain rfl : i = k := Fin.ext (by omega)
  change (λ_ (𝟙_ C)).hom ≫ (X.unit i).hom =
    ((X.unit i).hom ⊗ₘ (X.unit i).hom) ≫ (X.mul a b).hom
  rw [tensorHom_def', Category.assoc, X.left, leftUnitor_naturality]

/-- The base case of the Segal equivalence. -/
def emptyEquivalence (C : Type*) [Category* C] [MonoidalCategory C] :
    (Fin 0 → C) ≌ Strings C 0 :=
  CategoryTheory.Equivalence.mk ((CategoryTheory.Functor.const _).obj (empty C))
    ((CategoryTheory.Functor.const _).obj Fin.elim0)
    (NatIso.pi' fun i => Fin.elim0 i)
    (NatIso.ofComponents emptyIso (by
      intro X Y f
      refine Diagram.Hom.ext ?_
      funext i j a
      obtain rfl : i = j := Fin.ext (by omega)
      exact (id_comp _).trans (f.unit i).symm))

/-- Splitting off index zero on tuples. -/
def uncons (C : Type*) [Category* C] (n : ℕ) : (Fin (n+1) → C) ≌ C × (Fin n → C) :=
  (CategoryTheory.Pi.equivalenceOfEquiv (fun _ => C) (finSuccEquiv n)).trans
    (CategoryTheory.Pi.optionEquivalence (fun _ => C))

/-- Every string of objects admits a coherent system of interval products,
and restriction to the adjacent edges is an equivalence. -/
def tuples (C : Type*) [Category* C] [MonoidalCategory C] :
    (n : ℕ) → (Fin n → C) ≌ Strings C n
  | 0 => emptyEquivalence C
  | n+1 => (uncons C n).trans
    (((CategoryTheory.Equivalence.refl (C := C)).prod (tuples C n)).trans (step C n))

theorem tuples_succ {n : ℕ} (X : Fin (n+1) → C) :
    (tuples C (n+1)).functor.obj X =
      cons (X 0) ((tuples C n).functor.obj (fun i => X i.succ)) := by
  rfl

theorem tuples_succ_map {n : ℕ} {X Y : Fin (n+1) → C} (f : X ⟶ Y) :
    (tuples C (n+1)).functor.map f =
      consMap (f 0) ((tuples C n).functor.map
        (show (fun i => X (Fin.succ i)) ⟶ (fun i => Y (Fin.succ i)) from fun i => f i.succ)) := by
  rfl

end CatLib.TensorNerve
