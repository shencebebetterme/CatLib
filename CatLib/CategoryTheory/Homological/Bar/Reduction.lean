/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:52:38 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Reduce
public import CatLib.CategoryTheory.Homological.Bar.Monadic

/-! # Removing the outer free object on bar cochains
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] {U : C ⥤ D} {L : D ⥤ C}
  (a : L ⊣ U)
local notation "G" => U ⋙ L
local notation "T" => Adjunction.toMonad a
local notation "B" => Monad.comparison a
local notation "P" => fun X n => MonadBar.term (Adjunction.toMonad a) (CategoryTheory.Functor.obj U X) n
variable [Preadditive C] [Preadditive D] [U.Additive]
attribute [local instance] monadAdditive
local notation "d₀" => d (Adjunction.counit a)
local notation "tail" => fun X n => MonadBar.tail (Adjunction.toMonad a)
  (CategoryTheory.Functor.obj (B) X) n

variable (k : Type*) [CommRing k] [Linear k C] [Linear k D] [U.Linear k]
  (X Y : C) (n : ℕ)
attribute [local instance] monadLinear

/-- The linear counit adjunction on bar cochains. -/
def transposeFree (V : D) : (L.obj V ⟶ Y) ≃ₗ[k] (V ⟶ U.obj Y) where
  toAddEquiv := by
    let := a.left_adjoint_additive
    exact a.homAddEquiv V Y
  map_smul' r f := by
    change a.homEquiv _ _ (r • f) = r • a.homEquiv _ _ f
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, U.map_smul, Linear.comp_smul]

theorem transpose_counit (V : D) (t : L.obj V ⟶ Y) :
    transposeFree a k Y (U.obj (L.obj V)) (a.counit.app (L.obj V) ≫ t) =
      (T).map (transposeFree a k Y V t) ≫ ((B).obj Y).a := by
  change a.homEquiv _ _ (a.counit.app (L.obj V) ≫ t) =
    U.map (L.map (a.homEquiv V Y t)) ≫ U.map (a.counit.app Y)
  have h := (a.homEquiv V Y).symm_apply_apply t
  rw [Adjunction.homEquiv_counit] at h
  rw [← U.map_comp, h, Adjunction.homEquiv_naturality_right]
  rw [show a.homEquiv _ _ (a.counit.app (L.obj V)) = 𝟙 _ from by
    rw [Adjunction.homEquiv_unit]
    exact a.right_triangle_components (L.obj V), id_comp]

/-- Unsigned reduction in each degree. -/
def reduceCochain :
    (term (G) (n+1) X ⟶ Y) ≃ₗ[k] (P X n ⟶ U.obj Y) :=
  (Linear.homCongr k (reducedFree a X n).symm (Iso.refl Y)).trans
    (transposeFree a k Y (P X n))

theorem reduceCochain_apply (f : term (G) (n+1) X ⟶ Y) :
    reduceCochain a k X Y n f =
      transposeFree a k Y (P X n) ((reducedFree a X n).hom ≫ f) := by
  change transposeFree a k Y _ (((reducedFree a X n).hom ≫ f) ≫ 𝟙 Y) = _
  rw [comp_id]

theorem reduceCochain_d (f : term (G) (n+1) X ⟶ Y) :
    reduceCochain a k X Y (n+1) (d₀ (n+1) X ≫ f) =
      (-1 : ℤ)^(n+1) • MonadBar.differential (T) ((B).obj X) ((B).obj Y) n
        (reduceCochain a k X Y n f) := by
  rw [reduceCochain_apply, reduceCochain_apply, ← assoc, reducedFree_d,
    Preadditive.zsmul_comp, Preadditive.sub_comp, assoc, assoc, map_zsmul, map_sub]
  apply congrArg (fun s => (-1 : ℤ)^(n+1) • s)
  apply congrArg₂ (· - ·)
  · exact transpose_counit a k Y (P X n) _
  · exact a.homEquiv_naturality_left (tail X n) _

end CatLib.Bar
