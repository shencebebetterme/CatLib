/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:48:13 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularComplex

/-! # Composition in regular coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped ModuleCat
universe u
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  {C D : Type*} [Category.{u} C] [Category.{u} D]
  {L : D ⥤ C} {U : C ⥤ D} {a : L ⊣ U} {V : D ⥤ ModuleCat.{u} k}
local notation "G" => Adjunction.toComonad a
local notation "P" => CatLib.Bar.power (Comonad.toFunctor (G))
local notation "T" => CatLib.Bar.term (Comonad.toFunctor (G))
local notation "M" => fun X => CategoryTheory.Functor.obj V (U.obj X)

/-- Apply a tensor-valued map to the final coefficient, preserving
the m factors on its left. -/
def after (H : Type u) [AddCommGroup H] [Module k H]
    {W B : ModuleCat.{u} k} (n : ℕ) (p : W →ₗ[k] tensorPower H n B) :
    (m : ℕ) → tensorPower H m W →ₗ[k] tensorPower H (n+m) B
  | 0 => p
  | m+1 => (after H n p m).lTensor H

namespace RegularTest
variable (r : RegularTest H a V)
local notation "A" => fun n X => RegularTest.iterate r n (U.obj X)
local notation "Z" => fun n W => tensorPower H n (CategoryTheory.Functor.obj V (U.obj W))
variable (n m : ℕ) (X Y B : C)

theorem unsigned (f : T (n+1) Y ⟶ B) (g : T (m+1) X ⟶ Y) (x : M X) :
    r.value (n+m) X B (CatLib.Bar.extendAt (G) n m g ≫ f) x =
      after H (W := M Y) (B := M B) n (r.value n Y B f) m (r.value m X Y g x) := by
  induction m generalizing X with
  | zero =>
    have h : CatLib.Bar.coextend (G) g = L.map (a.unit.app (U.obj X) ≫ U.map g) := by
      rw [L.map_comp]
      rfl
    erw [CatLib.Bar.extendAt_zero, h, r.value_free n Y B (X' := X), V.map_comp, value_zero]
    rfl
  | succ m ih =>
    have h : r.value (n+m) ((G).obj X) B (CatLib.Bar.extendAt (G) n m (X := (G).obj X) g ≫ f) =
        after H (W := M Y) (B := M B) n (r.value n Y B f) m ∘ₗ
          r.value m ((G).obj X) Y g :=
      LinearMap.ext (ih ((G).obj X) g)
    erw [r.value_succ (n+m) X B, CatLib.Bar.extendAt_succ, h, value_succ,
      LinearMap.lTensor_comp_apply]
    rfl

variable [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [U.Additive] [U.Linear k] [V.Additive] [V.Linear k]

/-- FGS (68) even before imposing the cocycle equations. -/
theorem signed (f : T (n+1) Y ⟶ B) (g : T (m+1) X ⟶ Y) :
    r.value (n+m) X B ((-1 : ℤ)^(n*m) • (CatLib.Bar.extendAt (G) n m g ≫ f)) =
      (-1 : ℤ)^(n*m) • (after H (W := M Y) (B := M B) n (r.value n Y B f) m ∘ₗ
        r.value m X Y g) := by
  refine (map_zsmul (r.valueLinear (n+m) X B) _ _).trans ?_
  exact congrArg ((-1 : ℤ)^(n*m) • ·) (LinearMap.ext (r.unsigned n m X Y B f g))

/-- Change only the displayed degree of a tensor-valued map. -/
def reindex (H : Type u) [AddCommGroup H] [Module k H] {W B : ModuleCat.{u} k}
    {i j : ℕ} (h : i = j) (p : W →ₗ[k] tensorPower H i B) :
    W →ₗ[k] tensorPower H j B := h ▸ p

omit [Preadditive D] [Linear k C] [Linear k D] [U.Additive] [U.Linear k] [V.Additive]
  [V.Linear k] in
theorem value_cast {i j : ℕ} (h : i = j) (f : T (j+1) X ⟶ B) :
    r.value i X B ((CatLib.Bar.augmented (G).ε X).castTerm h ≫ f) =
      reindex H (W := M X) (B := M B) h.symm (r.value j X B f) := by
  subst j
  change r.value i X B (𝟙 _ ≫ f) = r.value i X B f
  rw [id_comp]

theorem value_product (f : T (n+1) Y ⟶ B) (g : T (m+1) X ⟶ Y) :
    r.value (m+n) X B (CatLib.Bar.liftMap (G) m g n ≫ f) =
      reindex H (W := M X) (B := M B) (Nat.add_comm n m)
        ((-1 : ℤ)^(n*m) • (after H (W := M Y) (B := M B) n (r.value n Y B f) m ∘ₗ
          r.value m X Y g)) := by
  rw [CatLib.Bar.liftMap, Preadditive.zsmul_comp, assoc, ← Preadditive.comp_zsmul]
  erw [value_cast, signed]

end RegularTest

end CatLib.DavydovYetter.Hopf
