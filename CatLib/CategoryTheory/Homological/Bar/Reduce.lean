/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:51:08 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Outermost
public import CatLib.CategoryTheory.Homological.Bar.MonadTerm
public import CatLib.CategoryTheory.Homological.MonadBar

/-! # Reduction to the bar construction of the monad

After removing the free outer term, the opposite orders of the faces
in the two conventions contribute a sign in each degree.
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

/-- On forgetting, each comonad power gives the corresponding monad power. -/
def reducedTerm (X : C) : (n : ℕ) → P X n ≅ U.obj (term (G) n X)
  | 0 => Iso.refl _
  | n+1 => U.mapIso (L.mapIso (reducedTerm X n) ≪≫ outer (G) n X)

/-- Remove the outer free term before transposing a cochain. -/
def reducedFree (X : C) (n : ℕ) :
    L.obj (P X n) ≅ term (G) (n+1) X :=
  L.mapIso (reducedTerm a X n) ≪≫ outer (G) n X

omit [Preadditive C] [Preadditive D] [U.Additive] in
theorem reducedTerm_succ (X : C) (n : ℕ) :
    (reducedTerm a X (n+1)).hom = U.map (reducedFree a X n).hom := rfl

omit [Preadditive C] [Preadditive D] [U.Additive] in
theorem reducedFree_hom (X : C) (n : ℕ) :
    (reducedFree a X n).hom = L.map (reducedTerm a X n).hom ≫ (outer (G) n X).hom := rfl

private theorem free_step (X : C) (n : ℕ)
    (h : (reducedTerm a X (n+1)).hom ≫ U.map (d₀ n X) =
      (-1 : ℤ)^n • (tail X n ≫ (reducedTerm a X n).hom)) :
    (reducedFree a X (n+1)).hom ≫ d₀ (n+1) X =
      (-1 : ℤ)^(n+1) •
        ((show L.obj ((T).obj (MonadBar.term (T) ((B).obj X).A n)) ⟶ _ from
          a.counit.app (L.obj (P X n)) ≫
          (reducedFree a X n).hom) - L.map (tail X n) ≫ (reducedFree a X n).hom) := by
  let := a.left_adjoint_additive
  have e : L.map (reducedTerm a X (n+1)).hom ≫ a.counit.app (term (G) (n+1) X) =
      a.counit.app (L.obj (P X n)) ≫ (reducedFree a X n).hom :=
    a.counit.naturality (reducedFree a X n).hom
  rw [reducedFree_hom a X (n+1), assoc, outer_d, Preadditive.comp_add, Preadditive.comp_zsmul]
  erw [e, ← assoc, ← L.map_comp, h, L.map_zsmul, L.map_comp, Preadditive.zsmul_comp,
    assoc, ← reducedFree_hom, smul_sub, pow_succ, mul_neg_one, neg_smul, neg_smul,
    sub_neg_eq_add]
  exact add_comm _ _

/-- The bar boundary after removing one free factor. -/
theorem reducedTerm_d (X : C) (n : ℕ) :
    (reducedTerm a X (n+1)).hom ≫ U.map (d₀ n X) =
      (-1 : ℤ)^n • (tail X n ≫ (reducedTerm a X n).hom) := by
  induction n with
  | zero =>
    change U.map (L.map (𝟙 _) ≫ 𝟙 _) ≫ U.map (a.counit.app X) =
      (-1 : ℤ)^0 • (U.map (a.counit.app X) ≫ 𝟙 _)
    simp
  | succ n ih =>
    rw [reducedTerm_succ a X (n+1), ← U.map_comp, free_step a X n ih,
      U.map_zsmul, U.map_sub, U.map_comp, U.map_comp,
      ← Preadditive.sub_comp]
    rfl

theorem reducedFree_d (X : C) (n : ℕ) :
    (reducedFree a X (n+1)).hom ≫ d₀ (n+1) X =
      (-1 : ℤ)^(n+1) •
        ((show L.obj ((T).obj (MonadBar.term (T) ((B).obj X).A n)) ⟶ _ from
          a.counit.app (L.obj (P X n)) ≫
          (reducedFree a X n).hom) - L.map (tail X n) ≫ (reducedFree a X n).hom) :=
  free_step a X n (reducedTerm_d a X n)

end CatLib.Bar
