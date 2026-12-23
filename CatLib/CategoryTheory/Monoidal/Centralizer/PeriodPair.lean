/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:16:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.PeriodReverse
public import CatLib.CategoryTheory.Monoidal.BraidedProduct
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Uniform periods for bilinear braided functors and quotients -/

public section
namespace CatLib.BraidingPeriod
open CategoryTheory Category MonoidalCategory Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem mul_period {R : Type*} [Ring R] {x y : R} (c : Commute x y)
    {n a b : ℕ} (e : (x^n-1)^a = 0) (f : (y^n-1)^b = 0) :
    ((x*y)^n-1)^(a+b-1) = 0 := by
  rw [c.mul_pow, show x^n*y^n - 1 = (x^n-1)*y^n + (y^n-1) by rw [sub_mul, one_mul]; abel]
  have d := ((c.pow_left n).pow_right n).sub_left (.one_left _)
  exact ((d.mul_left (.refl _)).sub_right (.one_right _)).add_pow_add_eq_zero_of_pow_eq_zero
    (by rw [d.mul_pow, e, zero_mul]) f

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

omit [Preadditive C] [Preadditive E] in
private theorem mapped (F : C ⥤ E) [F.Braided] (X Y : C) :
    let i := μIso F X Y
    let p := (doubleBraiding X Y).inv
    crossing (F.obj X) (F.obj Y) = End.of (i.hom ≫ F.map p ≫ i.inv) := by
    intro i p
    apply End.ext
    change (doubleBraiding _ _).inv = _
    apply (cancel_mono (doubleBraiding (F.obj X) (F.obj Y)).hom).mp
    have e : i.inv ≫ (doubleBraiding (F.obj X) (F.obj Y)).hom =
        F.map (doubleBraiding X Y).hom ≫ i.inv := by
      simp [i, doubleBraiding, Functor.map_braiding]
    rw [Iso.inv_hom_id]
    change _ = (i.hom ≫ F.map (doubleBraiding X Y).inv ≫ i.inv) ≫ _
    rw [assoc, assoc, e, ← assoc (F.map _), ← F.map_comp, Iso.inv_hom_id,
      F.map_id, id_comp, Iso.hom_inv_id]

attribute [local instance] productBraiding
variable (F : C × D ⥤ E) [F.Braided]
  [∀ Y, (Prod.sectL C Y ⋙ F).Additive] [∀ X, (Prod.sectR X D ⋙ F).Additive]

/-- The two partial functors are additive, so the factorwise monodromies can
be transported separately and combined as commuting endomorphisms. -/
theorem pair {n a b : ℕ} (h : Holds C n a) (r : Holds D n b) (X Y : C × D) :
    (crossing (F.obj X) (F.obj Y) ^ n - 1)^(a+b-1) = 0 := by
  let i := μIso F X Y
  let L := Prod.sectL C (X.2 ⊗ Y.2) ⋙ F
  let R := Prod.sectR (X.1 ⊗ Y.1) D ⋙ F
  let x := transport L (X := X.1 ⊗ Y.1) i (crossing X.1 Y.1)
  let y := transport R (X := X.2 ⊗ Y.2) i (crossing X.2 Y.2)
  let p := (doubleBraiding X Y).inv
  have t := mapped F X Y
  have xy : x*y = End.of (i.hom ≫ F.map p ≫ i.inv) := by
    apply End.ext
    change (i.hom ≫ F.map (𝟙 _, (doubleBraiding X.2 Y.2).inv) ≫ i.inv) ≫
      (i.hom ≫ F.map ((doubleBraiding X.1 Y.1).inv, 𝟙 _) ≫ i.inv) = _
    simp only [assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc]
    simp [p, doubleBraiding]
    rfl
  have yx : y*x = End.of (i.hom ≫ F.map p ≫ i.inv) := by
    apply End.ext
    change (i.hom ≫ F.map ((doubleBraiding X.1 Y.1).inv, 𝟙 _) ≫ i.inv) ≫
      (i.hom ≫ F.map (𝟙 _, (doubleBraiding X.2 Y.2).inv) ≫ i.inv) = _
    simp only [assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc]
    simp [p, doubleBraiding]
    rfl
  rw [t, ← xy]
  apply mul_period (show Commute x y from xy.trans yx.symm)
  · simpa only [map_pow, map_sub, map_one, map_zero] using
      congrArg (transport L (X := X.1 ⊗ Y.1) i) (h X.1 Y.1)
  · simpa only [map_pow, map_sub, map_one, map_zero] using
      congrArg (transport R (X := X.2 ⊗ Y.2) i) (r X.2 Y.2)

omit [MonoidalCategory E] [BraidedCategory E] [Preadditive E] in
private theorem intertwine {X Y : E} {u : End X} {v : End Y} (f : X ⟶ Y)
    (e : u.asHom ≫ f = f ≫ v.asHom) (n : ℕ) :
    (u^n).asHom ≫ f = f ≫ (v^n).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (u.asHom ≫ (u^n).asHom) ≫ f = f ≫ v.asHom ≫ (v^n).asHom
    rw [assoc, ih, ← assoc, e, assoc]

/-- The period equation descends along a tensor product of epimorphisms. -/
theorem of_epi {X Y Z W : E} (f : X ⟶ Z) (g : Y ⟶ W) [Epi (f ⊗ₘ g)]
    {n m : ℕ} (h : (crossing X Y ^ n - 1)^m = 0) : (crossing Z W ^ n - 1)^m = 0 := by
  have e : (crossing X Y).asHom ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (crossing Z W).asHom := by
    change (doubleBraiding X Y).inv ≫ _ = _ ≫ (doubleBraiding Z W).inv
    simp [doubleBraiding]
  have t : (crossing X Y ^ n - 1).asHom ≫ (f ⊗ₘ g) =
      (f ⊗ₘ g) ≫ (crossing Z W ^ n - 1).asHom := by
    change ((crossing X Y ^ n).asHom - 𝟙 _) ≫ _ =
      _ ≫ ((crossing Z W ^ n).asHom - 𝟙 _)
    rw [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, comp_id, intertwine _ e]
  apply End.ext
  apply (cancel_epi (f ⊗ₘ g)).mp
  rw [← intertwine _ t, h]
  simp

end CatLib.BraidingPeriod
