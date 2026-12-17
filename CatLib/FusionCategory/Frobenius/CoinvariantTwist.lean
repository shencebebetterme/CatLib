/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:04:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidedCoinvariants
public import CatLib.FusionCategory.Center.Trace

/-! # Triviality of the twist on total-degree braid coinvariants

Braided commutativity removes the two crossings in the balancing law.
Since multiplication is epic, triviality of the twist on the generator
propagates to every degree, as in §2 of Hexagon 2612.01644v2.
-/

public section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [RigidCategory C] (X : C)

/-- The double braiding acts trivially after the multiplication map. -/
theorem doubleBraiding_mul (a b : ℕ) :
    (doubleBraiding (obj X a) (obj X b)).hom ≫ mul X a b = mul X a b := by
  simp only [doubleBraiding, Iso.trans_hom, Category.assoc]
  rw [braiding_mul, ← Category.assoc, braiding_mul, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

variable (t : BraidingTwist C)

/-- The twist of a homogeneous product is obtained by twisting its inputs. -/
theorem mul_twist (a b : ℕ) :
    mul X a b ≫ t.θ.hom.app (obj X (a + b)) =
      (t.θ.hom.app (obj X a) ⊗ₘ t.θ.hom.app (obj X b)) ≫ mul X a b := by
  have h := t.θ.hom.naturality (mul X a b)
  simp only [Functor.id_map, t.tensor] at h
  rw [h, Category.assoc]
  unfold doubleBraiding
  simp only [Iso.trans_hom, Category.assoc]
  rw [← BraidedCategory.braiding_naturality_assoc, ← BraidedCategory.braiding_naturality_assoc]
  have hdb := doubleBraiding_mul X a b
  simp only [doubleBraiding, Iso.trans_hom, Category.assoc] at hdb
  simp only [Functor.id_obj, hdb]

/-- For a trivial-twist generator, all total-degree quotients have trivial twist. -/
theorem twist_obj (hX : t.θ.hom.app X = 𝟙 X) (n : ℕ) :
    t.θ.hom.app (obj X n) = 𝟙 (obj X n) := by
  have descend {A B : C} (f : A ⟶ B) [Epi f] (ha : t.θ.hom.app A = 𝟙 A) :
      t.θ.hom.app B = 𝟙 B := by
    apply (cancel_epi f).mp
    simpa only [Functor.id_obj, Functor.id_map, ha, Category.id_comp, Category.comp_id]
      using t.θ.hom.naturality f
  have h₁ := descend ((λ_ X).inv ≫ π X 1) hX
  induction n with
  | zero => exact descend (π X 0) (FusionCenter.twist_tensorUnit t)
  | succ n ih =>
    apply (cancel_epi (mul X n 1)).mp
    simp only [mul_twist, Functor.id_obj, ih, h₁, id_tensorHom_id,
      Category.id_comp, Category.comp_id]

end CatLib.Frobenius.BraidCoinvariants
