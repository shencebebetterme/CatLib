/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:52:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoinvariantProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Braided commutativity of the product on total-degree coinvariants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    (X : C) [RigidCategory C]

/-- Multiplication with a specified target degree. -/
def mulTo (a b d : ℕ) (h : a + b = d) : obj X a ⊗ obj X b ⟶ obj X d :=
  mul X a b ≫ eqToHom (congrArg (obj X) h)

private theorem assocTo (a b c d : ℕ) (h : a + b + c = d) :
    mul X a b ▷ obj X c ≫ mulTo X (a+b) c d h =
    (α_ _ _ _).hom ≫ obj X a ◁ mul X b c ≫ mulTo X a (b+c) d (by omega) := by
  unfold mulTo
  rw [← reassoc_of% (mul_assoc X a b c), eqToHom_trans]

private theorem cast_left {a b : ℕ} (h : a = b) (c d : ℕ) (hd : b + c = d) :
    eqToHom (congrArg (obj X) h) ▷ obj X c ≫ mulTo X b c d hd =
      mulTo X a c d (by omega) := by subst b; simp

private theorem cast_right {a b : ℕ} (h : a = b) (c d : ℕ) (hd : c + b = d) :
    obj X c ◁ eqToHom (congrArg (obj X) h) ≫ mulTo X c b d hd =
      mulTo X c a d (by omega) := by subst b; simp

private def Commutes (a b : ℕ) :=
  (β_ (obj X a) (obj X b)).hom ≫ mul X b a = mulTo X a b (b+a) (Nat.add_comm a b)

private theorem cross_left {a b : ℕ} (h : Commutes X a b) (c d : ℕ) (hd : b+a+c = d) :
    (β_ (obj X a) (obj X b)).hom ▷ obj X c ≫ mul X b a ▷ obj X c ≫ mulTo X (b+a) c d hd =
      mul X a b ▷ obj X c ≫ mulTo X (a+b) c d (by omega) := by
  unfold Commutes mulTo at h
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight, Category.assoc,
    cast_left X (Nat.add_comm a b)]

private theorem cross_right {a b : ℕ} (h : Commutes X a b) (c d : ℕ) (hd : c+(b+a) = d) :
    obj X c ◁ (β_ (obj X a) (obj X b)).hom ≫ obj X c ◁ mul X b a ≫ mulTo X c (b+a) d hd =
      obj X c ◁ mul X a b ≫ mulTo X c (a+b) d (by omega) := by
  unfold Commutes mulTo at h
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp, Category.assoc,
    cast_right X (Nat.add_comm a b)]

private theorem add_left {a b c : ℕ} (ha : Commutes X a c) (hb : Commutes X b c) :
    Commutes X (a+b) c := by
  unfold Commutes
  let := Functor.preservesEpimorphisms_of_adjunction
    (tensorRightAdjunction (obj X c) (obj X c)ᘁ)
  have : Epi (mul X a b ▷ obj X c) := (tensorRight _).map_epi _
  apply (cancel_epi (mul X a b ▷ obj X c)).mp
  rw [braiding_naturality_left_assoc, braiding_tensor_left_hom_assoc]
  have hr : mul X c (a+b) = mulTo X c (a+b) (c+(a+b)) rfl := by simp [mulTo]
  rw [hr, ← assocTo X c a b _ (Nat.add_assoc c a b), cross_left X ha,
    assocTo, Iso.inv_hom_id_assoc, cross_right X hb, ← assocTo X a b c _ (by omega)]

private theorem add_right {a b c : ℕ} (hb : Commutes X a b) (hc : Commutes X a c) :
    Commutes X a (b+c) := by
  unfold Commutes
  let := Functor.preservesEpimorphisms_of_adjunction
    (tensorLeftAdjunction (ᘁ(obj X a)) (obj X a))
  have : Epi (obj X a ◁ mul X b c) := (tensorLeft _).map_epi _
  apply (cancel_epi (obj X a ◁ mul X b c)).mp
  rw [braiding_naturality_right_assoc, braiding_tensor_right_hom_assoc]
  have hr : mul X (b+c) a = mulTo X (b+c) a (b+c+a) rfl := by simp [mulTo]
  rw [hr, assocTo, Iso.inv_hom_id_assoc, cross_right X hc,
    ← assocTo X b a c (b+c+a) (by omega), cross_left X hb,
    assocTo, Iso.inv_hom_id_assoc]

private theorem one_one : Commutes X 1 1 := by
  let j : X ⟶ obj X 1 := (λ_ X).inv ≫ π X 1
  have hj : IsIso j := by unfold j; infer_instance
  have h : (j ⊗ₘ j) ≫ mul X 1 1 = (λ_ X).inv ▷ X ≫ π X 2 := by
    rw [tensorHom_def]
    have hu : obj X 1 ◁ j ≫ mul X 1 1 = append X 1 := by
      unfold j
      rw [whiskerLeft_comp, Category.assoc, π_mul, appendWord, appendWord]
      monoidal
    rw [Category.assoc, hu]
    unfold j
    rw [comp_whiskerRight, Category.assoc, π_append]
  unfold Commutes mulTo
  apply (cancel_epi (j ⊗ₘ j)).mp
  rw [braiding_naturality_assoc, h, eqToHom_refl, Category.comp_id, h]
  have he : (lastCrossing X (𝟙_ C)).hom ≫ π X 2 = π X 2 := by
    have hc := move_π X (generator 2 ⟨0, by decide⟩)
    unfold move at hc
    rw [action_generator] at hc
    exact hc
  have h' := congrArg (fun g => (λ_ X).inv ▷ X ≫ g) he
  simp only [lastCrossing, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] at h'
  convert h' using 1
  monoidal

private theorem zero_left (a : ℕ) : Commutes X 0 a := by
  unfold Commutes mulTo
  apply (cancel_epi (π X 0 ▷ obj X a)).mp
  rw [braiding_naturality_left_assoc, mul_unit]
  change (β_ (𝟙_ C) (obj X a)).hom ≫ (ρ_ _).hom =
    π X 0 ▷ obj X a ≫ mul X 0 a ≫ eqToHom (congrArg (obj X) (Nat.zero_add a))
  rw [braiding_rightUnitor, unit_mul]

private theorem zero_right (a : ℕ) : Commutes X a 0 := by
  unfold Commutes mulTo
  apply (cancel_mono (eqToHom (congrArg (obj X) (Nat.zero_add a)))).mp
  apply (cancel_epi (obj X a ◁ π X 0)).mp
  rw [Category.assoc, Category.assoc, braiding_naturality_right_assoc, unit_mul,
    eqToHom_trans, eqToHom_refl, Category.comp_id, mul_unit]
  exact braiding_leftUnitor _

/-- The total-degree multiplication coequalizes every block braiding.
The final transport identifies the two orders of addition. -/
theorem braiding_mul (a b : ℕ) :
    (β_ (obj X a) (obj X b)).hom ≫ mul X b a =
      mul X a b ≫ eqToHom (congrArg (obj X) (Nat.add_comm a b)) := by
  have hone : ∀ n, Commutes X n 1 := by
    intro n
    induction n with
    | zero => exact zero_left X 1
    | succ n ih => exact add_left X ih (one_one X)
  change Commutes X a b
  induction b with
  | zero => exact zero_right X a
  | succ b ih => exact add_right X ih (hone a)

end CatLib.Frobenius.BraidCoinvariants
