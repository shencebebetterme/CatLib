/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:01:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralProductTensor
public import CatLib.TensorCategory.Module.CentralComparisonDescent

/-!
# Composition of central comparisons under relative tensor product

If `Z · m ≅ m · F(Z)` on `M` and `Y · n ≅ n · G(Y)` on `N`, then
`Z · p ≅ p · G(F(Z))` on every realization `P` of `M ⊠_D N`. The proof
uses only the balanced universal property and the right exactness and
linearity of the two outer actions on `P`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalRightAction Limits Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v

variable {k : Type*} [Field k] {C D E M N : Type*} {P : Type u}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N] [Category.{v} P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    (T : BimoduleTensorProduct.{v,u} k C D E M N P)
    [∀ X : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P X)]
    [∀ X : C, (MonoidalLeftAction.actionLeft P X).Linear k]
    [∀ Y : E, PreservesFiniteColimits (actionRight P Y)]
    [∀ Y : E, (actionRight P Y).Linear k]
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (h : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))

local notation "b" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "A" => T.outer
local notation "R" Z:max => Sigma.fst (G.obj (F.obj Z))

include T e h in
/-- The central comparison descends from pure tensors to the relative product. -/
theorem exists_central_comparison_on_pure :
    ∃ i : CentralTranslationComparison P ((F ⋙ G) ⋙ CenterOpposite.functor E),
      ∀ Z m n, (i.iso Z (b m n)).hom = ((A).centralIso e h Z m n).hom := by
  have ex (Z : Center C) : ∃ i : MonoidalLeftAction.actionLeft P Z.1 ≅ actionRight P (R Z),
      ∀ m n, i.hom.app (b m n) = ((A).centralIso e h Z m n).hom :=
    T.toRelativeDeligneTensorProduct.exists_iso_of_restriction ((A).centralBalancedIso e h Z)
  choose i hi using ex
  refine ⟨T.toRelativeDeligneTensorProduct.ofPureComparisons (F := F ⋙ G) i ?_ ?_ ?_ ?_, hi⟩
  · intro Z W f m n
    rw [hi, hi]
    exact (A).centralIso_center e h Z f m n
  · intro Z X m n
    apply (cancel_mono (((A).leftIso X m n).hom ⊵ᵣ R Z)).mp
    have a : Z.1 ⊴ₗ ((A).leftIso X m n).hom ≫ (i Z).hom.app (b (X ⊙ₗ m) n) =
        (i Z).hom.app (X ⊙ₗ (b m n)) ≫ ((A).leftIso X m n).hom ⊵ᵣ R Z :=
      (i Z).hom.naturality ((A).leftIso X m n).hom
    rw [← a, hi, hi, Category.assoc, Category.assoc]
    exact (A).centralIso_left e h Z X m n
  · intro Z Y m n
    let := (A).rightLinear m
    apply (cancel_mono ((A).rightIso m n (R Z ⊗ Y)).hom).mp
    have a : Z.1 ⊴ₗ ((A).rightIso m n Y).hom ≫ (i Z).hom.app (b m (n ⊙ᵣ Y)) =
        (i Z).hom.app ((b m n) ⊙ᵣ Y) ≫ ((A).rightIso m n Y).hom ⊵ᵣ R Z :=
      (i Z).hom.naturality ((A).rightIso m n Y).hom
    have s : (αᵣ (b m n) (R Z) Y).inv ≫ ((A).rightIso m n (R Z ⊗ Y)).hom =
        ((A).rightIso m n (R Z)).hom ⊵ᵣ Y ≫ ((A).rightIso m (n ⊙ᵣ R Z) Y).hom ≫
          (T.tensor.obj.second m).map (αᵣ n (R Z) Y).inv :=
      (μᵣ_associativity_inv (T.tensor.obj.second m) n (R Z) Y).symm
    simp only [Category.assoc]
    erw [(A).right_mul m n Y (R Z) _ ((G.obj (F.obj Z)).2.β Y).inv, s, ← reassoc_of% a, hi, hi]
    exact (A).centralIso_right_action e h Z Y m n
  · intro Z W m n
    rw [hi, hi, hi]
    exact (A).centralIso_tensor e h Z W m n

include T e h in
/-- Existence of a comparison on the relative tensor product. -/
theorem exists_central_comparison :
    Nonempty (CentralTranslationComparison P ((F ⋙ G) ⋙ CenterOpposite.functor E)) :=
  (T.exists_central_comparison_on_pure e h).nonempty

end CatLib.BimoduleTensorProduct
