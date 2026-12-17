/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:11:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.RelativeDeligneRegular

/-! # Bimodule pairings and invertible bimodule categories

A balanced bifunctor `M × N → P` between composable bimodule categories
carries the two outer actions to those on `P`. If the bifunctor represents
the relative Deligne product, this realizes `M ⊠_D N ≃ P` with its outer
actions. An inverse bimodule realizes both regular categories in this way.
See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

namespace BalancedBifunctor
variable {D M N P : Type*} [Category* D] [Category* M] [Category* N] [Category* P]
  [MonoidalCategory D] [MonoidalRightAction D M] [MonoidalLeftAction D N]
  (B : BalancedBifunctor D M N P)

/-- The functor `m ↦ B(m,n)` on the first factor. -/
abbrev first (n : N) : M ⥤ P := Prod.sectL M n ⋙ B.toFunctor

/-- The functor `n ↦ B(m,n)` on the second factor. -/
abbrev second (m : M) : N ⥤ P := Prod.sectR m N ⋙ B.toFunctor

variable (C E : Type*) [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
  [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]

/-- The outer equivariances `X·B(m,n) ≅ B(X·m,n)` and `B(m,n)·Y ≅ B(m,n·Y)`
are natural in both variables and compatible with each other and the middle balancing. -/
structure OuterActions where
  [leftLinear (n : N) : (B.first n).LeftLinear C]
  [rightLinear (m : M) : (B.second m).RightLinear E]
  left_naturality (X : C) (m : M) {n n' : N} (g : n ⟶ n') :
    X ⊴ₗ (B.second m).map g ≫ μₗ (B.first n') X m =
      μₗ (B.first n) X m ≫ (B.second (X ⊙ₗ m)).map g
  right_naturality {m m' : M} (f : m ⟶ m') (n : N) (Y : E) :
    (B.first n).map f ⊵ᵣ Y ≫ μᵣ (B.second m') n Y =
      μᵣ (B.second m) n Y ≫ (B.first (n ⊙ᵣ Y)).map f
  /-- The left and right lineators satisfy the interchange square. -/
  interchange (X : C) (m : M) (n : N) (Y : E) :
    μₗ (actionRight P Y) X (B.toFunctor.obj (m,n)) ≫
      μₗ (B.first n) X m ⊵ᵣ Y ≫ μᵣ (B.second (X ⊙ₗ m)) n Y =
      X ⊴ₗ μᵣ (B.second m) n Y ≫ μₗ (B.first (n ⊙ᵣ Y)) X m
  /-- Moving the middle action across the balancing commutes with the left action. -/
  balance_left (X : C) (m : M) (d : D) (n : N) :
    μₗ (B.first n) X (m ⊙ᵣ d) ≫ (B.first n).map (μₗ (actionRight M d) X m) ≫
      (B.balance (X ⊙ₗ m) d n).hom =
      X ⊴ₗ (B.balance m d n).hom ≫ μₗ (B.first (d ⊙ₗ n)) X m
  /-- Moving the middle action across the balancing commutes with the right action. -/
  balance_right (m : M) (d : D) (n : N) (Y : E) :
    μᵣ (B.second (m ⊙ᵣ d)) n Y ≫ (B.balance m d (n ⊙ᵣ Y)).hom ≫
      (B.second m).map (μₗ (actionRight N Y) d n) =
      (B.balance m d n).hom ⊵ᵣ Y ≫ μᵣ (B.second m) (d ⊙ₗ n) Y

end BalancedBifunctor

universe vT uT

variable (k : Type*) [Field k] (C D E M N P : Type*)
  [Category* C] [Category* D] [Category* E] [Category* M] [Category* N] [Category* P]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N] [MonoidalRightAction E N]
  [MonoidalLeftAction C P] [MonoidalRightAction E P]
  [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
  [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]

/-- A realization `M ⊠_D N ≃ P` which intertwines the outer `(C,E)` actions.
Its universal property includes all balanced natural transformations. -/
structure BimoduleTensorProduct extends RelativeDeligneTensorProduct.{vT,uT} (C := D) (M := M) (N := N) (P := P) k where
  outer : tensor.obj.OuterActions C E

variable [Abelian C] [Abelian D] [Linear k C] [Linear k D]
  [MonoidalRightAction C N] [BimoduleCategory D C N]

/-- The bimodule categories `{}_C M_D` and `{}_D N_C` are inverse under relative
tensor product if their two pairings realize the regular bimodule categories. -/
structure InverseBimoduleCategories where
  left : BimoduleTensorProduct.{vT,uT} k C D C M N C
  right : BimoduleTensorProduct.{vT,uT} k D C D N M D


namespace BimoduleTensorProduct
section RightUnit
variable {C D M : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* M] [MonoidalRightAction D M]
local notation "T" => BalancedBifunctor.regularTensor D M

private theorem first_map (n : D) {m m' : M} (f : m ⟶ m') :
    ((T).first n).map f = (actionRight M n).map f := actionHom_id f n

private theorem second_map (m : M) {n n' : D} (f : n ⟶ n') :
    ((T).second m).map f = m ⊴ᵣ f := id_actionHom m f

private theorem first_obj (n : D) (m : M) : ((T).first n).obj m = (actionRight M n).obj m := rfl
private theorem second_obj (m : M) (n : D) : ((T).second m).obj n = m ⊙ᵣ n := rfl

/-- The slice `Y ↦ m · Y` is a right module functor from the regular module.
Its lineator is the associator `(m · Y) · Z ≅ m · (Y ⊗ Z)`. -/
@[instance_reducible] def regularSliceRight (m : M) : ((T).second m).RightLinear D where
  μᵣ n Y := (αᵣ m n Y).inv
  δᵣ n Y := (αᵣ m n Y).hom
  μᵣ_naturality_right := by
    intro n y z g
    simpa only [second_map, second_obj, selfRightAction_actionHomRight, id_actionHom, actionHomRight_id,
      id_tensorHom] using actionAssocIso_inv_naturality (𝟙 m) (𝟙 n) g
  μᵣ_naturality_left := by
    intro n n' g y
    simpa only [second_map, selfRightAction_actionHomLeft, id_actionHom, actionHom_id,
      tensorHom_id] using actionAssocIso_inv_naturality (𝟙 m) g (𝟙 y)
  δᵣ_naturality_right := by
    intro n y z g
    simpa only [second_map, second_obj, selfRightAction_actionHomRight, id_actionHom, actionHomRight_id,
      id_tensorHom] using actionAssocIso_hom_naturality (𝟙 m) (𝟙 n) g
  δᵣ_naturality_left := by
    intro n n' g y
    simpa only [second_map, selfRightAction_actionHomLeft, id_actionHom, actionHom_id,
      tensorHom_id] using actionAssocIso_hom_naturality (𝟙 m) g (𝟙 y)
  δᵣ_associativity := by
    intro n y z
    rw [second_map]
    change _ = m ⊴ᵣ (α_ n y z).inv ≫ _
    apply (cancel_epi (m ⊴ᵣ (α_ n y z).hom)).mp
    simpa only [second_obj, selfRightAction_actionObj, actionHomRight_hom_inv_assoc] using actionHom_associator n y z m
  μᵣ_associativity := by
    intro n y z
    rw [second_map]
    change _ ≫ m ⊴ᵣ (α_ n y z).inv = _
    apply (cancel_mono (m ⊴ᵣ (α_ n y z).hom)).mp
    have h := (T).associativity m n y z
    change ((αᵣ m n y).hom ⊙ᵣₘ 𝟙 z) ≫ (αᵣ _ y z).inv ≫ (αᵣ m n _).inv =
      (αᵣ m _ z).inv ≫ (𝟙 m ⊙ᵣₘ (α_ n y z).hom) at h
    simp only [actionHom_id, id_actionHom] at h
    simp only [second_obj, selfRightAction_actionObj, Category.assoc, actionHomRight_inv_hom, Category.comp_id, ← h,
      inv_hom_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  μᵣ_unitality := by
    intro n
    rw [second_map]
    change (ρᵣ (m ⊙ᵣ n)).hom = _ ≫ m ⊴ᵣ (ρ_ n).hom
    simp
  δᵣ_unitality_inv := by
    intro n
    rw [second_map]
    change (ρᵣ (m ⊙ᵣ n)).inv = m ⊴ᵣ (ρ_ n).inv ≫ (αᵣ m n _).hom
    apply (cancel_epi (m ⊴ᵣ (ρ_ n).hom)).mp
    rw [actionHomRight_hom_inv_assoc, actionHom_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  μᵣ_comp_δᵣ _ _ := Iso.inv_hom_id _
  δᵣ_comp_μᵣ _ _ := Iso.hom_inv_id _

variable [MonoidalLeftAction C M] [b : BimoduleCategory C D M]

/-- The left lineator of the slice `m ↦ m · Y` is the interchange
`X · (m · Y) ≅ (X · m) · Y` of the given bimodule. -/
@[instance_reducible] def regularSliceLeft (n : D) : ((T).first n).LeftLinear C := by
  let R := actionRight M n
  letI : ((T).first n).LaxLeftLinear C := {
    μₗ := μₗ R
    μₗ_naturality_left := by intro X Y f m; simpa only [first_map, first_obj] using μₗ_naturality_left R f m
    μₗ_naturality_right := by intros; simpa only [first_map] using μₗ_naturality_right R _ _
    μₗ_associativity := by intro X Y m; simpa only [first_map, first_obj] using μₗ_associativity R X Y m
    μₗ_unitality := by intro m; simpa only [first_map, first_obj] using μₗ_unitality R m }
  letI (X : C) (m : M) : IsIso (μₗ ((T).first n) X m) := inferInstanceAs (IsIso (μₗ R X m))
  exact ModuleInternalHom.leftLinearOfIsIso _

/-- The interchange and right associator make the balanced right action
equivariant for both outer actions. -/
def regularRightOuter : (T).OuterActions C D where
  leftLinear := regularSliceLeft
  rightLinear := regularSliceRight
  left_naturality X m {n n'} g := by
    simp only [second_map]
    exact (b.naturality g X m).symm
  right_naturality f n Y := by
    change (f ⊙ᵣₘ 𝟙 n) ⊵ᵣ Y ≫ (αᵣ _ n Y).inv = (αᵣ _ n Y).inv ≫ (f ⊙ᵣₘ 𝟙 (n ⊗ Y))
    simpa only [id_tensorHom_id, actionHom_id] using
      actionAssocIso_inv_naturality f (𝟙 n) (𝟙 Y)
  interchange X m n Y := b.tensor X m n Y
  balance_left X m d n := by
    rw [first_map]
    exact b.tensor X m d n
  balance_right m d n Y := by
    rw [second_map]
    change (αᵣ (m ⊙ᵣ d) n Y).inv ≫ (αᵣ m d _).inv ≫ m ⊴ᵣ (α_ d n Y).inv =
      (αᵣ m d n).inv ⊵ᵣ Y ≫ (αᵣ m _ Y).inv
    have h := (T).associativity m d n Y
    change ((αᵣ m d n).hom ⊙ᵣₘ 𝟙 Y) ≫ (αᵣ _ n Y).inv ≫ (αᵣ m d _).inv =
      (αᵣ m _ Y).inv ≫ (𝟙 m ⊙ᵣₘ (α_ d n Y).hom) at h
    simp only [actionHom_id, id_actionHom] at h
    apply (cancel_epi ((αᵣ m d n).hom ⊵ᵣ Y)).mp
    simp only [reassoc_of% h, actionHomRight_hom_inv,
      Category.comp_id, hom_inv_actionHomLeft_assoc]

variable (k : Type*) [Field k] [Abelian M] [Abelian D] [Linear k M] [Linear k D]

/-- For a separately right-exact bilinear action, the regular right factor
realizes the bimodule unit law `{}_C M ⊠_D D_D ≃ {}_C M_D`. -/
def regularRight (h : rightExactBilinear k M D M (T).toFunctor) :
    BimoduleTensorProduct k C D D M D M where
  toRelativeDeligneTensorProduct := RelativeDeligneTensorProduct.regularRight k D M h
  outer := regularRightOuter

end RightUnit

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Specializing the two outer lineators to the regular bimodule gives the
inverse associator on the left and the associator on the right. -/
def regularOuter : (BalancedBifunctor.regularTensor C C).OuterActions C C := regularRightOuter

variable (k : Type*) [Field k] (C) [Abelian C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The tensor functor exhibits `{}_C C ⊠_C C_C ≃ {}_C C_C` with both outer actions. -/
def regular : BimoduleTensorProduct.{vT,uT} k C C C C C C where
  toRelativeDeligneTensorProduct := RelativeDeligneTensorProduct.regularSelf k C
  outer := regularOuter

end BimoduleTensorProduct

/-- The regular bimodule category is its own inverse under the relative
Deligne product over any rigid linear abelian tensor category. -/
def InverseBimoduleCategories.regular (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    InverseBimoduleCategories.{vT,uT} k C C C C :=
  ⟨BimoduleTensorProduct.regular (C := C) (k := k), BimoduleTensorProduct.regular (C := C) (k := k)⟩

end CatLib
