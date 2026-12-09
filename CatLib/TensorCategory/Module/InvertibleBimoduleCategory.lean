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
variable {C : Type*} [Category* C] [MonoidalCategory C]
local notation "T" => BalancedBifunctor.regularTensor C C

/-- The two outer lineators on the balanced tensor `(m,n) ↦ m ⊗ n` are the
inverse associator on the left and the associator on the right. -/
def regularOuter : (T).OuterActions C C := by
  let left (n : C) : ((T).first n).LeftLinear C := {
    μₗ X m := (α_ X m n).inv
    δₗ X m := (α_ X m n).hom
    μₗ_naturality_left := by intro X Y f m; change (f ▷ (m ⊗ n)) ≫ _ = _ ≫ ((f ▷ m) ⊗ₘ 𝟙 n); simp
    μₗ_naturality_right := by intro X m m' f; change X ◁ (f ⊗ₘ 𝟙 n) ≫ _ = _ ≫ ((X ◁ f) ⊗ₘ 𝟙 n); simp
    δₗ_naturality_left := by intro X Y f m; change ((f ▷ m) ⊗ₘ 𝟙 n) ≫ _ = _ ≫ f ▷ _; simp
    δₗ_naturality_right := by intro X m m' f; change ((X ◁ f) ⊗ₘ 𝟙 n) ≫ _ = _ ≫ X ◁ (f ⊗ₘ 𝟙 n); simp
    μₗ_associativity := by intro X Y m; change _ ≫ ((α_ X Y m).hom ⊗ₘ 𝟙 n) = (α_ X Y _).hom ≫ X ◁ _ ≫ _; monoidal
    δₗ_associativity := by intro X Y m; change _ ≫ (α_ X Y _).hom = ((α_ X Y m).hom ⊗ₘ 𝟙 n) ≫ _ ≫ X ◁ _; monoidal
    μₗ_unitality := by intro m; change (λ_ _).hom = _ ≫ ((λ_ m).hom ⊗ₘ 𝟙 n); monoidal
    δₗ_unitality_inv := by intro m; change (λ_ _).inv = ((λ_ m).inv ⊗ₘ 𝟙 n) ≫ _; monoidal
    μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
    δₗ_comp_μₗ _ _ := Iso.hom_inv_id _ }
  let right (m : C) : ((T).second m).RightLinear C := {
    μᵣ n Y := (α_ m n Y).hom
    δᵣ n Y := (α_ m n Y).inv
    μᵣ_naturality_right := by intro n Y Z f; change ((m ⊗ n) ◁ f) ≫ _ = _ ≫ (𝟙 m ⊗ₘ (n ◁ f)); simp
    μᵣ_naturality_left := by intro n n' f Y; change (𝟙 m ⊗ₘ f) ▷ Y ≫ _ = _ ≫ (𝟙 m ⊗ₘ (f ▷ Y)); simp
    δᵣ_naturality_right := by intro n Y Z f; change (𝟙 m ⊗ₘ (n ◁ f)) ≫ _ = _ ≫ _ ◁ f; simp
    δᵣ_naturality_left := by intro n n' f Y; change (𝟙 m ⊗ₘ (f ▷ Y)) ≫ _ = _ ≫ (𝟙 m ⊗ₘ f) ▷ Y; simp
    μᵣ_associativity := by intro n Y Z; change _ ≫ (𝟙 m ⊗ₘ (α_ n Y Z).inv) = (α_ _ Y Z).inv ≫ _ ▷ Z ≫ _; monoidal
    δᵣ_associativity := by intro n Y Z; change _ ≫ (α_ _ Y Z).inv = (𝟙 m ⊗ₘ (α_ n Y Z).inv) ≫ _ ≫ _ ▷ Z; monoidal
    μᵣ_unitality := by intro n; change (ρ_ _).hom = _ ≫ (𝟙 m ⊗ₘ (ρ_ n).hom); monoidal
    δᵣ_unitality_inv := by intro n; change (ρ_ _).inv = (𝟙 m ⊗ₘ (ρ_ n).inv) ≫ _; monoidal
    μᵣ_comp_δᵣ _ _ := Iso.hom_inv_id _
    δᵣ_comp_μᵣ _ _ := Iso.inv_hom_id _ }
  exact {
    leftLinear := left
    rightLinear := right
    left_naturality := by
      intro X m n n' g
      change X ◁ (𝟙 m ⊗ₘ g) ≫ (α_ _ _ _).inv = (α_ _ _ _).inv ≫ (𝟙 _ ⊗ₘ g)
      simp
    right_naturality := by
      intro m m' f n Y
      change (f ⊗ₘ 𝟙 n) ▷ Y ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 _)
      simp
    interchange X m n Y := by
      change (α_ X _ Y).inv ≫ (α_ X m n).inv ▷ Y ≫ (α_ _ n Y).hom = X ◁ (α_ m n Y).hom ≫ (α_ X m _).inv
      monoidal
    balance_left X m d n := by
      change (α_ X _ n).inv ≫ ((α_ X m d).inv ⊗ₘ 𝟙 n) ≫ (α_ _ d n).hom = X ◁ (α_ m d n).hom ≫ (α_ X m _).inv
      monoidal
    balance_right m d n Y := by
      change (α_ _ n Y).hom ≫ (α_ m d _).hom ≫ (𝟙 m ⊗ₘ (α_ d n Y).inv) =
        (α_ m d n).hom ▷ Y ≫ (α_ m _ Y).hom
      monoidal }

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
