/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:45:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedFamily

/-! # Testing a balancing on the pure tensors

When `L = M ⊠_D N`, the balancing identities of a family `Y_p : L ⥤ X`
of linear right-exact functors follow from their components at `m ⊠ n`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v

variable {k : Type*} [Field k] {D E M N P L : Type*} {X : Type u}
    [Category* D] [Category* E] [Category* M] [Category* N] [Category* P] [Category* L] [Category.{v} X]
    [MonoidalCategory D] [MonoidalCategory E] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E L] [MonoidalLeftAction E P]
    [Abelian M] [Abelian N] [Abelian L] [Abelian X]
    [Linear k M] [Linear k N] [Linear k L] [Linear k X]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := L) k)
    (B : P ⥤ RightExactBalancedFunctor D M N X k)
    [∀ e : E, PreservesFiniteColimits (actionRight L e)]
    [∀ e : E, (actionRight L e).Linear k]
local notation "Y" => T.liftFamily B
local notation "mn" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

local instance (p : P) : PreservesFiniteColimits ((Y).obj p) := (T.liftFamily_exact B p).1
local instance (p : P) : ((Y).obj p).Linear k := (T.liftFamily_exact B p).2

/-- A family of isomorphisms natural in `l` extends to a coherent balancing
when the remaining equations hold on `l = U(m,n)`. -/
def balancedOfPure (b : ∀ e : E, ∀ p : P, actionRight L e ⋙ (Y).obj p ≅ (Y).obj (e ⊙ₗ p))
    (nat : ∀ {e e' : E} {p p' : P} (g : e ⟶ e') (h : p ⟶ p') (m : M) (n : N),
      ((Y).obj p).map ((mn m n) ⊴ᵣ g) ≫ ((Y).map h).app ((mn m n) ⊙ᵣ e') ≫ (b e' p').hom.app (mn m n) =
        (b e p).hom.app (mn m n) ≫ ((Y).map (g ⊙ₗₘ h)).app (mn m n))
    (assoc : ∀ (e e' : E) (p : P) (m : M) (n : N), ((Y).obj p).map (αᵣ (mn m n) e e').hom ≫
      (b e' p).hom.app ((mn m n) ⊙ᵣ e) ≫ (b e (e' ⊙ₗ p)).hom.app (mn m n) =
      (b (e ⊗ e') p).hom.app (mn m n) ≫ ((Y).map (αₗ e e' p).hom).app (mn m n))
    (unit : ∀ (p : P) (m : M) (n : N), (b (𝟙_ E) p).hom.app (mn m n) ≫ ((Y).map (λₗ[E] p).hom).app (mn m n) =
      ((Y).obj p).map (ρᵣ[E] (mn m n)).hom) :
    BalancedBifunctor E L P X := by
  refine {
    toFunctor := T.familyBifunctor B
    balance := fun l e p => (b e p).app l
    naturality := ?_, associativity := ?_, unit := ?_ }
  ·
    intro l l' e e' p p' f g h
    let a : actionRight L e ⟶ actionRight L e' := (curriedAction E L).map g
    have w := T.natTrans_ext
      (α := Functor.whiskerRight a ((Y).obj p) ≫ Functor.whiskerLeft (actionRight L e') ((Y).map h) ≫ (b e' p').hom)
      (β := (b e p).hom ≫ (Y).map (g ⊙ₗₘ h)) (nat g h)
    rw [familyBifunctor_map, familyBifunctor_map, actionHom_def, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    have x : ((Y).obj p).map (l' ⊴ᵣ g) ≫ ((Y).map h).app (l' ⊙ᵣ e') ≫ (b e' p').hom.app l' =
        (b e p).hom.app l' ≫ ((Y).map (g ⊙ₗₘ h)).app l' := NatTrans.congr_app w l'
    erw [x, ← Category.assoc, (b e p).hom.naturality, Category.assoc]
    rfl
  · intro l e e' p
    let a : actionRight L (e ⊗ e') ⟶ actionRight L e ⋙ actionRight L e' := {
      app j := (αᵣ j e e').hom
      naturality := by
        intro i j f
        simp }
    have w := T.natTrans_ext
      (α := Functor.whiskerRight a ((Y).obj p) ≫ Functor.whiskerLeft (actionRight L e) (b e' p).hom ≫ (b e (e' ⊙ₗ p)).hom)
      (β := (b (e ⊗ e') p).hom ≫ (Y).map (αₗ e e' p).hom) (assoc e e' p)
    rw [familyBifunctor_first, familyBifunctor_second]
    exact NatTrans.congr_app w l
  · intro l p
    let a : actionRight L (𝟙_ E) ⟶ 𝟭 L := {
      app j := (ρᵣ[E] j).hom
      naturality := by intro i j f; exact (actionUnitIso_hom_naturality (C := E) f).symm }
    have w := T.natTrans_ext
      (α := (b (𝟙_ E) p).hom ≫ (Y).map (λₗ[E] p).hom)
      (β := Functor.whiskerRight a ((Y).obj p)) (unit p)
    rw [familyBifunctor_second, familyBifunctor_first]
    exact NatTrans.congr_app w l

end CatLib.RelativeDeligneTensorProduct
