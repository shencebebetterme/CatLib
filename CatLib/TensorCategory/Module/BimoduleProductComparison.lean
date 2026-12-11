module

public import CatLib.TensorCategory.Module.BalancedLinearIso
public import CatLib.TensorCategory.Module.PairingDescent
public import CatLib.TensorCategory.Module.InterchangeDescent
public import CatLib.TensorCategory.Module.BimoduleInverse

/-! # Comparing universal pairings on fixed bimodule categories

For two realizations `T, U : M ⊠_D N ≃ X`, the canonical comparison of
relative Deligne products carries a bimodule structure. Its comparison
`J(T(m,n)) ≅ U(m,n)` respects both outer actions and the balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u v

namespace BalancedBifunctor
variable {C D E M N X : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X]
    {B : BalancedBifunctor D M N X} (b : B.OuterActions C E)
    {J : BimoduleFunctor C E X X} (p : BimoduleFunctor.id C E X ≅ J)

/-- A trivialization `𝟭 ≅ J` identifies a pairing with its postcomposition by `J`. -/
theorem isLinearIso_of_trivialization :
    IsLinearIso b (b.postcompose J)
      ((B.restrict X).mapIso (BimoduleFunctor.forget.mapIso p)) := by
  have l (A : C) (x : X) : p.hom.hom.app (A ⊙ₗ x) = A ⊴ₗ p.hom.hom.app x ≫ μₗ J.toFunctor A x :=
    (Category.id_comp _).symm.trans (p.hom.left A x)
  have r (Y : E) (x : X) : p.hom.hom.app (x ⊙ᵣ Y) = p.hom.hom.app x ⊵ᵣ Y ≫ μₗ J.toFunctor (mop Y) x :=
    (Category.id_comp _).symm.trans (p.hom.right (mop Y) x)
  constructor
  · intro A m n
    have e := p.hom.hom.naturality (b.leftIso A m n).hom
    erw [l, Category.assoc] at e
    exact e
  · intro Y m n
    have e := p.hom.hom.naturality (b.rightIso m n Y).hom
    erw [r, Category.assoc] at e
    exact e

end BalancedBifunctor

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C D E M N : Type*} {X : Type u}
    [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category.{v} X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X]
    [Abelian M] [Abelian N] [Abelian X] [Linear k M] [Linear k N] [Linear k X]
    (T U : BimoduleTensorProduct.{v,u} k C D E M N X)

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "A₀" => T.toRelativeDeligneTensorProduct
local notation "A₁" => U.toRelativeDeligneTensorProduct

/-- The universal comparison is a bimodule equivalence. The functor
is obtained by extending the second pairing through the first. -/
theorem exists_pair_equivalence
    (left : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (right : ∀ Y : E, rightExactLinear k X X (MonoidalRightAction.actionRight X Y)) :
    ∃ (J : BimoduleCategoryEquivalence C E X X)
      (i : T.tensor.obj.postcompose J.functor.toFunctor ≅ U.tensor.obj),
      BalancedBifunctor.IsLinearIso (T.outer.postcompose J.functor) U.outer i := by
  let J := ((A₀).comparison (A₁)).functor
  have hJ : rightExactLinear k X X J := ((A₀).lift U.tensor).property
  let i := (A₀).comparisonTensorIso (A₁)
  obtain ⟨l,hl⟩ := T.exists_pair_left U J hJ i left
  obtain ⟨r,hr⟩ := T.exists_pair_right U J hJ i right
  let := l
  let := r
  let e := BalancedBifunctor.forget.mapIso i
  have h (A : C) (Y : E) (m : M) (n : N) : InterchangeAt J A (x m n) Y :=
    interchangeAt_of_square J A Y (T.outer.leftIso A m n) (T.outer.rightIso m n Y)
      (T.outer.leftIso A m (n ⊙ᵣ Y)) (T.outer.rightIso (A ⊙ₗ m) n Y)
      (U.outer.leftIso A m n) (U.outer.rightIso m n Y)
      (U.outer.leftIso A m (n ⊙ᵣ Y)) (U.outer.rightIso (A ⊙ₗ m) n Y)
      (e.app (m,n)) (e.app (A ⊙ₗ m,n)) (e.app (m,n ⊙ᵣ Y)) (e.app (A ⊙ₗ m,n ⊙ᵣ Y))
      (T.outer.interchange A m n Y) (U.outer.interchange A m n Y)
      (hl A m n) (hr Y m n) (hl A m (n ⊙ᵣ Y)) (hr Y (A ⊙ₗ m) n)
  let Q : BimoduleFunctor C E X X := {
    toModuleFunctor := ⟨J⟩
    rightLinear := r
    interchange := fun A z Y => interchange_of_generators J T.tensor.obj.toFunctor.obj
      (A₀).ext_on_pairs hJ A Y (left A) (right Y) (fun j => h A Y j.1 j.2) z }
  let : Q.toFunctor.IsEquivalence := ((A₀).comparison (A₁)).isEquivalence_functor
  exact ⟨Q.asEquivalence,i,fun A m n => (Category.assoc _ _ _).trans (hl A m n),
    fun Y m n => (Category.assoc _ _ _).trans (hr Y m n)⟩

end BimoduleTensorProduct
end CatLib
