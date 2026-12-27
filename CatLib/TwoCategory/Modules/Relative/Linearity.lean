/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:33:58 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Object
public import CatLib.TwoCategory.Modules.Relative.Translations
public import CatLib.TwoCategory.Modules.Relative.Actions
public import CatLib.TensorCategory.Module.RelativeDeligneComposition

/-! # The induced outer actions on a finite relative product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u z

namespace RelativeDeligneTensorProduct
variable {k : Type*} [Field k] {D A : Type z} {M N P : Type (max u z)} [Category.{u} D] [Category.{u} A]
    [Category.{u} M] [Category.{u} N] [Category.{u} P] [MonoidalCategory D] [MultifusionCategory k A]
    [MonoidalRightAction D M] [MonoidalLeftAction D N] [Abelian M] [Abelian N] [Abelian P]
    [Linear k M] [Linear k N] [Linear k P]
    (T : RelativeDeligneTensorProduct.{u,max u z} (C := D) (M := M) (N := N) (P := P) k)

local notation "B" => T.tensor.obj.toFunctor

/-- A family of right-exact endofunctors over a fusion category is separately
right-exact and linear if this holds after evaluation on exterior objects. -/
theorem exactAt (F : A ⥤ P ⥤ P) (hF : ∀ X, rightExactLinear k P P (F.obj X))
    (G : M → N → A ⥤ P) (hG : ∀ m n, rightExactLinear k A P (G m n))
    (i : ∀ X m n, (F.obj X).obj ((B).obj (m,n)) ≅ (G m n).obj X)
    (nat : ∀ {X Y} (f : X ⟶ Y) m n, (F.map f).app ((B).obj (m,n)) ≫ (i Y m n).hom =
       (i X m n).hom ≫ (G m n).map f) (p : P) :
    rightExactLinear k A P (F ⋙ (evaluation P P).obj p) := by
  let H := F ⋙ (evaluation P P).obj p
  let (X : A) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let : H.Additive := {
    map_add {X Y f g} := by
      have h : F.map (f + g) = F.map f + F.map g := by
        apply T.ext_of_rightExact (hF X) (hF Y)
        intro m n
        let : (G m n).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (hG m n).1
        apply (cancel_mono (i Y m n).hom).mp
        change _ = ((F.map f).app _ + (F.map g).app _) ≫ _
        rw [nat, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp, nat, nat]
      exact NatTrans.congr_app h p }
  refine ⟨(exact_of_all_projective H).2, ?_⟩
  constructor
  intro X Y f r
  have h : F.map (r • f) = r • F.map f := by
    apply T.ext_of_rightExact (hF X) (hF Y)
    intro m n
    let : (G m n).Linear k := (hG m n).2
    apply (cancel_mono (i Y m n).hom).mp
    change _ = (r • (F.map f).app _) ≫ _
    rw [nat, Functor.map_smul, Linear.comp_smul, Linear.smul_comp, nat]
  exact NatTrans.congr_app h p

end RelativeDeligneTensorProduct

namespace FiniteBimoduleCategory
variable {k : Type*} [Field k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max u z,u} k C D}
    {N : FiniteBimoduleCategory.{max u z,u} k D E}

namespace BalancedProduct
variable (S : M.BalancedProduct N)
local notation "P" => S.carrier
local notation "T" => S.model

/-- The pair of endofunctors acting by `X` on the left and trivially on the right. -/
abbrev leftPair (M : FiniteBimoduleCategory.{max u z,u} k C D)
    (N : FiniteBimoduleCategory.{max u z,u} k D E) :=
  M.exactLeftTranslations ⋙ Prod.sectL _ (𝟙_ (RightExactModuleFunctor D N.carrier N.carrier k))

/-- The pair of endofunctors acting by `Y` on the right and trivially on the left. -/
abbrev rightPair (M : FiniteBimoduleCategory.{max u z,u} k C D)
    (N : FiniteBimoduleCategory.{max u z,u} k D E) :=
  N.exactTranslations ⋙ Prod.sectR (𝟙_ (RightExactModuleFunctor Dᴹᵒᵖ M.carrier M.carrier k)) _

/-- The two induced actions commute by monoidality of the relative tensor product. -/
def commuting : CommutingTranslations (leftPair M N ⋙ (T).endProduct)
    (rightPair M N ⋙ (T).endProduct) :=
  (CommutingTranslations.pair M.exactLeftTranslations N.exactTranslations).map (T).endProduct

instance leftAction : MonoidalLeftAction C (P) :=
  CommutingTranslations.leftAction (leftPair M N ⋙ (T).endProduct)

instance rightAction : MonoidalRightAction E (P) :=
  CommutingTranslations.rightAction (rightPair M N ⋙ (T).endProduct)

instance bimodule : BimoduleCategory C E (P) := S.commuting.bimodule

theorem leftAt (p : P) : rightExactLinear k C (P) (MonoidalLeftAction.actionRight C p) :=
  (T).exactAt_of_pure (MonoidalLeftAction.curriedAction C (P))
    (fun X => (T).endProduct_exact ((leftPair M N).obj (mop X)))
    (fun m n => MonoidalLeftAction.actionRight C m ⋙ (T).tensor.obj.first n)
    (fun m n => rightExactLinear_comp k (P) (M.leftAt m) ((T).tensor.property.1 n))
    (fun X m n => (T).pureIso ((leftPair M N).obj (mop X)) m n)
    (fun f m n => (T).endMap_app ((leftPair M N).map f.mop) m n) p

theorem rightAt (p : P) : rightExactLinear k E (P) (MonoidalRightAction.actionLeft E p) :=
  (T).exactAt_of_pure (MonoidalRightAction.curriedAction E (P))
    (fun Y => (T).endProduct_exact ((rightPair M N).obj Y))
    (fun m n => MonoidalRightAction.actionLeft E n ⋙ (T).tensor.obj.second m)
    (fun m n => rightExactLinear_comp k (P) (N.rightAt n) ((T).tensor.property.2 m))
    (fun Y m n => (T).pureIso ((rightPair M N).obj Y) m n)
    (fun f m n => (T).endMap_app ((rightPair M N).map f) m n) p

/-- Equip the chosen model with both linear module structures. -/
def toBimodule : FiniteBimoduleCategory.{max u z,u} k C E :=
  .ofRightExact k C E (P) S.leftAt S.rightAt
    (fun X => (T).endProduct_exact ((leftPair M N).obj (mop X)))
    (fun Y => (T).endProduct_exact ((rightPair M N).obj Y))

end BalancedProduct

/-- The relative Deligne product of finite bimodule categories. -/
def relativeProduct (M : FiniteBimoduleCategory.{max u z,u} k C D)
    (N : FiniteBimoduleCategory.{max u z,u} k D E) :
    FiniteBimoduleCategory.{max u z,u} k C E :=
  (M.balancedProduct N).toBimodule

end FiniteBimoduleCategory

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type*} [Field k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E}


/-- The induced outer actions on the finite semisimple model. -/
def BalancedProduct.toBimodule (S : M.BalancedProduct N) :
    FiniteSemisimpleBimoduleCategory.{max u z,u} k C E where
  carrier := S.toFinite.toBimodule.carrier
  semisimple := S.space.semisimple
  leftAt := S.toFinite.toBimodule.leftAt
  rightAt := S.toFinite.toBimodule.rightAt
  leftBy := S.toFinite.toBimodule.leftBy
  rightBy := S.toFinite.toBimodule.rightBy

/-- The relative Deligne product of finite semisimple bimodule categories. -/
def relativeProduct [IsAlgClosed k] [CharZero k] (M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E) :
    FiniteSemisimpleBimoduleCategory.{max u z,u} k C E :=
  (M.balancedProduct N).toBimodule

end FiniteSemisimpleBimoduleCategory
end CatLib
