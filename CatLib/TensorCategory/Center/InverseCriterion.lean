/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:42:21 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaInverse
public import CatLib.TensorCategory.Center.TranslationDimension
public import CatLib.TensorCategory.Module.InverseExact

/-! # Recovering the original bimodule from its right translations

Davydov–Nikshych, Remark 2.11. Both presentations of invertibility
give the same bimodule, including the constraints and interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D M N : Type (max u v)}
    [Category.{v} C] [Category.{v} D] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory Dᴹᵒᵖ M k]
    [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k]
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [b : BimoduleCategory C D M] [d : BimoduleCategory D C N]
    (p : InverseBimoduleCategories.{v,max u v} k C D M N)

namespace MoritaModule

/-- The right action of a Morita representative is linear and exact
in the tensor variable. -/
theorem rightLinear (A : MoritaModule k C D) : LinearModuleCategory Dᴹᵒᵖ A.carrier k := by
  let := finiteMultitensorOfExact k A.exactAction
  let := DualModuleCategory.linearModuleCategory k A.exactAction
  let F := A.dual.equiv.functor
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F.Linear k := inferInstanceAs (A.dual.equiv.functor.Linear k)
  exact {
    additive_left Y := inferInstanceAs (actionLeft A.carrier (F.obj Y)).Additive
    linear_left Y := inferInstanceAs ((actionLeft A.carrier (F.obj Y)).Linear k)
    linear_right m := inferInstanceAs ((F ⋙ actionRight (DualModuleCategory C A.carrier k) m).Linear k)
    leftExact_right m := inferInstanceAs
      (PreservesFiniteLimits (F ⋙ actionRight (DualModuleCategory C A.carrier k) m))
    rightExact_right m := inferInstanceAs
      (PreservesFiniteColimits (F ⋙ actionRight (DualModuleCategory C A.carrier k) m)) }

end MoritaModule

namespace BimoduleCategory
variable (k b)
local notation "L" => b.dualTranslations k

/-- Every right exact module endofunctor is a translation, hence preserves monos. -/
theorem exact_of_translations (e : (L).IsEquivalence) : IsExactModuleAction C M := by
  apply exact_left_of_rex k
  intro F
  let X := (L).objPreimage (mop F)
  let j : (L).obj X ≅ mop F := (L).objObjPreimageIso _
  let i := ((rightExactModuleFunctor C M M k).ι ⋙ ModuleFunctor.forget).mapIso j.unmop
  let : PreservesFiniteLimits ((L).obj X).unmop.obj.toFunctor :=
    (actionLeft_exact (M := M) X).1
  exact Functor.PreservesMonomorphisms.of_iso (F := ((L).obj X).unmop.obj.toFunctor) i

def toMorita (e : (L).IsEquivalence) : MoritaModule k C D where
  carrier := M
  exactAction := b.exact_of_translations k e
  dual := {
    equiv := (L).asEquivalence
    monoidal := inferInstanceAs (L).Monoidal
    linear := by
      intro X Y r f g m
      change ((L).map (r • f.mop + g.mop)).unmop.hom.hom.app m = _
      rw [Functor.map_add, Functor.map_smul]
      rfl }

theorem recovered_right (e : (b.dualTranslations k).IsEquivalence) : (b.toMorita k e).right = (inferInstance : MonoidalRightAction D M) := by
  refine MoritaModule.right_ext (M := M) _ _ rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext m x y
    apply Iso.ext
    change ((αᵣ m x y).hom ≫ 𝟙 _) ≫ 𝟙 _ = (αᵣ m x y).hom
    simp
  · funext m
    apply Iso.ext
    change ((ρᵣ[D] m).hom ≫ 𝟙 _) ≫ 𝟙 _ = (ρᵣ[D] m).hom
    simp

theorem recovered_bimodule (e : (b.dualTranslations k).IsEquivalence) : HEq (b.toMorita k e).bimodule b :=
  MoritaModule.bimodule_ext _ _ (b.recovered_right k e) HEq.rfl

theorem recover_iff (e : (b.dualTranslations k).IsEquivalence) (Q : ∀ [_r : MonoidalRightAction D M], [BimoduleCategory C D M] → Prop) :
    @Q (b.toMorita k e).right (b.toMorita k e).bimodule ↔ @Q _ b :=
  iff_of_eq (by congr 1 <;> first | exact b.recovered_right k e | exact b.recovered_bimodule k e)

end BimoduleCategory

include p in
theorem InverseBimoduleCategories.dual_equivalence [IsAlgClosed k] :
    (b.dualTranslations k).IsEquivalence :=
  p.translation_equivalence p.exact_left p.reversePair.exact_left

namespace BimoduleCategory
variable (k) [IsAlgClosed k]

/-- Davydov–Nikshych, Remark 2.11. Invertibility of finite linear
bimodules is detected by right translations. -/
theorem dualTranslations_iff : (b.dualTranslations k).IsEquivalence ↔
    ∃ (V : Type (max u v)) (_ : Category.{v} V) (_ : Abelian V) (_ : Linear k V)
       (_ : MonoidalLeftAction D V) (_ : MonoidalRightAction C V) (_ : BimoduleCategory D C V),
       FiniteAbelianCategory k V ∧ LinearModuleCategory D V k ∧ LinearModuleCategory Cᴹᵒᵖ V k ∧
       Nonempty (InverseBimoduleCategories.{v,max u v} k C D M V) := by
  constructor
  · intro e
    obtain ⟨V,h⟩ := (b.toMorita k e).exists_inverse
    refine ⟨V.carrier,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,V.rightLinear,?_⟩
    exact (b.recover_iff k e (fun [_] [_] =>
      Nonempty (InverseBimoduleCategories.{v,max u v} k C D M V.carrier))).mp h
  · rintro ⟨V,c,a,l,t,u',d',fin,lin,r,⟨q⟩⟩
    exact q.dual_equivalence

/-- Composition for the unmodified bimodule actions. -/
theorem exists_product {E V : Type (max u v)} [Category.{v} E] [Category.{v} V]
    [FiniteTensorCategory k E] [Abelian V] [Linear k V]
    [MonoidalLeftAction D V] [MonoidalRightAction E V]
    [LinearModuleCategory D V k] [LinearModuleCategory Eᴹᵒᵖ V k]
    [FiniteAbelianCategory k V] [a : BimoduleCategory D E V]
    (e : (b.dualTranslations k).IsEquivalence) (f : (a.dualTranslations k).IsEquivalence) :
    ∃ P : MoritaModule k C E,
      Nonempty (BimoduleTensorProduct.{v,max u v} k C D E M V P.carrier) := by
  obtain ⟨P,h⟩ := (b.toMorita k e).exists_product (a.toMorita k f)
  refine ⟨P,(b.recover_iff k e (fun [_] [_] =>
    Nonempty (BimoduleTensorProduct.{v,max u v} k C D E M V P.carrier))).mp ?_⟩
  exact (a.recover_iff k f (fun [_] [_] =>
    Nonempty (BimoduleTensorProduct.{v,max u v} k C D E (b.toMorita k e).carrier V P.carrier))).mp h

section
variable {X Y Z : Type (max u v)}
    [Category.{v} X] [Abelian X] [Linear k X] [FiniteAbelianCategory k X]
    [MonoidalLeftAction C X] [MonoidalRightAction C X] [x : BimoduleCategory C C X]
    [LinearModuleCategory C X k] [LinearModuleCategory Cᴹᵒᵖ X k]
    [Category.{v} Y] [Abelian Y] [Linear k Y] [FiniteAbelianCategory k Y]
    [MonoidalLeftAction C Y] [MonoidalRightAction C Y] [y : BimoduleCategory C C Y]
    [LinearModuleCategory C Y k] [LinearModuleCategory Cᴹᵒᵖ Y k]
    [Category.{v} Z] [Abelian Z] [Linear k Z] [FiniteAbelianCategory k Z]
    [MonoidalLeftAction C Z] [MonoidalRightAction C Z] [z : BimoduleCategory C C Z]
    [LinearModuleCategory C Z k] [LinearModuleCategory Cᴹᵒᵖ Z k]
open MoritaClasses

/-- Multiplication on classes tests the original balanced product, with
all three actions and interchange maps as given. -/
theorem mul_eq_iff_product
    (e : (x.dualTranslations k).IsEquivalence) (f : (y.dualTranslations k).IsEquivalence)
    (g : (z.dualTranslations k).IsEquivalence) :
    ofModule k C (x.toMorita k e) * ofModule k C (y.toMorita k f) = ofModule k C (z.toMorita k g) ↔
    Nonempty (BimoduleTensorProduct.{v,max u v} k C C C X Y Z) := by
  rw [MoritaClasses.mul_eq_iff_product]
  refine Iff.trans ?_ (x.recover_iff k e (fun [_] [_] =>
    Nonempty (BimoduleTensorProduct.{v,max u v} k C C C X Y Z)))
  refine Iff.trans ?_ (y.recover_iff k f (fun [_] [_] =>
    Nonempty (BimoduleTensorProduct.{v,max u v} k C C C (x.toMorita k e).carrier Y Z)))
  exact z.recover_iff k g (fun [_] [_] => Nonempty (BimoduleTensorProduct.{v,max u v} k C C C
    (x.toMorita k e).carrier (y.toMorita k f).carrier Z))

theorem inv_eq_iff
    (e : (x.dualTranslations k).IsEquivalence) (f : (y.dualTranslations k).IsEquivalence) :
    (ofModule k C (x.toMorita k e))⁻¹ = ofModule k C (y.toMorita k f) ↔
    Nonempty (InverseBimoduleCategories.{v,max u v} k C C X Y) := by
  rw [MoritaModule.inv_eq_iff]
  refine Iff.trans ?_ (x.recover_iff k e (fun [_] [_] =>
    Nonempty (InverseBimoduleCategories.{v,max u v} k C C X Y)))
  exact y.recover_iff k f (fun [_] [_] =>
    Nonempty (InverseBimoduleCategories.{v,max u v} k C C (x.toMorita k e).carrier Y))

end

end BimoduleCategory
end CatLib
