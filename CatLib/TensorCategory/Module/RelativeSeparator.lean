/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:11:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import CatLib.CategoryTheory.Abelian.DeligneGeneratorProbe

/-! # Pure tensors jointly separate arrows in a relative Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe l v
variable {k : Type l} [Field k] {A M N P : Type*}
    [Category* A] [Category* M] [Category* N] [Category.{v} P]
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] [Abelian P] [Linear k P]
    (T : RightExactBalancedFunctor A M N P k)
    (faith : ∀ X : P, let F := DeligneTensorProduct.dualHomProbe (k := k) X
      Function.Injective (fun f : F ⟶ F => (relativeDeligneRestriction (ModuleCat.{v} k) k T).map f))

include faith in
private theorem end_zero {X : P} (f : X ⟶ X)
    (h : ∀ m n, ∀ g : T.obj.toFunctor.obj (m,n) ⟶ X, g ≫ f = 0) : f = 0 := by
  let F := DeligneTensorProduct.dualHomProbe (k := k) X
  let V := ModuleCat.of k (X ⟶ X)
  let α : F ⟶ F := ObjectProperty.homMk
    (Functor.whiskerRight ((linearYoneda k P).map f).rightOp
      ((linearYoneda k (ModuleCat.{v} k)).obj V))
  have eq : α = 0 := by
    apply faith X
    apply ObjectProperty.hom_ext
    apply BalancedBifunctor.Hom.ext
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change a.hom (g ≫ f) = 0
    rw [h p.1 p.2 g,map_zero]
  have z := congrArg (fun t : F ⟶ F => (t.hom.app X).hom (𝟙 V) |>.hom (𝟙 X)) eq
  exact (Category.id_comp f).symm.trans z

include faith in
/-- Faithful restriction of vector-space valued right exact functors detects
arrows out of an arbitrary object. Apply the dual Hom probe to the
off-diagonal endomorphism. -/
theorem zero_of_dual_probes {X Y : P} (f : X ⟶ Y)
    (h : ∀ m n, ∀ g : T.obj.toFunctor.obj (m,n) ⟶ X, g ≫ f = 0) : f = 0 := by
  let a : X ⊞ Y ⟶ X ⊞ Y := biprod.fst ≫ f ≫ biprod.inr
  have z : a = 0 := by
    apply end_zero T faith
    intro m n g
    unfold a
    rw [← Category.assoc,← Category.assoc,h,zero_comp]
  simpa [a] using congrArg (fun t : X ⊞ Y ⟶ X ⊞ Y => biprod.inl ≫ t ≫ biprod.snd) z

theorem zero_of_pure_tensors (faith : (relativeDeligneRestriction (ModuleCat.{v} k) k T).Faithful)
    {X Y : P} (f : X ⟶ Y)
    (h : ∀ m n, ∀ g : T.obj.toFunctor.obj (m,n) ⟶ X, g ≫ f = 0) : f = 0 :=
  zero_of_dual_probes T (fun _ => (relativeDeligneRestriction (ModuleCat.{v} k) k T).map_injective)
    f h

end CatLib
