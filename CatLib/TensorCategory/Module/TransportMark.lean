/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:49:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualTriangle

/-! # Transporting the marking along a triangle of tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.MarkedTriangle
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open IdentityLineator RestrictAction
variable {A B E M N : Type*} [Category* A] [Category* B] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E]
    [Category* N] [MonoidalLeftAction E N]
    (H : B ⥤ E) [H.Monoidal]
    (i : A ⥤ B) (j : A ⥤ E) [i.Monoidal] [j.Monoidal]
    (p : i ⋙ H ≅ j) [p.hom.IsMonoidal]
set_option quotPrecheck false
local notation "T" => (letI := action H N; action i N)
local notation "V" => action j N

variable [Category* M] [MonoidalLeftAction A M]
    (J : M ⥤ N) (y : letI := action j N; J.LeftLinear A)

include p y in
/-- Transfer a lineator on a module functor across a comparison of
the acting tensor functors. -/
theorem mark :
    ∃ l : @Functor.LeftLinear M N _ _ J A _ _ _ (T), ∀ a m,
      @μₗIso M N _ _ J A _ _ _ (T) l a m =
        (actionRight E (J.obj m)).mapIso (p.app a) ≪≫
          (letI := action j N; letI := y; μₗIso J a m) := by
  let := action j N
  let U : ModuleFunctor A M N := { toFunctor := J, linear := y }
  let d := triangle j H i p N
  let K := @ModuleFunctor.comp A _ _ M N _ _ _ (V) N _ (T) U (forward (V) (T) d.linear)
  refine ⟨@ModuleFunctor.linear A _ _ M N _ _ _ (T) K,?_⟩
  intro a m
  apply Iso.ext
  rfl

variable [RightRigidCategory A] (s u : MonoidalLeftAction A N)
    (x : @Functor.LeftLinear N N _ _ (𝟭 N) A _ _ s u)
    (y' : @Functor.LeftLinear N N _ _ (𝟭 N) A _ _ s (action j N))

include p x y' in
/-- The equivariant identity between two presentations of the same
action, allowing the second presentation to be given in two steps. -/
theorem compare :
    ∃ d : @Functor.LeftLinear N N _ _ (𝟭 N) A _ _ u (T), ∀ a n,
      (iso u (T) d a n).hom ≫ (iso s u x a n).hom =
        p.hom.app a ⊵ₗ n ≫ (iso s (V) y' a n).hom := by
  let t := triangle j H i p N
  let R := backward s u x
  let S := forward s (V) y'
  let F := forward (V) (T) t.linear
  let K := @ModuleFunctor.comp A _ _ N N _ _ u (V) N _ (T) (@ModuleFunctor.comp A _ _ N N _ _ u s N _ (V) R S) F
  refine ⟨@ModuleFunctor.linear A _ _ N N _ _ u (T) K,?_⟩
  intro a n
  change (p.hom.app a ⊵ₗ n ≫ (iso s (V) y' a n).hom ≫
      (@μₗ N N _ _ (𝟭 N) A _ _ u s (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ A _ _ u s (@ModuleFunctor.linear A _ _ N N _ _ u s R)) a n)) ≫
        (iso s u x a n).hom = _
  erw [backward_map,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end CatLib.MarkedTriangle
