/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:25:07 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Recognition

/-! # Surjectivity from naturality in the slice -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
universe l v
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B)
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)

/-- A surjectivity criterion requiring naturality only in the slice variable. -/
theorem surjective_of_slice
    (u : ∀ L : A, Nonempty (slice T ⋙ actionLeft N (i.obj L) ≅ actionLeft M L ⋙ slice T))
    (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    (nz : ∃ m : M, ¬ IsZero m) : Surjective B T := by
  apply surjective_of_translates i T _ ta tb nz
  intro X L
  exact ⟨Functor.isoWhiskerLeft (slice T) (((actionAssocNatIso B N).app X).app (i.obj L)) ≪≫
    Functor.isoWhiskerRight (u L).some (actionLeft N X)⟩

end CatLib.RelativeSequence
