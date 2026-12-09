module

public import CatLib.TensorCategory.Module.LeftActionMonad
public import CatLib.TensorCategory.Module.BimoduleEquivalence

/-! # Presenting bimodules by a monad on right modules

An `(A,B)`-bimodule is an algebra for the monad `A ⊙ (−)` on `C_B`. The
second action is encoded by the fact that its structure arrow is right
`B`-linear. This presentation carries the usual pointwise operations.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
namespace Bimodule
variable {C : Type*} [Category* C] [MonoidalCategory C] (A B : Mon C)

/-- Regard the left action on `P` as an algebra structure on its right module. -/
def toActionModules : Bimod A B ⥤ LeftActionModules (RightModules B.X) A.X where
  obj P := LeftActionModules.ofAction (right P)
  map {P Q} f := {
    f := ⟨f.hom, f.right_act_hom.symm⟩
    h := by
      apply Monad.Algebra.Hom.ext
      change (𝟙 A.X ⊗ₘ f.hom) ≫ Q.actLeft = P.actLeft ≫ f.hom
      rw [id_tensorHom, f.left_act_hom] }

/-- The inverse reads off the two actions `A ⊗ P → P` and `P ⊗ B → P`. -/
def fromActionModules : LeftActionModules (RightModules B.X) A.X ⥤ Bimod A B where
  obj P := letI := LeftActionModules.action P; ofLeftAction A P.A
  map {P Q} f := {
    hom := f.f.f
    right_act_hom := f.f.h.symm
    left_act_hom := by
      have w := congrArg Monad.Algebra.Hom.f f.h.symm
      change P.a.f ≫ f.f.f = (𝟙 A.X ⊗ₘ f.f.f) ≫ Q.a.f at w
      rw [id_tensorHom] at w
      exact w }

/-- The category of bimodules is the Eilenberg–Moore category for the left
action on `C_B`, by an equivalence acting identically on carrier morphisms. -/
def actionModuleEquivalence : Bimod A B ≌ LeftActionModules (RightModules B.X) A.X :=
  CategoryTheory.Equivalence.mk (toActionModules A B) (fromActionModules A B)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl))
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl))

end Bimodule

namespace MonadAlgebras
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M] (T : Monad M) [(T : M ⥤ M).Additive] [(T : M ⥤ M).Linear k]
  [PreservesFiniteColimits (T : M ⥤ M)]

/-- A right-exact linear monad on a finite abelian category has Hom-finite,
finite-length algebras. Both assertions are detected on carrier objects. -/
theorem locallyFinite : LocallyFinite k T.Algebra where
  hom_finite _ _ := FiniteDimensional.of_injective (T.forget.mapLinearMap k) T.forget.map_injective
  finite_length := FusionCenter.finiteLength_of_faithful_exact k T.forget

/-- The free algebra on a separator is a separator. In a semisimple algebra
category this gives finitely many simple classes, hence finite abelianness. -/
theorem finiteAbelian_of_semisimple (ss : ∀ P : T.Algebra, IsFiniteSemisimple P) :
    FiniteAbelianCategory k T.Algebra := by
  let := locallyFinite k T
  obtain ⟨G, _, gen⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  have := (ss (T.free.obj G)).finite_simples_of_separator (gen.leftAdjoint_obj T.adj)
  exact FiniteAbelianCategory.ofSemisimple k _ ss
end MonadAlgebras

namespace LeftActionModules
variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Category* M]
  [MonoidalCategory C] [MonoidalLeftAction C M] (A : C) [MonObj A] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M] [(actionLeft M A).Additive] [(actionLeft M A).Linear k]
  [PreservesFiniteColimits (actionLeft M A)]

instance : ((leftActionMonad M A) : M ⥤ M).Linear k := inferInstanceAs ((actionLeft M A).Linear k)

/-- For a separable `A` in a finite semisimple module category, the category
of left actions is finite semisimple, with its own regular free generator. -/
theorem finiteAbelian (sep : IsSeparableAlgebraObject A) (ss : ∀ m : M, IsFiniteSemisimple m) :
    FiniteAbelianCategory k (LeftActionModules M A) :=
  MonadAlgebras.finiteAbelian_of_semisimple k _ (semisimple M A k sep ss)
end LeftActionModules
end CatLib
