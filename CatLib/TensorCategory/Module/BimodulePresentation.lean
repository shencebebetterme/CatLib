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

/-- Multiplication `A ⊗ A → A` from the free left module on the regular right
module to the regular bimodule. The source carries the two outer actions. -/
def multiplicationCover :
    (leftActionMonad (RightModules A.X) A.X).free.obj (right (Bimod.regular A)) ⟶
      (toActionModules A A).obj (Bimod.regular A) :=
  let P := (toActionModules A A).obj (Bimod.regular A)
  ⟨P.a, P.assoc.symm⟩

instance : Epi (multiplicationCover A) := by
  let T := leftActionMonad (RightModules A.X) A.X
  let P := (toActionModules A A).obj (Bimod.regular A)
  let : IsSplitEpi P.a := IsSplitEpi.mk' ⟨T.η.app P.A, P.unit⟩
  exact @Monad.algebra_epi_of_epi _ _ T _ _ (multiplicationCover A) (inferInstanceAs (Epi P.a))

/-- A comultiplication respecting both actions lifts to a bimodule morphism
`A → A ⊗ A` into the source of the multiplication cover. -/
def comultiplicationHom (s : A.X ⟶ A.X ⊗ A.X) (h : IsBimoduleComultiplication s) :
    (toActionModules A A).obj (Bimod.regular A) ⟶
      (leftActionMonad (RightModules A.X) A.X).free.obj (right (Bimod.regular A)) := by
  refine ⟨⟨s, h.2.symm⟩, ?_⟩
  apply Monad.Algebra.Hom.ext
  change (𝟙 A.X ⊗ₘ s) ≫ (α_ A.X A.X A.X).inv ≫ (μ[A.X] ⊗ₘ 𝟙 A.X) = μ[A.X] ≫ s
  simpa only [id_tensorHom, tensorHom_id] using h.1.symm

/-- A section of `μ : A ⊗ A → A` in the category of bimodules is exactly a
separability section. This criterion uses only the ambient monoidal structure. -/
theorem separable_iff_split_multiplicationCover :
    IsSeparableAlgebraObject A.X ↔ IsSplitEpi (multiplicationCover A) := by
  constructor
  · rintro ⟨s, h, hs⟩
    exact IsSplitEpi.mk' ⟨comultiplicationHom A s h, Monad.Algebra.Hom.ext (Monad.Algebra.Hom.ext hs)⟩
  · intro h
    let s := section_ (multiplicationCover A)
    refine ⟨s.f.f, ⟨?_, s.f.h.symm⟩, ?_⟩
    · have w := congrArg Monad.Algebra.Hom.f s.h.symm
      change μ[A.X] ≫ s.f.f = (𝟙 A.X ⊗ₘ s.f.f) ≫ (α_ A.X A.X A.X).inv ≫ (μ[A.X] ⊗ₘ 𝟙 A.X) at w
      simpa only [id_tensorHom, tensorHom_id] using w
    · exact congrArg (Monad.Algebra.Hom.f ∘ Monad.Algebra.Hom.f) (IsSplitEpi.id (multiplicationCover A))

/-- If the regular bimodule is projective, the bimodule epimorphism
`A ⊗ A ↠ A` splits and `A` is separable. -/
theorem separable_of_projective_regular
    [Projective ((toActionModules A A).obj (Bimod.regular A))] : IsSeparableAlgebraObject A.X :=
  (separable_iff_split_multiplicationCover A).2 <| IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩

end Bimodule

namespace MonadAlgebras
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M] (T : Monad M) [(T : M ⥤ M).Additive] [(T : M ⥤ M).Linear k]
  [PreservesFiniteColimits (T : M ⥤ M)]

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
