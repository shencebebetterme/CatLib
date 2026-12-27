/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:57:48 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeDimensionColimits
public import CatLib.TensorCategory.Center.DimensionRatio

/-!
# Exact functors out of and into the relative center

The forgetful functor creates finite limits and colimits and reflects isomorphisms.
Abelianness and finite length therefore descend from the ambient category.
Restriction of half-braidings is exact since its composite with the forgetful
functor is the ordinary center forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]

instance : (restrict F).Faithful where
  map_injective := fun h => Center.ext _ _ (congrArg Hom.f h)

/-- A relative endomorphism is determined by its underlying morphism. In
particular a scalar endomorphism ring stays scalar in the relative center. -/
theorem scalarEnd [Preadditive D] [MonoidalPreadditive D]
    (k : Type*) [CommSemiring k] [Linear k D] [MonoidalLinear k D]
    (X : RelativeCenter F) (h : Function.Bijective (algebraMap k (End X.1))) :
    Function.Bijective (algebraMap k (End X)) := by
  have scalar (r : k) : ((algebraMap k (End X) r).asHom).f =
      (algebraMap k (End X.1) r).asHom := rfl
  constructor
  · intro r s hrs
    apply h.injective
    exact End.ext (by simpa only [scalar] using congrArg (fun z : End X => z.asHom.f) hrs)
  · intro f
    obtain ⟨r, hr⟩ := h.surjective (End.of f.asHom.f)
    exact ⟨r, End.ext (Hom.ext ((scalar r).trans (congrArg End.asHom hr)))⟩

section Abelian
variable [RigidCategory D] [Abelian D] [MonoidalPreadditive D]

omit [RigidCategory D] in
instance [∀ X : C, HasLeftDual (F.obj X)] [∀ X : C, HasRightDual (F.obj X)] : Abelian (RelativeCenter F) :=
  CatLib.abelianOfConservativeFunctor (forget F)

instance : PreservesFiniteLimits (restrict F) := by
  let : PreservesFiniteLimits (restrict F ⋙ forget F) :=
    inferInstanceAs (PreservesFiniteLimits (Center.forget D))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget F)

instance : PreservesFiniteColimits (restrict F) := by
  let : PreservesFiniteColimits (restrict F ⋙ forget F) :=
    inferInstanceAs (PreservesFiniteColimits (Center.forget D))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget F)

variable (k : Type*) [Field k] [Linear k D] [MonoidalLinear k D]

omit [RigidCategory D] in
instance [∀ X : C, HasLeftDual (F.obj X)] [∀ X : C, HasRightDual (F.obj X)] [LocallyFinite k D] : LocallyFinite k (RelativeCenter F) where
  hom_finite _ _ := FiniteDimensional.of_injective ((forget F).mapLinearMap k)
    (forget F).map_injective
  finite_length := HasFiniteLength.of_faithful_exact k (forget F)

variable (G : C ⥤ D) [G.Monoidal]

/-- Forgetting a relative half-braiding is an exact tensor functor. -/
theorem forget_isTensorFunctor : IsTensorFunctor k (forget G) where
  exactSeq _ h := h.map_of_exact _

/-- Restriction along a monoidal functor is an exact tensor functor. -/
theorem restrict_isTensorFunctor : IsTensorFunctor k (restrict G) where
  exactSeq _ h := h.map_of_exact _

end Abelian

/-- Every object is a subquotient of an underlying relative central object:
one may even restrict an ordinary half-braiding. -/
theorem dominant_forget (k : Type*) [Field k] [IsAlgClosed k]
    {A : Type*} [Category* A] [FiniteTensorCategory k A] (G : C ⥤ A) [G.Monoidal] :
    IsDominant (forget G) := by
  intro X
  obtain ⟨Z, S, i, p, hi, hp⟩ := CentralEnd.dominant_forget k X
  exact ⟨(restrict G).obj Z, S, i, p, hi, hp⟩

end CatLib.RelativeCenter
