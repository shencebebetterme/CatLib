/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:58:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactPairRankOne
public import CatLib.TensorCategory.Module.ExactPairGenerator
public import CatLib.TensorCategory.Module.ExactPairFull
public import CatLib.TensorCategory.FullCounit

/-! # Fullness implies dominance of the dual (EGNO 7.17.4)

At a separator of `M`, every module endofunctor is a quotient of a
rank-one endofunctor. The internal Hom comparison embeds that rank-one
endofunctor into the restriction of a rank-one endofunctor over `D`.
This gives the required subquotient directly.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
    (M : Type*) [Category* M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction D M] [LinearModuleCategory D M k]

/-- The rank-one proof works for multitensor categories whenever the
counit is monic, over an arbitrary field. -/
theorem dualTensorFunctor_dominant_of_mono_counit
    (exactD : IsExactModuleAction D M) (pair : IsExactPair F M)
    {R : D ⥤ C} (a : F ⊣ R) (mono : ∀ Y, Mono (a.counit.app Y)) :
    IsDominant (dualTensorFunctor k F M) := by
  let := RestrictAction.action F M
  let := RestrictAction.linearOfTensorFunctor F M k
  have exactC : IsExactModuleAction C M := pair
  obtain ⟨X, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let d := orbitRightAdjointData k exactD X
  let c := orbitRightAdjointData k exactC X
  intro Y
  obtain ⟨Z, p, ep⟩ := exists_epi_rankOne k exactC X sep Y
  obtain ⟨i, mi⟩ := RestrictAction.exists_mono_rankOne F k a mono X Z d.2 c.2
  exact ⟨rankOne d.1 Z, rankOne c.1 Z, i, p, mi, ep⟩

section Tensor

variable {A B : Type*} [Category* A] [Category* B] [FiniteTensorCategory k A]
    [FiniteTensorCategory k B] [IsAlgClosed k] (L : A ⥤ B) [L.Monoidal] [L.Additive]
    [IsTensorFunctor k L] (N : Type*) [Category* N] [Abelian N] [Linear k N]
    [FiniteAbelianCategory k N] [MonoidalLeftAction B N] [LinearModuleCategory B N k]

/-- The injective-to-surjective direction of EGNO 7.17.4.
Indecomposability of the module category is unnecessary. -/
theorem dualTensorFunctor_dominant_of_full [L.Full]
    (exactB : IsExactModuleAction B N) (pair : IsExactPair L N) :
    IsDominant (dualTensorFunctor k L N) := by
  let : PreservesFiniteColimits L :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi L).mpr
      fun S h => ⟨(IsTensorFunctor.exactSeq (k := k) S h).exact,
        (IsTensorFunctor.exactSeq (k := k) S h).epi_g⟩
  let : L.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k L
  let a := Adjunction.ofIsLeftAdjoint L
  exact dualTensorFunctor_dominant_of_mono_counit k L N exactB pair a
    (IsTensorFunctor.mono_counit_of_full k a)

end Tensor
end CatLib
