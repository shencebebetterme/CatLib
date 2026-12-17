/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:59:53 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModuleSemisimplicity
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction

/-! # Separability of internal endomorphism algebras

For a semisimple abelian module category, the internal endomorphism algebra
`[m,m]` is separable even if `m` does not generate the category. Indeed,
the left adjoint of Beck comparison is fully faithful whenever the right
adjoint preserves reflexive coequalizers. It follows that every module over
`[m,m]` is projective, hence semisimple.

See EGNO, *Tensor Categories*, §7.10, and ENO, *On fusion categories*,
Theorem 2.18.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v u w

open CategoryTheory.Monad.MonadicityInternal in
/-- If `F ⊣ U` is an adjunction out of a category of projectives and
`U` preserves finite colimits, all algebras over `U F` are projective.
The left adjoint of comparison is fully faithful without conservativity. -/
theorem projective_of_adjunction_monad {C D : Type*} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [HasCoequalizers D]
    [PreservesFiniteColimits U] (p : ∀ Y : D, Projective Y)
    (X : a.toMonad.Algebra) : Projective X := by
  let j := comparisonAdjunction a
  let (A : a.toMonad.Algebra) : IsIso (j.unit.app A) := by
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget a.toMonad) ?_ _
    change IsIso ((comparisonAdjunction a).unit.app A).f
    rw [comparisonAdjunction_unit_f]
    exact (IsColimit.coconePointUniqueUpToIso (Monad.beckCoequalizer A)
      (unitColimitOfPreservesCoequalizer A)).isIso_hom
  let : IsIso j.unit := NatIso.isIso_of_isIso_app _
  let ff := j.fullyFaithfulLOfIsIsoUnit
  let := ff.full
  let := ff.faithful
  exact j.projective_of_map_projective X (p _)

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [MonoidalLeftAction C M]

/-- In a semisimple module category over a fusion category in characteristic
zero, every internal End `[m,m]` is separable. No generator is required. -/
theorem ModuleInternalHom.separable_endAlgebra {m : M} {H : M → C}
    (h : ∀ n, ModuleInternalHom C m n (H n)) (ss : ∀ n : M, IsFiniteSemisimple n) :
    IsSeparableAlgebraObject (endAlgebra (h m)).X := by
  let p := projective_of_semisimple ss
  let (Y : M) : Projective Y := p Y
  let := (exact_of_all_projective (functor h)).2
  let E := Monad.algebraEquivOfIsoMonads (tensorEndMonadIso h)
  have proj (R : RightModules (endAlgebra (h m)).X) : Projective R :=
    (E.map_projective_iff R).mp (projective_of_adjunction_monad (actionAdjunction h) p _)
  apply (RightModules.separable_iff_semisimple k (endAlgebra (h m))).mpr
  intro R
  apply semisimple_of_split_sequences _ (HasFiniteLength.of_faithful_exact k
    (rightModuleMonad (endAlgebra (h m)).X).forget R)
  intro S hs _
  let := proj S.X₃
  exact ⟨hs.splittingOfProjective⟩

end CatLib
