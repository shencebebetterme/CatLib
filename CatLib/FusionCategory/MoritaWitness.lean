/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:06:23 +08:00
-/
module

public import CatLib.FusionCategory.ModuleSupport
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Exact Morita witnesses for fusion categories

An exact witness `M` for `D^rev ≃ Fun_C(M,M)` is automatically nonzero,
indecomposable, and finite semisimple. The scalar endomorphisms of its
identity module functor rule out a proper stable union of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k]

/-- With projective tensor unit, exactness makes every module object
projective. Finite length then splits it as a finite sum of simples. -/
theorem IsExactModuleAction.semisimple (k : Type*) [Field k] {C M : Type*}
    [Category* C] [MonoidalCategory C] [Projective (𝟙_ C)] [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LocallyFinite k M] (ex : IsExactModuleAction C M) (m : M) :
    IsFiniteSemisimple m := by
  let proj := (isExactModuleAction_iff_of_projective_unit C).mp ex
  exact semisimple_of_split_sequences (fun S hs _ => by
    let := proj S.X₃
    exact ⟨hs.splittingOfProjective⟩) (LocallyFinite.finite_length (k := k) m)

namespace MoritaDualEquivalence

section Linear
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [Abelian C] [Abelian D] [Abelian M] [Linear k C] [Linear k D] [Linear k M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
  (e : MoritaDualEquivalence (C := C) (D := D) k M)

/-- The comparison is additive on transformations, computed componentwise. -/
instance comparisonAdditive : e.equiv.functor.Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    have w := e.linear 1 f.unmop g.unmop m
    simp only [one_smul] at w
    exact w

/-- The scalar equality on components makes the entire comparison `k`-linear. -/
instance comparisonLinear : e.equiv.functor.Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    have w := e.linear r f.unmop 0 m
    rw [add_zero] at w
    change _ = _ + (e.equiv.functor.map (0 : X ⟶ Y)).unmop.hom.hom.app m at w
    rw [e.equiv.functor.map_zero] at w
    exact w.trans (add_zero _)

end Linear

variable {C D M : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
  (e : MoritaDualEquivalence (C := C) (D := D) k M)
include e

/-- A Morita comparison identifies the scalar map `k → End(Id_M)`
with the scalars on the tensor unit of `D^rev`. -/
theorem dualUnitScalars : Function.Bijective (algebraMap k (End (𝟙_ (DualModuleCategory C M k)))) := by
  let := FusionCategory.reverseTensor (k := k) (C := D)
  let : e.equiv.symm.functor.Linear k := inferInstanceAs (e.equiv.inverse.Linear k)
  let : e.equiv.symm.functor.Monoidal := e.equiv.inverseMonoidal
  exact unit_scalars_of_equivalence k e.equiv.symm

/-- A semisimple Morita witness has a simple object since its identity
module functor has nonzero identity. -/
theorem nonempty_simples (ss : ∀ m : M, IsFiniteSemisimple m) : Nonempty (SimpleClass M) := by
  by_contra empty
  have sub (m : M) : 𝟙 m = 0 :=
    Semisimple.map_ext_simple (𝟭 M) (ss m) (fun i _ => (empty ⟨i⟩).elim)
  apply zero_ne_one (α := k)
  apply e.dualUnitScalars.injective
  rw [map_zero, map_one]
  apply End.ext
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (sub m).symm

/-- The simple objects of a semisimple Morita witness form one orbit
under simple constituents of the action. -/
theorem indecomposable (ss : ∀ m : M, IsFiniteSemisimple m) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) :=
  indecomposable_of_dualUnitScalars ss k e.dualUnitScalars.surjective

/-- An exact locally finite Morita witness is finite abelian. Acting on
one simple by the finitely many simples of `C` reaches every class. -/
theorem finiteAbelian [LocallyFinite k M] [∀ m : M, (actionRight C m).Additive]
    (ex : IsExactModuleAction C M) : FiniteAbelianCategory k M := by
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let ss := ex.semisimple k
  let := e.nonempty_simples ss
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := (e.indecomposable ss).finite_simples ss (IsMultifusionCategory.semisimple (k := k))
  exact FiniteAbelianCategory.ofSemisimple k M ss

end MoritaDualEquivalence
end CatLib
