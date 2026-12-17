/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:32:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.GeneratorCriteria
public import CatLib.TensorCategory.Module.Reachability
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Internal Hom and generators (EGNO §§7.10.3–7.10.5)

The first exercise follows by transporting projectivity across the action
adjunction. In the corrected second exercise, the module category must be
exact and the generation condition concerns all composition factors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace ModuleInternalHom

variable {C M : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M] [EnoughProjectives C]
  {m : M} {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))

/-- Exactness of the internal Hom out of `m` follows as soon as all translates
of `m` by projectives are projective. Left exactness already follows from
the adjunction. -/
theorem preservesFiniteColimits_of_projective_translates
    (proj : ∀ P : C, Projective P → Projective (P ⊙ₗ m)) :
    PreservesFiniteColimits (functor h) := by
  let := (actionAdjunction h).isRightAdjoint
  let : (actionRight C m).PreservesProjectiveObjects := ⟨fun {P} hp => proj P hp⟩
  let := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
    (actionAdjunction h)
  let := Functor.preservesHomology_of_preservesEpis_and_kernels (functor h)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- EGNO 7.10.3(i). Every translate of a projective module object is
projective because the right adjoint of the translation is exact. -/
theorem preservesFiniteColimits_of_projective [RigidCategory C] [Projective m] :
    PreservesFiniteColimits (functor h) := by
  apply preservesFiniteColimits_of_projective_translates h
  intro P _
  let := (actionLeft_exact (M := M) (ᘁP : C)).2
  exact (actionDualAdjunction M (ᘁP : C) P).map_projective m inferInstance

/-- EGNO 7.10.3(ii). The module category may be decomposable. -/
theorem preservesFiniteColimits_of_exactAction (exactM : IsExactModuleAction C M) :
    PreservesFiniteColimits (functor h) :=
  preservesFiniteColimits_of_projective_translates h fun P hp => exactM P hp m

omit [EnoughProjectives C] [Abelian C] [Abelian M] in
include h in
/-- For a separator the right adjoint is faithful, so the counit exhibits
every module object as a quotient of a translate. -/
theorem generator_of_separator (hm : IsSeparator m) (n : M) :
    ∃ (X : C) (f : X ⊙ₗ m ⟶ n), Epi f := by
  let := faithful_of_separator h hm
  exact ⟨H n, (actionAdjunction h).counit.app n, inferInstance⟩

variable (k : Type*) [Field k] [Linear k C] [Linear k M] [RigidCategory C]
  [LinearModuleCategory C M k]

include k h in
/-- If the simples are subquotients of translates, the evaluation onto
any object is epic. Indeed, a nonzero map from that object to a simple
admits a lift of a projective translate, and cannot kill evaluation. -/
theorem epi_eval_of_simple_factors (exactM : IsExactModuleAction C M)
    (gen : ∀ j : SimpleClass M, ∃ X : C, IsSubquotientOf j.rep (X ⊙ₗ m))
    (n : M) : Epi (h n).eval := by
  apply epi_of_injective_precomp_simple _ (LocallyFinite.finite_length (k := k) _)
  intro j a b he
  apply sub_eq_zero.mp
  by_contra nz
  have := epi_of_nonzero_to_simple nz
  obtain ⟨X, sub⟩ := gen j
  obtain ⟨Y, p, ep⟩ := sub.exists_translate_epi k exactM
  let P := Projective.over Y
  let q : P ⊙ₗ m ⟶ j.rep := (actionRight C m).map (Projective.π Y) ≫ p
  have : Epi q := epi_comp ((actionRight C m).map (Projective.π Y)) p
  have : Projective (P ⊙ₗ m) := exactM P inferInstance m
  let f := Projective.factorThru q (a - b)
  let t := (h n).homEquiv.symm f
  have fac : t ⊵ₗ m ≫ (h n).eval = f :=
    ((h n).homEquiv_eq t).symm.trans ((h n).homEquiv.apply_symm_apply f)
  have hz : (h n).eval ≫ (a - b) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero.mpr he]
  have eq : q = 0 := by
    rw [← show f ≫ (a - b) = q from Projective.factorThru_comp q (a - b), ← fac,
      Category.assoc, hz, comp_zero]
  exact Simple.not_isZero _ (IsZero.of_epi_eq_zero q eq)

include k h in
/-- EGNO 7.10.4 (corrected). Being a quotient generator is equivalent to
each simple occurring as a composition factor of some translate. -/
theorem generator_iff_simple_factors (exactM : IsExactModuleAction C M) :
    (∀ n : M, ∃ (X : C) (f : X ⊙ₗ m ⟶ n), Epi f) ↔
      ∀ j : SimpleClass M, ∃ X : C, IsSubquotientOf j.rep (X ⊙ₗ m) := by
  constructor
  · intro gen j
    obtain ⟨X, f, epi⟩ := gen j.rep
    exact ⟨X, _, 𝟙 _, f, inferInstance, inferInstance⟩
  · intro gen n
    exact ⟨H n, (h n).eval, epi_eval_of_simple_factors h k exactM gen n⟩

end ModuleInternalHom

namespace ModuleInternalHom
universe u v w

variable (k : Type*) [Field k] {C : Type u} {M : Type w}
  [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] [FiniteAbelianCategory k C]

include k in
/-- EGNO 7.10.5(i). A projective separator gives a faithful exact internal
Hom. Its internal endomorphisms thus present the whole module category. -/
theorem exists_moduleEquivalence_of_finite [FiniteAbelianCategory k M] :
    ∃ A : Mon C, Nonempty (ModuleEquivalence C M (RightModules A.X)) := by
  obtain ⟨m, proj, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  choose H rep using fun n : M => exists_rep (C := C) k m n
  let t := fun n => (rep n).some
  let := preservesFiniteColimits_of_projective t
  exact ⟨endAlgebra (t m), ⟨reconstructionOfGenerator t (generator_of_separator t sep)⟩⟩

include k in
/-- In a finite acting category the criterion requires no separately
chosen family of internal Homs (corrected EGNO 7.10.4). -/
theorem generator_iff_composition_factors (exactM : IsExactModuleAction C M) (m : M) :
    (∀ n : M, ∃ (X : C) (f : X ⊙ₗ m ⟶ n), Epi f) ↔
      ∀ j : SimpleClass M, ∃ X : C, IsSubquotientOf j.rep (X ⊙ₗ m) := by
  choose H rep using fun n : M => exists_rep (C := C) k m n
  exact generator_iff_simple_factors (fun n => (rep n).some) k exactM

include k in
/-- On a single orbit any nonzero object generates. Pick a simple quotient
of `m` and use the quotient description of reachability. -/
theorem generator_of_reachable (exactM : IsExactModuleAction C M)
    (reach : ∀ i j : SimpleClass M, ActionReachable C i j) {m : M} (hm : ¬ IsZero m)
    (n : M) : ∃ (X : C) (f : X ⊙ₗ m ⟶ n), Epi f := by
  refine ((generator_iff_composition_factors k exactM m).mpr ?_) n
  intro j
  obtain ⟨i, q, epi⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
  obtain ⟨X, f, ep⟩ := (reach i j).exists_translate_epi k exactM
  let := (actionLeft_exact (M := M) X).2
  exact ⟨X, _, 𝟙 _, (actionLeft M X).map q ≫ f, inferInstance, inferInstance⟩

/-- EGNO 7.10.5(ii), for any chosen representing family. The comparison
really sends `n` to `[m,n]` with its right action by composition. -/
def reconstructionOfSimpleFactors {m : M} {H : M → C}
    (h : ∀ n, ModuleInternalHom C m n (H n)) (exactM : IsExactModuleAction C M)
    (gen : ∀ j : SimpleClass M, ∃ X : C, IsSubquotientOf j.rep (X ⊙ₗ m)) :
    ModuleEquivalence C M (RightModules (endAlgebra (h m)).X) := by
  let := preservesFiniteColimits_of_exactAction h exactM
  exact reconstructionOfGenerator h ((generator_iff_simple_factors h k exactM).mpr gen)

end ModuleInternalHom
end CatLib
