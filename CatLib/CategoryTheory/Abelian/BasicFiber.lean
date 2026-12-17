/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:28:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # The basic fiber functor of a finite abelian category (EGNO 1.9.15)

Take one projective cover of each simple class and apply the linear
coyoneda functor to their biproduct. This gives a faithful exact functor
with finite-dimensional values. Splitness is needed only to show that
the fibers of simple objects are lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteAbelianCategory
open CategoryTheory Limits Opposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

/-- The direct sum of the chosen projective covers, each taken once. -/
def basicGenerator : C := by
  let := finite_simples (k := k) (C := C)
  exact ⨁ (SimpleProjectiveCovers.choose k C).obj

instance basicGenerator_projective : Projective (basicGenerator k C) := by
  let := finite_simples (k := k) (C := C)
  exact projective_biproduct (SimpleProjectiveCovers.choose k C).obj

/-- Each simple representative is a quotient of the basic generator. -/
theorem basicGenerator_epi (i : SimpleClass C) :
    ∃ p : basicGenerator k C ⟶ i.rep, Epi p := by
  let := finite_simples (k := k) (C := C)
  let P := SimpleProjectiveCovers.choose k C
  exact ⟨_, epi_comp' (inferInstance : Epi (biproduct.π P.obj i)) (P.isCover i).epi⟩

/-- If a map is nonzero, its image has a simple quotient. Lift a
surjection from the basic generator to that quotient through the source. -/
theorem basicGenerator_isSeparator : IsSeparator (basicGenerator k C) := by
  apply (Preadditive.isSeparator_iff _).2
  intro X Y f hf
  by_contra nz
  have hn : ¬ IsZero (Abelian.image f) := fun z => nz (by
    rw [← Abelian.image.fac f, z.eq_zero_of_src (Abelian.image.ι f), comp_zero])
  obtain ⟨i, q, epi⟩ := (LocallyFinite.finite_length (k := k) _).exists_epi_simple hn
  obtain ⟨p, hp⟩ := basicGenerator_epi k C i
  let a := Projective.factorThru p (Abelian.factorThruImage f ≫ q)
  have ha : a ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).mp
    simpa using hf a
  have h : p = 0 := by
    rw [← Projective.factorThru_comp p (Abelian.factorThruImage f ≫ q), ← Category.assoc,
      ha, zero_comp]
  exact Simple.not_isZero i.rep (IsZero.of_epi_eq_zero p h)

/-- The linear, module-valued fiber functor of the basic generator. -/
def basicFiber : C ⥤ ModuleCat.{v} k := (linearCoyoneda k C).obj (op (basicGenerator k C))

instance basicFiber_additive : (basicFiber k C).Additive := by unfold basicFiber; infer_instance

instance basicFiber_linear : (basicFiber k C).Linear k := by unfold basicFiber; infer_instance

instance basicFiber_faithful : (basicFiber k C).Faithful := by
  have : (basicFiber k C ⋙ forget _).Faithful :=
    (isSeparator_iff_faithful_coyoneda_obj _).mp (basicGenerator_isSeparator k C)
  exact Functor.Faithful.of_comp _ (forget _)

instance basicFiber_preservesFiniteLimits : PreservesFiniteLimits (basicFiber k C) := by
  have : PreservesFiniteLimits (basicFiber k C ⋙ forget _) :=
    inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op (basicGenerator k C))))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget _)

instance basicFiber_preservesFiniteColimits : PreservesFiniteColimits (basicFiber k C) := by
  have : (basicFiber k C).PreservesEpimorphisms := by
    constructor
    intro X Y f hf
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    exact ⟨Projective.factorThru a f, Projective.factorThru_comp a f⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (basicFiber k C)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

instance basicFiber_finiteDimensional (X : C) :
    FiniteDimensional k ((basicFiber k C).obj X) :=
  inferInstanceAs (FiniteDimensional k (basicGenerator k C ⟶ X))

variable {C}

/-- Over a split field only the summand covering the class of `X`
contributes, and it contributes one copy of the field. -/
theorem finrank_basicFiber_obj_simple (hs : IsSplit k C) (X : C) [Simple X] :
    Module.finrank k ((basicFiber k C).obj X) = 1 := by
  let := finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  change Module.finrank k (basicGenerator k C ⟶ X) = 1
  rw [← (Linear.homCongr k (Iso.refl (basicGenerator k C)) (SimpleClass.repOfIso X)).finrank_eq]
  change Module.finrank k (⨁ P.obj ⟶ (SimpleClass.of X).rep) = 1
  rw [(biproductHomLinearEquiv k P.obj _).finrank_eq, Module.finrank_pi_fintype]
  simp [P.finrank_hom_rep k hs]

end CatLib.FiniteAbelianCategory

namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

include k in
/-- In a Hom-finite abelian category with a separator, finite presentations
give a small family representing every isomorphism class. The separator
need not be projective. -/
theorem essentiallySmall_of_separator [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (P : C) (sep : IsSeparator P) : EssentiallySmall.{v} C := by
  classical
  let V (n : ℕ) := ⨁ fun _ : Fin n => P
  let obj : (Σ m n : ℕ, V m ⟶ V n) → Skeleton C := fun f => toSkeleton (cokernel f.2.2)
  refine (essentiallySmall_iff C).mpr ⟨small_of_surjective (f := obj) ?_, inferInstance⟩
  intro X
  let Y := (fromSkeleton C).obj X
  let p : V (Module.finrank k (P ⟶ Y)) ⟶ Y := biproduct.desc (Module.finBasis k (P ⟶ Y))
  have : Epi p := FiniteRightAdjoint.epi_basisDesc k P Y sep
  let q : V (Module.finrank k (P ⟶ kernel p)) ⟶ kernel p :=
    biproduct.desc (Module.finBasis k (P ⟶ kernel p))
  have : Epi q := FiniteRightAdjoint.epi_basisDesc k P (kernel p) sep
  refine ⟨⟨_, _, q ≫ kernel.ι p⟩, toSkeleton_eq_iff.mpr ⟨cokernelEpiComp q (kernel.ι p) ≪≫ ?_⟩⟩
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι p))
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))

include k in
/-- Every finite abelian category is essentially small in its morphism universe. -/
theorem FiniteAbelianCategory.essentiallySmall [FiniteAbelianCategory k C] :
    EssentiallySmall.{v} C :=
  essentiallySmall_of_separator k C _ (FiniteAbelianCategory.basicGenerator_isSeparator k C)

end CatLib
