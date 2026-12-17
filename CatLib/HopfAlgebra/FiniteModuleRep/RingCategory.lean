/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:26:22 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Equivalence
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.TensorCategory.FiberFunctor
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Ring categories from fiber functors (EGNO Theorem 5.2.3)

After applying a faithful exact functor to finite-dimensional vector spaces,
each short exact sequence splits. A monoidal comparison therefore proves
exactness of tensoring on either side, even without duals or semisimplicity.
We apply this argument to the finite-dimensional representations of any bialgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

universe u v

namespace IsFiberFunctorBase

variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {F : C ⥤ ModuleCat.{u} k}

/-- Fiber dimension is a positive additive measure of objects, so it bounds
their composition length. This does not require a monoidal structure. -/
theorem locallyFinite (h : IsFiberFunctorBase k F) : LocallyFinite k C := by
  let := h.faithful
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := h.finite
  let := F.additive_of_preserves_binary_products
  refine ⟨?_, ?_⟩
  · intro X Y
    let e : (F.obj X ⟶ F.obj Y) ≃ₗ[k] (F.obj X →ₗ[k] F.obj Y) := ModuleCat.homLinearEquiv
    exact FiniteDimensional.of_injective (e.toLinearMap.comp (F.mapLinearMap k))
      (e.injective.comp F.map_injective)
  apply HasFiniteLength.of_measure (fun X => Module.finrank k (F.obj X))
  · intro X nz
    have : Nontrivial (F.obj X) := by
      by_contra! hzero
      apply nz
      rw [IsZero.iff_id_eq_zero]
      apply F.map_injective
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
    exact Module.finrank_pos
  · intro S hs
    let : Module.Finite k (S.map F).X₁ := h.finite S.X₁
    let : Module.Finite k (S.map F).X₃ := h.finite S.X₃
    exact ModuleCat.free_shortExact_finrank_add (hs.map_of_exact F) rfl rfl

variable [MonoidalCategory C] [F.Monoidal]

/-- Faithfulness identifies endomorphisms of the unit with scalars, since
the fiber of the unit is a line. -/
theorem unit_scalars (h : IsFiberFunctorBase k F) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  let := h.faithful
  let := h.linear
  let e : k ≃ₗ[k] F.obj (𝟙_ C) := (Functor.Monoidal.εIso F).toLinearEquiv
  have d : Module.finrank k (F.obj (𝟙_ C)) = 1 := e.finrank_eq.symm.trans (Module.finrank_self k)
  let s := LinearEquiv.smul_id_of_finrank_eq_one d
  have scalar (a : k) : (F.map (algebraMap k (End (𝟙_ C)) a).asHom).hom = s a := by
    change (F.map (a • 𝟙 (𝟙_ C))).hom = _
    rw [Functor.map_smul, F.map_id]
    rfl
  constructor
  · intro a b hab
    apply s.injective
    rw [← scalar, ← scalar, hab]
  · intro t
    obtain ⟨a, ha⟩ := s.surjective (F.map t.asHom).hom
    exact ⟨a, End.ext (F.map_injective (ModuleCat.hom_ext ((scalar a).trans ha)))⟩

/-- A fiber functor detects the ring-category axioms in a preadditive
monoidal abelian category. Neither the source nor its simple spectrum
needs to be finite. -/
theorem ringCategory [MonoidalPreadditive C] (h : IsFiberFunctorBase k F) :
    RingCategory k C := by
  let := h.faithful
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := F.additive_of_preserves_binary_products
  let := h.locallyFinite
  let := MonoidalLinear.ofFaithful k F
  refine { unit_scalars := h.unit_scalars, exact_left := ?_, exact_right := ?_ }
  · intro X S hs
    let e : F ⋙ tensorLeft (F.obj X) ≅ tensorLeft X ⋙ F :=
      NatIso.ofComponents (fun Y => Functor.Monoidal.μIso F X Y)
        (fun f => Functor.LaxMonoidal.μ_natural_right F X f)
    apply ShortExact.reflects_shortExact_of_faithful F
    exact ShortComplex.shortExact_of_iso (S.mapNatIso e)
      ((hs.map_of_exact F).splittingOfProjective.map (tensorLeft (F.obj X))).shortExact
  · intro X S hs
    let e : F ⋙ tensorRight (F.obj X) ≅ tensorRight X ⋙ F :=
      NatIso.ofComponents (fun Y => Functor.Monoidal.μIso F Y X)
        (fun f => Functor.LaxMonoidal.μ_natural_left F f X)
    apply ShortExact.reflects_shortExact_of_faithful F
    exact ShortComplex.shortExact_of_iso (S.mapNatIso e)
      ((hs.map_of_exact F).splittingOfProjective.map (tensorRight (F.obj X))).shortExact

end IsFiberFunctorBase

namespace FiniteModuleRep

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Bialgebra k A]

/-- The forgetful functor on finite-dimensional representations of any bialgebra
is a fiber functor over any field. -/
theorem isFiberFunctor : IsFiberFunctor k (forget k A) where
  faithful := inferInstance
  linear := inferInstance
  preservesFiniteLimits := inferInstance
  preservesFiniteColimits := inferInstance
  finite := fun X => X.finite

/-- EGNO 5.2.3. The finite-dimensional representations of any bialgebra form a
ring category. No antipode is needed. -/
instance ringCategory : RingCategory k (FiniteModuleRep k A) :=
  IsFiberFunctorBase.ringCategory (isFiberFunctor k A)

end FiniteModuleRep
end CatLib
