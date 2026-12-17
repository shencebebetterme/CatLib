/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:52:39 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.Reconstruction.Quasi.Uniqueness
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Transporting a fiber functor to the ordinary forgetful functor (EGNO 5.14.4)

Proposition 5.12.8 identifies the underlying functors. Matching their unit
maps before transporting the monoidal structure gives the normalization
needed to recover a bialgebra twist.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

universe u v

namespace IsFiberFunctorBase

variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F G : C ⥤ ModuleCat.{u} k} [F.Monoidal]

/-- Retain the natural tensor and unit comparisons of a fiber functor. -/
def quasiFiberStructure (h : IsFiberFunctorBase k F) : QuasiFiberStructure k F where
  base := h
  unitIso := εIso F
  tensorIso := μNatIso F

/-- Transport a fiber functor to any given quasi-fiber functor on the same finite
ring category with left duals, keeping the latter's prescribed unit comparison. -/
theorem exists_monoidal_on [MonoidalPreadditive C] [RingCategory k C]
    [RightRigidCategory C] [FiniteAbelianCategory k C] (hF : IsFiberFunctorBase k F)
    (K : QuasiFiberStructure k G) :
    ∃ m : G.Monoidal, letI := m
      ε G = K.unitIso.hom ∧ ∃ e : F ≅ G, e.hom.IsMonoidal := by
  let J := hF.quasiFiberStructure
  obtain ⟨i⟩ := J.nonempty_iso K
  let e := J.matchUnit K i
  exact ⟨transport e, (transport_ε e).trans (J.matchUnit_unit K i),
    e, natTransIsMonoidal_of_transport e⟩

end IsFiberFunctorBase

namespace FiniteModuleRep

/-- The surjectivity step of EGNO 5.14.4. Every fiber functor on finite-dimensional
H-modules is monoidally isomorphic to the ordinary forgetful functor equipped
with a possibly new tensor comparison and the identity unit map. -/
theorem exists_forget_monoidal (k : Type u) (H : Type v) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H]
    (F : FiniteModuleRep k H ⥤ ModuleCat.{u} k) [F.Monoidal] (hF : IsFiberFunctor k F) :
    ∃ m : (forget k H).Monoidal, letI := m
      ε (forget k H) = 𝟙 _ ∧ ∃ e : F ≅ forget k H, e.hom.IsMonoidal := by
  let := finiteAbelianOfLarge k H
  exact hF.exists_monoidal_on (isFiberFunctor k H).quasiFiberStructure

end FiniteModuleRep
end CatLib
