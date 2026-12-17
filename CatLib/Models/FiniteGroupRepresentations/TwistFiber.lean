/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:41:48 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.GroupAlgebra
public import CatLib.TensorCategory.Reconstruction.FiberReindex
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistClassification

/-! # Twists of the group algebra and fiber functors (EGNO 7.12.24)

Apply the classification in §5.14 to the group algebra, then transport
along the tensor equivalence with `FDRep`. The source is fixed throughout.
The target consists of finite-dimensional vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped MonoidAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (G : Type v) [Field k] [Group G]

local instance : (groupAlgebraFunctor k G).asEquivalence.functor.Monoidal :=
  groupAlgebraFunctor_monoidal k G

local instance : (groupAlgebraFunctor k G).asEquivalence.functor.Linear k :=
  groupAlgebraFunctor_linear k G

/-- A twist changes the tensorator of the ordinary forgetful functor. -/
def twistFiber (J : BialgebraTwist k k[G]) : FiniteFiberFunctor k (FDRep k G) :=
  (FiberFunctor.reindex (groupAlgebraFunctor k G).asEquivalence J.fiber).toFinite

@[simp] theorem twistFiber_obj (J : BialgebraTwist k k[G]) (X : FDRep k G) :
    (twistFiber k G J).F.obj X = X.V := rfl

/-- On any two representations the tensor comparison acts by the twist itself. -/
theorem twistFiber_μ_apply (J : BialgebraTwist k k[G]) (X Y : FDRep k G) (z : X ⊗[k] Y) :
    (μ (twistFiber k G J).F X Y).hom.hom z =
      ((groupAlgebraFunctor k G).obj X).tensorAction ((groupAlgebraFunctor k G).obj Y)
        J.val.val z := rfl

variable [Finite G]

/-- Over any field and for every finite group, gauge classes of twists of
`k[G]` correspond bijectively to monoidal isomorphism classes of fiber functors
on `FDRep k G`. No semisimplicity assumption is required. -/
def twistFiberClassification :
    BialgebraTwist.Classes k k[G] ≃ FiniteFiberFunctor.Classes k (FDRep k G) :=
  (BialgebraTwist.classification k k[G]).trans
    ((FiberFunctor.reindexClasses k (groupAlgebraFunctor k G).asEquivalence).trans
      (FiberFunctor.finiteClassesEquiv k (FDRep k G)))

@[simp] theorem twistFiberClassification_mk (J : BialgebraTwist k k[G]) :
    twistFiberClassification k G ⟦J⟧ = ⟦twistFiber k G J⟧ := rfl

/-- The equivalence relation on the algebra side is precisely the gauge formula on p. 115. -/
theorem twistFiber_iso_iff (J K : BialgebraTwist k k[G]) :
    MonoidallyIsomorphic (twistFiber k G J).F (twistFiber k G K).F ↔ J.GaugeEquivalent K := by
  change twistFiber k G J ≈ twistFiber k G K ↔ J ≈ K
  have eq := (twistFiberClassification k G).injective.eq_iff (a := ⟦J⟧) (b := ⟦K⟧)
  rw [twistFiberClassification_mk, twistFiberClassification_mk] at eq
  exact ⟨fun h => Quotient.exact (eq.mp (Quotient.sound h)),
    fun h => Quotient.exact (eq.mpr (Quotient.sound h))⟩

/-- Every fiber functor on this fixed category arises from a twist. -/
theorem exists_twistFiber (P : FiniteFiberFunctor k (FDRep k G)) :
    ∃ J : BialgebraTwist k k[G], MonoidallyIsomorphic P.F (twistFiber k G J).F := by
  obtain ⟨c, h⟩ := (twistFiberClassification k G).surjective ⟦P⟧
  induction c using Quotient.inductionOn with
  | _ J =>
    rw [twistFiberClassification_mk] at h
    exact ⟨J, Quotient.exact h.symm⟩

end CatLib.FiniteGroupRepresentations
