/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:03:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Transport
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The group algebra of the group-like elements (EGNO 6.2.7)

Mathlib's linear independence theorem proves injectivity directly, with no
finiteness or algebraic closure assumption. The same construction applies
to the group algebra of any subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib
open MonoidAlgebra HopfAlgebra
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H]

section Bialgebra
variable [Bialgebra k H]

/-- The canonical bialgebra map sends the basis element at g to g itself. -/
@[simp] theorem liftGroupLikeBialgHom_basis (g : GroupLike k H) :
    liftGroupLikeBialgHom (R := k) (A := H) (MonoidAlgebra.basis _ k g) = g.val := by
  simp [liftGroupLikeBialgHom]

/-- A group algebra embeds because distinct group-like elements are independent. -/
theorem liftGroupLikeBialgHom_injective :
    Function.Injective (liftGroupLikeBialgHom (R := k) (A := H)) := by
  let b := MonoidAlgebra.basis (GroupLike k H) k
  have e : (liftGroupLikeBialgHom (R := k) (A := H)).toLinearMap =
      b.constr k GroupLike.val := by
    apply b.ext
    intro g
    rw [Module.Basis.constr_basis]
    exact liftGroupLikeBialgHom_basis k H g
  change Function.Injective (liftGroupLikeBialgHom (R := k) (A := H)).toLinearMap
  rw [e]
  exact b.injective_constr_of_linearIndependent linearIndep_groupLikeVal

/-- Every finite-dimensional bialgebra has finitely many group-like elements. -/
theorem finite_groupLike [FiniteDimensional k H] : Finite (GroupLike k H) :=
  (linearIndep_groupLikeVal (R := k) (A := H)).finite

end Bialgebra

variable [HopfAlgebra k H] (G : Subgroup (GroupLike k H))

/-- The Hopf algebra homomorphism induced by the inclusion of a subgroup. -/
def groupLikeSubgroupMap : MonoidAlgebra k G →ₐc[k] H :=
  liftGroupLikeBialgHom.comp (mapDomainBialgHom k G.subtype)

theorem groupLikeSubgroupMap_injective : Function.Injective (groupLikeSubgroupMap k H G) :=
  (liftGroupLikeBialgHom_injective k H).comp
    (MonoidAlgebra.mapDomain_injective (R := k) G.subtype_injective)

theorem groupLikeSubgroupMap_antipode (x : MonoidAlgebra k G) :
    antipode k (groupLikeSubgroupMap k H G x) = groupLikeSubgroupMap k H G (antipode k x) :=
  antipode_bialgHom _ _

end CatLib
