/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:30:08 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonIsomorphism

/-! # Ribbon equivalences over the forgetful functor

We fix the braided tensor category of finite-dimensional H-modules and
its fiber functor. On the categorical side this means a k-linear braided
equivalence respecting the twist and a monoidal identification of the
fiber functors. On the algebraic side R-preserving automorphisms induce
such equivalences by restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)

local notation "C" => FiniteModuleRep k H
local notation "U" => forget k H

/-- Equivalence of ribbon structures over the fixed fiber functor. In particular
the tensor comparison participates in the isomorphism of forgetful functors. -/
def RibbonFiberEquivalent (r s : q.RepRibbon) : Prop :=
  letI := braidedCategory q
  letI := rigidCategory q.antipode_bijective
  ∃ E : C ≌ C, E.functor.Linear k ∧ ∃ b : E.functor.Braided, letI := b
    MonoidallyIsomorphic U (E.functor ⋙ U) ∧
    ∀ X, E.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.functor.obj X)

/-- Restriction of scalars on each factor is pullback of the whole tensor action. -/
theorem tensorAction_restrict (e : H ≃ₐc[k] H) (t : H ⊗[k] H) (X Y : C) :
    let f := e.toAlgEquiv.toAlgHom
    ((restrict k f).obj X).tensorAction ((restrict k f).obj Y) t =
      X.tensorAction Y (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap t) := by
  dsimp only
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, tensorAction_tmul, tensorAction_tmul]
    rfl

/-- A quasitriangular automorphism yields a braided restriction functor. -/
@[instance_reducible] def restrictBraided (e : H ≃ₐc[k] H) (he : q.PreservesR e) :
    letI := braidedCategory q
    (restrict k e.toAlgEquiv.toAlgHom).Braided := by
  letI := braidedCategory q
  refine { toMonoidal := restrictMonoidal k e.toBialgHom, braided := ?_ }
  intro X Y
  apply hom_ext
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  change TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val z) =
    TensorProduct.comm k X.V Y.V
      ((((restrict k e.toAlgEquiv.toAlgHom).obj X).tensorAction
        ((restrict k e.toAlgEquiv.toAlgHom).obj Y) q.R.val) z)
  exact congrArg (fun t : Module.End k (X.V ⊗[k] Y.V) => TensorProduct.comm k X.V Y.V (t z))
    ((congrArg (X.tensorAction Y) (show _ = q.R.val from he)).symm.trans
      (tensorAction_restrict e q.R.val X Y).symm)

theorem ribbonFiberEquivalent_of_isomorphic {r s : q.RibbonElement}
    (h : q.RibbonIsomorphic r s) :
    q.RibbonFiberEquivalent r.toRibbonStructure s.toRibbonStructure := by
  let := braidedCategory q
  let := rigidCategory q.antipode_bijective
  obtain ⟨e, he, hv⟩ := q.ribbonIsomorphic_equivalence.symm h
  refine ⟨restrictEquivalence k e.toAlgEquiv,
    inferInstanceAs ((restrict k e.toAlgEquiv.toAlgHom).Linear k), restrictBraided q e he,
    restrict_forget_monoidallyIsomorphic k e.toBialgHom, ?_⟩
  have hi : e s.v.inv = r.v.inv := by
    exact left_inv_eq_right_inv (a := r.v.val)
      (by rw [← hv, ← map_mul, s.v.inv_val, map_one]) r.v.val_inv
  intro X
  apply hom_ext
  apply ModuleCat.hom_ext
  exact congrArg X.ρ hi.symm

end CatLib.QuasitriangularStructure
