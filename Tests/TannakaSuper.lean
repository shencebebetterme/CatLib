/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:51:37 +08:00
-/
import CatLib.TensorCategory.Tannaka.SuperTannakian

/-! # Super reconstruction with no parity-lift assumption

Over `ℂ` parity on every simple is scalar. The resulting representation
category has the symmetry of `Rep(G,u)`, and the comparison recovers `F`.
-/

open CategoryTheory CatLib CatLib.Tannaka

universe u v
variable {C : Type u} [Category.{v} C] [SymmetricFusionCategory ℂ C]
  {F : C ⥤ ModuleCat ℂ} [F.Monoidal] {z : TensorAut F} (h : IsSuperFiberFunctor F z)

include h in
example : IsIntegralFusion (C := C) ℂ := integral_of_fiberFunctor F h.toIsFiberFunctorBase

include h in
example (i : SimpleClass C) : z.asIso.hom.hom.app i.rep = 𝟙 _ ∨
    z.asIso.hom.hom.app i.rep = -𝟙 _ := h.pure_simple i

include h in
example : ∃ (G : Type) (_ : Group G), Finite G ∧
    ∃ (e : G ≃* TensorAut F) (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
      e u = z ∧
      letI : BraidedCategory (FDRep ℂ G) := (representationSymmetry ℂ u hu sq).toBraidedCategory
      ∃ E : LinearBraidedEquivalence ℂ C (FDRep ℂ G),
        E.equiv.functor ⋙ Action.forget (FGModuleCat ℂ) G ⋙ (ModuleCat.isFG ℂ).ι = F :=
  h.reconstruct

example : IsSuperTannakian ℂ C ↔ ∃ (G : Type) (_ : Group G), Finite G ∧
    ∃ (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
      letI : BraidedCategory (FDRep ℂ G) := (representationSymmetry ℂ u hu sq).toBraidedCategory
      Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) :=
  isSuperTannakian_iff_exists_fdRep C

#print axioms Parity.koszul
#print axioms linearTrace_pairing
#print axioms IsSuperFiberFunctor.pivotalDimension_eq_trace
#print axioms IsSuperFiberFunctor.pure_simple
#print axioms IsSuperFiberFunctor.reconstruct
#print axioms isSuperTannakian_iff_exists_fdRep
