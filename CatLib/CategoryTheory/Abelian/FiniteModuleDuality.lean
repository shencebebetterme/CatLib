/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:30:08 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Equivalence
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality between finite left and right modules (EGNO 1.8.7)

Transposing the action on a finite-dimensional representation gives a
representation of the opposite algebra. Evaluation identifies each module
with its bidual, equivariantly on both sides. Finite dimension of the algebra
is needed only to pass to the categories of finitely generated modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleDuality
open CategoryTheory FiniteModuleRep
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v w

section Transpose
variable {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] (s : B →ₐ[k] Aᵐᵒᵖ)

/-- The transpose action along an algebra antihomomorphism. -/
def dualModule (X : FiniteModuleRep k A) : FiniteModuleRep k B where
  V := ModuleCat.of k (Module.Dual k X.V)
  finite := inferInstanceAs (FiniteDimensional k (Module.Dual k X.V))
  ρ := AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ X.ρ.toLinearMap ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ s.toLinearMap)
    (by
      change (X.ρ (s 1).unop).dualMap = _
      rw [map_one, MulOpposite.unop_one, map_one]
      rfl)
    (fun a b => by
      change (X.ρ (s (a * b)).unop).dualMap = _
      rw [map_mul, MulOpposite.unop_mul, map_mul]
      rfl)

/-- Right multiplication on the dual is precomposition by left multiplication. -/
@[simp] theorem dualModule_apply (X : FiniteModuleRep k A) (a : B)
    (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from (dualModule s X).ρ a φ) x = φ (X.ρ (s a).unop x) := rfl

/-- Transpose an intertwiner by precomposing functionals with its linear map. -/
def transpose {X Y : FiniteModuleRep k A} (f : X ⟶ Y) : dualModule s Y ⟶ dualModule s X where
  hom := ModuleCat.ofHom f.hom.hom.dualMap
  comm a φ := by
    apply LinearMap.ext
    intro x
    exact congrArg (show Module.Dual k Y.V from φ) (f.comm (s a).unop x).symm

/-- Contravariant linear duality, followed by restriction along `s`. -/
def dualFunctor : (FiniteModuleRep k A)ᵒᵖ ⥤ FiniteModuleRep k B where
  obj X := dualModule s X.unop
  map f := transpose s f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

instance dualFunctor_additive : (dualFunctor s).Additive where
  map_add {X Y f g} := by
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    exact map_add (show Module.Dual k X.unop.V from φ) _ _

instance dualFunctor_linear : (dualFunctor s).Linear k where
  map_smul {X Y} f a := by
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    exact map_smul (show Module.Dual k X.unop.V from φ) a _

end Transpose

section Representations
variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]

/-- From finite-dimensional left representations to right representations. -/
abbrev toRight : (FiniteModuleRep k A)ᵒᵖ ⥤ FiniteModuleRep k Aᵐᵒᵖ :=
  dualFunctor (AlgHom.id k Aᵐᵒᵖ)

/-- Reverse the construction using the canonical identification with the double opposite. -/
abbrev toLeft : FiniteModuleRep k Aᵐᵒᵖ ⥤ (FiniteModuleRep k A)ᵒᵖ :=
  (dualFunctor (AlgEquiv.opOp k A).toAlgHom).rightOp

/-- Evaluating against functionals is left-linear. -/
def leftBidual (X : FiniteModuleRep k A) :
    X ≅ ((toRight k A ⋙ toLeft k A).obj (Opposite.op X)).unop :=
  FiniteModuleRep.isoMk (Module.evalEquiv k X.V).toModuleIso (fun _ _ => rfl)

/-- The same evaluation map is right-linear for every right module. -/
def rightBidual (Y : FiniteModuleRep k Aᵐᵒᵖ) :
    Y ≅ (toLeft k A ⋙ toRight k A).obj Y :=
  FiniteModuleRep.isoMk (Module.evalEquiv k Y.V).toModuleIso (fun _ _ => rfl)

/-- Duality for finite-dimensional representations works over an arbitrary algebra. -/
def representationEquivalence : (FiniteModuleRep k A)ᵒᵖ ≌ FiniteModuleRep k Aᵐᵒᵖ :=
  CategoryTheory.Equivalence.mk (toRight k A) (toLeft k A)
    (NatIso.ofComponents (fun X => (leftBidual k A X.unop).op) (fun _ => rfl)).symm
    (NatIso.ofComponents (rightBidual k A) (fun _ => rfl)).symm

instance representationEquivalence_linear : (representationEquivalence k A).functor.Linear k :=
  dualFunctor_linear _

end Representations

section Finite
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- EGNO 1.8.7. The k-linear dual of a finite left module is a finite right
module. Both directions of the equivalence act by transposition on maps. -/
def equivalence : (FGModuleCat.{u} A)ᵒᵖ ≌ FGModuleCat.{u} Aᵐᵒᵖ :=
  (fgEquivalence k A).symm.op.trans
    ((representationEquivalence k A).trans (fgEquivalence k Aᵐᵒᵖ))

instance equivalence_linear : (equivalence k A).functor.Linear k := by
  let : (ofFG k A).op.Linear k :=
    ⟨fun f r => Quiver.Hom.unop_inj ((ofFG k A).map_smul r f.unop)⟩
  exact inferInstanceAs (((ofFG k A).op ⋙
    (representationEquivalence k A).functor ⋙ toFG k Aᵐᵒᵖ).Linear k)

instance equivalence_inverse_linear : (equivalence k A).inverse.Linear k := by
  infer_instance

/-- On underlying vector spaces the image of V is its ordinary k-linear dual. -/
def dualEquiv (V : FGModuleCat.{u} A) :
    (moduleFiber k Aᵐᵒᵖ).obj ((equivalence k A).functor.obj (Opposite.op V)) ≃ₗ[k]
      Module.Dual k V.obj :=
  underlyingEquiv k Aᵐᵒᵖ ((toRight k A).obj (Opposite.op ((ofFG k A).obj V)))

/-- The right action on the dual satisfies (φ · a)(v) = φ(a · v). -/
theorem dualEquiv_smul (V : FGModuleCat.{u} A) (a : A)
    (φ : (equivalence k A).functor.obj (Opposite.op V)) (x : V) :
    dualEquiv k A V (MulOpposite.op a • φ) x = dualEquiv k A V φ (a • x) := rfl

/-- A module homomorphism becomes its transpose under the equivalence. -/
theorem dualEquiv_map {V W : FGModuleCat.{u} A} (f : V ⟶ W)
    (φ : (equivalence k A).functor.obj (Opposite.op W)) (x : V) :
    dualEquiv k A V (((equivalence k A).functor.map f.op).hom.hom φ) x =
      dualEquiv k A W φ (f.hom.hom x) := rfl

end Finite
end CatLib.FiniteModuleDuality
