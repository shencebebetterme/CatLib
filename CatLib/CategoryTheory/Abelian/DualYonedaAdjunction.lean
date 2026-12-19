/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:56:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.VectorDualEquivalence
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Pullback of dualized representables along a left adjoint -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits Opposite
open scoped Classical
set_option maxHeartbeats 600000
universe l v
variable {k : Type v} [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
variable {P : Type*} [Category.{v} P] [Abelian P] [Linear k P]
    {L : P ⥤ C} {R : C ⥤ P} [L.Additive] [L.Linear k] (a : L ⊣ R)
set_option backward.isDefEq.respectTransparency false

/-- Pulling the scalar probe at X back along L yields the probe at R(X). -/
def probeAdjunction (X : C) : L ⋙ probe k X ≅ probe k (R.obj X) :=
  NatIso.ofComponents (fun b => (LinearAdjunction.homEquiv k a b X).dualMap.toModuleIso) (by
    intro b c f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro g
    exact congrArg (show Module.Dual k (L.obj b ⟶ X) from φ)
      (a.homEquiv_naturality_left_symm f g).symm)

/-- Naturality in the representing object. -/
theorem probeAdjunction_natural {X Y : C} (f : Y ⟶ X) :
    Functor.whiskerLeft L (probeMap k f) ≫ (probeAdjunction (k := k) a Y).hom =
      (probeAdjunction a X).hom ≫ probeMap k (R.map f) := by
  ext b φ
  apply LinearMap.ext
  intro g
  exact congrArg (show Module.Dual k (L.obj b ⟶ X) from φ)
    (a.homEquiv_naturality_right_symm g f).symm
end CatLib.FiniteVectorDual
