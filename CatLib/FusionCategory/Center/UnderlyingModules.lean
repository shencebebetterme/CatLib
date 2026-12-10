module

public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.FusionCategory.FiniteDual
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.ModuleComponent
public import CatLib.TensorCategory.Module.RegularAlgebraModule

/-! # Underlying module categories of separable central algebras

For a separable algebra `L` in `Z(C)`, the image `U(L)` is separable in
`C`. Thus `C_{U(L)}` is a finite semisimple exact `C`-module category.
This applies to the Lagrangian algebra transported across a braided
equivalence of centers. See EGNO, *Tensor Categories*, §8.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

namespace FusionCenter
/-- Modules over the underlying algebra of a separable central algebra
form an exact module category `C_{U(L)}` under left tensoring. -/
theorem exactAction_underlyingAlgebra (L : Mon (Center C)) (h : IsSeparableAlgebraObject L.X) :
    IsExactModuleAction C (RightModules ((Center.forget C).mapMon.obj L).X) :=
  RightModules.exactAction_of_separable k _ (h.map (Center.forget C) L.X)

variable [IsAlgClosed k] [CharZero k] {B : Type*} [Category* B] [FusionCategory k B]
  (E : LinearBraidedEquivalence k (Center B) (Center C))
local notation "A" => Functor.obj (Functor.mapMon (Center.forget C)) (transportedAlgebra E)

/-- For `L = E(I_B(𝟙))`, its underlying algebra in `C` is separable. -/
theorem transportedUnderlying_separable : IsSeparableAlgebraObject (A).X := by
  let := FusionCategory.center k C
  exact (transportedAlgebra_lagrangian E).1.1.2.map (Center.forget C) _

/-- The category `C_{U E(I_B(𝟙))}` is a finite semisimple exact `C`-module category. -/
theorem transportedUnderlying_modules : FiniteAbelianCategory k (RightModules (A).X) ∧
    (∀ m : RightModules (A).X, IsFiniteSemisimple m) ∧ IsExactModuleAction C (RightModules (A).X) :=
  ⟨RightModules.finiteAbelian k (A), RightModules.semisimple_of_fusion k (transportedUnderlying_separable k E),
   RightModules.exactAction_of_separable k _ (transportedUnderlying_separable k E)⟩

/-- For `L = E(I_B(𝟙))`, the nonzero regular module of `U(L)` has a simple
constituent. Its action orbit specifies an indecomposable component of `C_{U(L)}`. -/
theorem transportedUnderlying_nonempty_simples : Nonempty (SimpleClass (RightModules (A).X)) := by
  let := FusionCategory.center k C
  let L := (transportedAlgebra E).X
  have dim : Module.finrank k (𝟙_ (Center C) ⟶ L) = 1 := (transportedAlgebra_lagrangian E).1.2
  obtain ⟨f, nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank k (𝟙_ (Center C) ⟶ L) by omega)
  let m := RightModules.regular (A).X
  apply ((transportedUnderlying_modules k E).2.1 m).nonempty_simpleClass
  intro z
  have i : 𝟙 L.1 = 0 := congrArg (fun t : m ⟶ m => t.f) (z.eq_of_src (𝟙 m) 0)
  apply nz
  apply Center.ext
  change f.f = 0
  simpa using congrArg (fun t : L.1 ⟶ L.1 => f.f ≫ t) i
end FusionCenter
end CatLib
