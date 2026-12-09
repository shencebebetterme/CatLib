module

public import CatLib.FusionCategory.Center.CanonicalLagrangian
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Classification

/-! # Transporting the canonical Lagrangian algebra across a center equivalence

For a linear braided equivalence `E : Z(B) ≃ Z(C)`, the algebra
`L = E(I_B(𝟙))` in `Z(C)` is Lagrangian in characteristic zero.
Its right modules recover the linear category `B` via `V ↦ E(I_B(V))`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FusionCategory k B] [FusionCategory k C]
attribute [local instance] FusionCenter.centerRigid

namespace FusionCenter
variable (E : LinearBraidedEquivalence k (Center B) (Center C))

/-- Under `E`, the canonical center algebra acquires carrier `E(I_B(𝟙))`
and multiplication given by its tensorator followed by `E(μ)`. -/
abbrev transportedAlgebra : Mon (Center C) := E.equiv.functor.mapMon.obj (canonicalAlgebra k B)

/-- The equivalence `B ≌ Z(C)_{E(I_B(𝟙))}` takes `V` to `E(I_B(V))` with the transported action. -/
def transportedAlgebraModules : B ≌ RightModules (transportedAlgebra E).X :=
  (canonicalAlgebraModules k B).toFunctor.asEquivalence.trans
    (RightModules.mapAlgebra E.equiv.functor (canonicalAlgebra k B).X).asEquivalence

instance : (canonicalAlgebraModules k B).toFunctor.Linear k := by
  let (m : B) : (actionRight (Center B) m).Linear k := {
    map_smul f r := by
      change (r • f.f) ▷ m = r • f.f ▷ m
      rw [MonoidalLinear.smul_whiskerRight] }
  exact ModuleFunctor.linearOfAction k (canonicalAlgebraModules k B).toModuleFunctor

instance transportedAlgebraModules_linear : (transportedAlgebraModules E).functor.Linear k :=
  inferInstanceAs (((canonicalAlgebraModules k B).toFunctor ⋙
    RightModules.mapAlgebra E.equiv.functor (canonicalAlgebra k B).X).Linear k)

/-- A braided equivalence of centers carries the canonical Lagrangian algebra
of `Z(B)` to a Lagrangian algebra in `Z(C)`. -/
theorem transportedAlgebra_lagrangian [CharZero k] :
    letI := FusionCategory.center k C; IsLagrangianAlgebra k (transportedAlgebra E).X := by
  let := FusionCategory.center k B
  let := FusionCategory.center k C
  exact (canonicalAlgebra_lagrangian k B).map E.equiv
end FusionCenter

/-- Equivalent centers give a Lagrangian algebra `A ∈ Z(C)` and
a linear equivalence `B ≃ Z(C)_A`. -/
theorem HaveEquivalentCenters.exists_lagrangian_modules [CharZero k] (h : HaveEquivalentCenters k B C) :
    letI := FusionCategory.center k C
    ∃ A : Mon (Center C), IsLagrangianAlgebra k A.X ∧ ∃ e : B ≌ RightModules A.X, e.functor.Linear k := by
  let := FusionCategory.center k C
  obtain ⟨e, ⟨br⟩, lin⟩ := h
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.functor.Linear k := {
    map_smul {X Y} f r := by
      apply Center.ext
      have w := lin X Y r f 0 (r • f) (show r • f.f = r • f.f + 0 from (add_zero _).symm)
      rw [e.functor.map_zero] at w
      change (e.functor.map (r • f)).f = r • (e.functor.map f).f + 0 at w
      exact w.trans (add_zero _) }
  let E : LinearBraidedEquivalence k (Center B) (Center C) := ⟨e⟩
  exact ⟨FusionCenter.transportedAlgebra E, FusionCenter.transportedAlgebra_lagrangian E,
    FusionCenter.transportedAlgebraModules E, FusionCenter.transportedAlgebraModules_linear E⟩
end CatLib
