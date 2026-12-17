/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:21:08 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalModules

/-! # Actions on commutative algebra extensions

An action on B fixing A → B descends along the equivalence between
extensions of A and commutative algebras in C_A⁰.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

/-- A group or monoid Q acts on an algebra B by linearly independent
algebra maps in the ambient linear category. -/
def HasIndependentAction (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (B : Mon C) (Q : Type*) [Monoid Q] : Prop :=
  ∃ ρ : Q →* End B, LinearIndependent k (fun q => (ρ q).asHom.hom)

namespace LocalModules
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A] {B : Mon C} [IsCommMonObj B.X]
  (u : A ⟶ B.X) [IsMonHom u] {Q : Type*} [Monoid Q]
  (ρ : Q →* End B) (fixed : ∀ q, u ≫ (ρ q).asHom.hom = u)

/-- An action by algebra maps over A gives an action in local modules. -/
def liftAlgebraAction : Q →* End (fromExtension u).toMon where
  toFun q := .of (fromExtensionMap u u (ρ q).asHom.hom (fixed q)).hom
  map_one' := by
    apply End.ext
    apply Mon.Hom.ext
    apply (forget A).map_injective
    change (forget A).map (fromExtensionMap u u (ρ 1).asHom.hom (fixed 1)).hom.hom =
      (forget A).map (𝟙 (fromExtension u).X)
    rw [CategoryTheory.Functor.map_id,forget_fromExtensionMap,map_one]
    rfl
  map_mul' q r := by
    apply End.ext
    apply Mon.Hom.ext
    apply (forget A).map_injective
    change (forget A).map (fromExtensionMap u u (ρ (q*r)).asHom.hom (fixed (q*r))).hom.hom =
      (forget A).map ((fromExtensionMap u u (ρ r).asHom.hom (fixed r)).hom.hom ≫
        (fromExtensionMap u u (ρ q).asHom.hom (fixed q)).hom.hom)
    rw [Functor.map_comp,forget_fromExtensionMap,forget_fromExtensionMap,
      forget_fromExtensionMap,map_mul]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Forgetting an action on the extension recovers its original arrows. -/
theorem forget_liftAlgebraAction (q : Q) :
    (forget A).map (liftAlgebraAction u ρ fixed q).asHom.hom = (ρ q).asHom.hom :=
  forget_fromExtensionMap u u (ρ q).asHom.hom (fixed q)

include fixed in
/-- Linear independence in End_C(B) implies linear independence in End_{C_A⁰}(B). -/
theorem liftAlgebraAction_independent
    (lin : LinearIndependent k (fun q => (ρ q).asHom.hom)) :
    LinearIndependent k (fun q => (liftAlgebraAction u ρ fixed q).asHom.hom) := by
  apply LinearIndependent.of_comp ((forget A).mapLinearMap k)
  change LinearIndependent k (fun q => (forget A).map (liftAlgebraAction u ρ fixed q).asHom.hom)
  rw [funext (forget_liftAlgebraAction u ρ fixed)]
  exact lin

/-- A linearly independent action fixing a subalgebra A also acts
independently on the corresponding algebra of local A-modules. -/
theorem independentAction_of_extension {D : Mon C} [IsCommMonObj D.X] (f : D ⟶ B)
    (invariant : ∀ q, f ≫ (ρ q).asHom = f)
    (lin : LinearIndependent k (fun q => (ρ q).asHom.hom)) :
    HasIndependentAction k (fromExtension f.hom).toMon Q := by
  have e (q : Q) : f.hom ≫ (ρ q).asHom.hom = f.hom := congrArg Mon.Hom.hom (invariant q)
  exact ⟨liftAlgebraAction f.hom ρ e, liftAlgebraAction_independent k f.hom ρ e lin⟩

end LocalModules
end CatLib
