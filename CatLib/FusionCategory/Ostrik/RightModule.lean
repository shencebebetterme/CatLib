/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A module category is the category of right modules of an algebra of internal endomorphisms.
-/
public import CatLib.TensorCategory.Bimodule.ExactModule
public import CatLib.FusionCategory.Ostrik.Equivalence
public import CatLib.FusionCategory.Ostrik.Representable
public import CatLib.FusionCategory.Ostrik.Separable
public import CatLib.CategoryTheory.Abelian.FiniteModules.VectFunctor
public import CatLib.TensorCategory.ModuleEquivalenceInverse
public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.TensorCategory.Module.MoritaBimodules

@[expose] public section
/-!
# The internal Hom functor to the category of right modules

Let a monoidal category `C` act on a category `M`, with a choice `ih` of internal Homs out of
an object `m`, and let `A = Hom(m, m)` be the algebra of internal endomorphisms. The functor
`n ↦ Hom(m, n)` lands in the category `CatLib.RightModules A` of right `A`-modules, on
which `C` acts by tensoring on the left, and commutes with the actions through the lineator.

* `CatLib.TensorCategory.Ostrik.toRightModule ih : M ⥤ CatLib.RightModules A`: the functor.
* `CatLib.TensorCategory.Ostrik.toRightModuleLeftLinear`: its structure of a module functor.
* `CatLib.TensorCategory.Ostrik.toRightModule_isEquivalence`: the functor is an equivalence for a separable
  `A`, when `m` generates and idempotents split in `M`.
* `CatLib.TensorCategory.Ostrik.toRightModule_additive`, `CatLib.TensorCategory.Ostrik.toRightModule_linear`: it is
  linear when the action is.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

namespace CatLib.TensorCategory.Ostrik

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- Take the internal Hom and forget the canonical left action of the tensor unit. -/
noncomputable def toRightModule : M ⥤ RightModules (endMon ih).X :=
  toRightMod ih ⋙ (RightModules.unitBimodEquivalence (endMon ih)).inverse

/-- The lineator as an isomorphism of right modules, when it is an isomorphism. -/
noncomputable def rightModuleLineator (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C)
    (n : M) : X ⊙ₗ (toRightModule ih).obj n ≅ (toRightModule ih).obj (X ⊙ₗ n) :=
  let e := @asIso _ _ _ _ (tau ih X n) (hiso X n)
  have h : ((α_ X (ih n).obj (ih m).obj).hom ≫ X ◁ ract ih n) ≫ e.hom =
      e.hom ▷ (ih m).obj ≫ ract ih (X ⊙ₗ n) :=
    (Category.assoc _ _ _).trans (tau_ract ih X n).symm
  Monad.Algebra.isoMk e h.symm

/-- The functor to right modules is a module functor when the lineators are isomorphisms. -/
@[instance_reducible]
noncomputable def toRightModuleLeftLinear (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) :
    (toRightModule ih).LeftLinear C :=
  FiniteModules.leftLinearOfLineator (toRightModule ih) (rightModuleLineator ih hiso)
    (fun f n => by
      apply Monad.Algebra.Hom.ext
      simp only [Monad.Algebra.comp_f, RightModules.actionHomLeft_f]
      exact tau_naturality_left ih f n)
    (fun X _ _ g => by
      apply Monad.Algebra.Hom.ext
      simp only [Monad.Algebra.comp_f, RightModules.actionHomRight_f]
      exact tau_naturality_right ih X g)
    (fun X Y n => by
      apply Monad.Algebra.Hom.ext
      simp only [Monad.Algebra.comp_f, RightModules.actionHomRight_f]
      exact tau_associativity ih X Y n)
    (fun n => Monad.Algebra.Hom.ext (tau_unitality ih n))

/-- The functor to right modules is an equivalence when `m` generates, the lineators at `m` are
isomorphisms, the algebra of internal endomorphisms is separable and idempotents split in `M`. -/
theorem toRightModule_isEquivalence [Preadditive C] [MonoidalPreadditive C]
    [IsIdempotentComplete M] (hiso : ∀ X : C, IsIso (tau ih X m))
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n)
    (hsep : IsSeparableAlgebraObject (endMon ih).X) : (toRightModule ih).IsEquivalence := by
  have := toRightMod_isEquivalence ih hiso hgen hsep
  unfold toRightModule
  infer_instance

end Functor

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {M : Type u₂}
  [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
  {m : M} (ih : ∀ n : M, InternalHom C m n)

omit [MonoidalLinear k C] in
include k in
/-- The functor to right modules is additive when the action is bilinear. -/
theorem toRightModule_additive : (toRightModule ih).Additive :=
  haveI := ihom_additive (k := k) ih
  ⟨fun {_ _ f g} => Monad.Algebra.Hom.ext ((ihom ih).map_add (f := f) (g := g))⟩

/-- The functor to right modules is linear when the action is bilinear. -/
theorem toRightModule_linear [(toRightModule ih).Additive] : (toRightModule ih).Linear k :=
  haveI := ihom_additive (k := k) ih
  haveI := ihom_linear (k := k) ih
  ⟨fun {_ _} f r => Monad.Algebra.Hom.ext ((ihom ih).map_smul r f)⟩

end Linear

end CatLib.TensorCategory.Ostrik
