/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:48:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraStabilizer
public import CatLib.TensorCategory.Module.FiniteFunctorCategory
public import CatLib.TensorCategory.Module.BimoduleComposition

/-! # Full faithfulness of the stabilizer comparison for bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor.Stabilizer
open CategoryTheory MonObj MonoidalCategory MonoidalLeftAction Category
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped Classical MonoidalLeftAction
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type*} [Category.{u} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Group H] {A : Mon C}
local notation "M" => RightModules A.X
local notation "Reg" => Bimodule.right (Bimod.regular A)
local notation "R" => RightExactModuleFunctor C (RightModules A.X) (RightModules A.X) k
variable [LocallyFinite k (RightModules A.X)] [Simple (Bimodule.right (Bimod.regular A))]
  (s : Stabilizer (C := C) H (Bimodule.right (Bimod.regular A)))
  (j : ∀ a, s.L a ⟶ A.X) (e : ∀ a, (s.e a).hom = j a ⊵ₗ Bimodule.right (Bimod.regular A) ≫ γ[A.X,Bimodule.right (Bimod.regular A)])
  [Fintype H] (p : ∀ a, A.X ⟶ s.L a) (total : ∑ a, p a ≫ j a = 𝟙 A.X)

include e total in
theorem surjective {F G : R} (h : Semisimple.Copies Reg (F.obj.toFunctor.obj Reg)) :
    Function.Surjective ((s.functor k).map (X := F) (Y := G)) := by
  intro t
  obtain ⟨u,hu,comm⟩ := s.intertwiner k h t
  let E := (RightExactModuleFunctor.evaluate k A A).functor
  let v : E.obj F ⟶ E.obj G := ⟨u,(s.commutes j e p total comm).symm⟩
  refine ⟨E.preimage v,?_⟩
  have eq : (E.preimage v).hom.hom.app Reg = u :=
    congrArg Monad.Algebra.Hom.f (E.map_preimage v)
  apply Action.hom_ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change f ≫ (E.preimage v).hom.hom.app Reg = _
  rw [eq]
  exact hu f

omit [Fintype H] [IsAlgClosed k] [Simple (Bimodule.right (Bimod.regular A))] in
theorem injective {F G : R} (h : Semisimple.Copies Reg (F.obj.toFunctor.obj Reg)) :
    Function.Injective ((s.functor k).map (X := F) (Y := G)) := by
  intro u v eq
  apply (RightExactModuleFunctor.evaluate k A A).functor.map_injective
  apply Monad.Algebra.Hom.ext
  apply h.ext
  intro f
  exact LinearMap.congr_fun (congrArg (fun t => t.hom.hom.hom) eq) f


include e total in
theorem full_faithful {D : Type*} [Category* D] (J : D ⥤ R) [J.Full] [J.Faithful]
    (h : ∀ P, Semisimple.Copies Reg ((J.obj P).obj.toFunctor.obj Reg)) :
    (J ⋙ s.functor k).Full ∧ (J ⋙ s.functor k).Faithful := by
  constructor
  · exact ⟨fun {P Q} => (s.surjective k j e p total (G := J.obj Q) (h P)).comp J.map_surjective⟩
  · exact ⟨fun {P Q} => (s.injective k (G := J.obj Q) (h P)).comp J.map_injective⟩

end CatLib.ModuleFunctor.Stabilizer
