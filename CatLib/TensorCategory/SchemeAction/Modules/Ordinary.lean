/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:22:21 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Linear
public import CatLib.TensorCategory.SchemeAction.Modules.Algebras
public import CatLib.HopfAlgebra.FiniteModuleRep.TransposeInverse

/-! # The equivariance diagrams in ordinary finite module coordinates -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category.{u} D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

open MonoidalLeftAction
open scoped MonoidalLeftAction
variable [FiniteAbelianCategory k D]

abbrev shift (V : FiniteModuleRep k H) (X : D) : D :=
  letI := s.onModules
  V ⊙ₗ X

abbrev shiftMap (V : FiniteModuleRep k H) (i : X ⟶ Y) : s.shift V X ⟶ s.shift V Y :=
  letI := s.onModules
  V ⊴ₗ i

abbrev shiftParam (f : V ⟶ W) (X : D) : s.shift V X ⟶ s.shift W X :=
  letI := s.onModules
  f ⊵ₗ X

abbrev shiftUnit (X : D) : s.shift (𝟙_ _) X ≅ X :=
  letI := s.onModules
  λₗ[FiniteModuleRep k H] X

abbrev shiftAssoc (V W : FiniteModuleRep k H) (X : D) :
    s.shift (V ⊗ W) X ≅ s.shift V (s.shift W X) :=
  letI := s.onModules
  αₗ V W X

abbrev evaluate (V : FiniteModuleRep k H) (X : D) :
    Module.Dual k V.V →ₗ[k] (s.shift V X ⟶ T.obj X) :=
  letI := s.comm
  s.ev (covectors V) X

@[reassoc] theorem shift_param (f : V ⟶ W) (p : Module.Dual k W.V) :
    s.shiftParam f X ≫ s.evaluate W X p = s.evaluate V X (p.comp f.hom.hom) := by
  let := s.comm
  change s.map (transpose f) (𝟙 X) ≫ s.ev (covectors W) X p = _
  rw [s.map_eval,T.map_id,comp_id]
  rfl

@[reassoc] theorem shift_map (g : X ⟶ Y) (p : Module.Dual k V.V) :
    s.shiftMap V g ≫ s.evaluate V Y p = s.evaluate V X p ≫ T.map g := by
  let := s.comm
  exact s.map_eval (𝟙 (covectors V)) g p

theorem shift_unit (X : D) :
    (s.shiftUnit X).hom =
      letI := s.comm
      s.map (covectorUnit k H).hom (𝟙 X) ≫ (s.unitor X).hom := by
  let := s.comm
  change s.map (η (transposition k H).inverse).unop (𝟙 X) ≫ (s.unitor X).hom = _
  rw [transposition_unit]
  rfl

theorem shift_assoc (V W : FiniteModuleRep k H) (X : D) :
    (s.shiftAssoc V W X).hom =
      letI := s.comm
      s.map (covectorTensor V W).hom (𝟙 X) ≫
        (s.distributor (covectors V) (covectors W) X).hom := by
  let := s.comm
  change s.map (δ (transposition k H).inverse V W).unop (𝟙 X) ≫
    (s.distributor (covectors V) (covectors W) X).hom = _
  rw [transposition_tensor]
  rfl

end Family
end SchemeAction
end CatLib