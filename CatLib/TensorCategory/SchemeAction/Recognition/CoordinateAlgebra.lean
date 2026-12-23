/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:49:00 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Functions
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coproduct
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Multiplication

/-! # The action identifies its functions with the algebra of the kernel coend -/

@[expose] public section
noncomputable section
namespace CatLib.SchemeAction.Recognition
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct Bimonad
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra Abelian.hasFiniteBiproducts
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)
set_option quotPrecheck false
namespace Tests
variable (d : Tests k H D) (r : Lift k H F) [r.comparison.IsEquivalence] (a : L ⊣ F)
    {B : Type (u+1)} [Category.{u} B] [FiniteTensorCategory k B]
    {i : B ⥤ C} [i.Monoidal] [i.Additive] [IsTensorFunctor k i] (s : TensorExactSequence i F)
local notation "U" => a.toMonad
local notation "I" => (s.induced k).val
local notation "e" => (r.free a).app (𝟙_ D)

/-- Transport regular coordinates along the free-object comparison. -/
def read : H ≃ₗ[k] ((U).obj (𝟙_ D) ⟶ 𝟙_ D) where
  toFun h := inv (e) ≫ d.functions h
  invFun f := d.functions.symm ((e) ≫ f)
  left_inv h := by dsimp only; rw [IsIso.hom_inv_id_assoc,LinearEquiv.symm_apply_apply]
  right_inv f := by dsimp only; rw [LinearEquiv.apply_symm_apply,IsIso.inv_hom_id_assoc]
  map_add' x y := by rw [map_add,Preadditive.comp_add]
  map_smul' t x := by rw [map_smul,Linear.comp_smul]; rfl

omit [FiniteTensorCategory k C] [F.Monoidal] [F.Additive] [IsTensorFunctor k F] in
@[reassoc] theorem free_read (h : H) :
    (e) ≫ d.read r a h = d.functions h := IsIso.hom_inv_id_assoc _ _

def identify : H ≃ₗ[k] (I) :=
  (d.read r a).trans (s.inducedHom k a).symm

@[simp] theorem induced_identify (h : H) :
    s.inducedHom k a (d.identify r a s h) = d.read r a h :=
  LinearEquiv.apply_symm_apply _ _

variable (p : Preserves r d)
include p

theorem identify_one : d.identify r a s 1 = 1 := by
  let := a.leftAdjointOplaxMonoidal
  apply (s.inducedHom k a).injective
  apply (cancel_epi (e)).mp
  rw [induced_identify,s.induced_one,free_read,functions_one,p.free_unit a]

theorem identify_mul (x y : H) : d.identify r a s (x * y) =
    d.identify r a s x * d.identify r a s y := by
  let := a.leftAdjointOplaxMonoidal
  have w := (d.functions_apply x).symm.trans (d.free_read r a x).symm
  have t := (d.operators (asIso (r.free a)) (p.free_unit a) (p.free_pair a)
    (d.read r a x) (𝟙_ D) x w).1
  change (e) ≫ left (U).toFunctor (d.read r a x) (𝟙_ D) =
    point (k := k) x ⊵ₗ 𝟙_ D ≫ (e) at t
  apply (s.inducedHom k a).injective
  apply (cancel_epi (e)).mp
  rw [induced_identify,free_read,s.induced_mul,induced_identify,induced_identify,
    ← functions_mul,← d.free_read r a y,← assoc,← t,assoc,left,Bimonad.Induced.l,
    assoc,assoc,assoc,← leftUnitor_naturality]
  simp only [MonoidalCategory.tensorHom_def,assoc]

end Tests
end CatLib.SchemeAction.Recognition
