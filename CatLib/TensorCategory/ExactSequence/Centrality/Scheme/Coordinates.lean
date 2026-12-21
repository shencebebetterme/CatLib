/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:35:55 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Commutative

/-! # Reading the regular coordinates of a matrix coefficient -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace TensorExactSequence
open MatrixCoefficient UnitHom.Small IsSumOfTensorUnits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L : D ⥤ C} (a : L ⊣ F)
local notation "W" => fiber k (i := i) (F := F)
local notation "J" => i ⋙ F
local notation "T" => a.toMonad
local notation "P" => L.obj (𝟙_ D)
local notation "K" => F.obj (P)
local notation "U" => 𝟙_ D

def functional (X : D) : (X ⟶ 𝟙_ D) →ₗ[k] Module.Dual k (space k X) :=
  (coord k X).symm.dualMap.toLinearMap.comp (pairing k X)

theorem functional_coord (X : D) (f : X ⟶ 𝟙_ D) (v : 𝟙_ D ⟶ X) :
    functional k X f (coord k X v) = scalar k (v ≫ f) := by
  change pairing k X f ((coord k X).symm (coord k X v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

def entry (X : B) (f : F.obj (i.obj X) ⟶ 𝟙_ D) (v : 𝟙_ D ⟶ F.obj (i.obj X)) :
    (s.induced k).val := by
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  exact coeff (W) X (functional k _ f) (coord k _ v)

theorem entry_regular (h : F.obj (L.obj (𝟙_ D)) ⟶ 𝟙_ D) :
    let t := (s.kernel _).mpr (s.normal.trivial_left k a)
    let e : i.obj t.choose ≅ L.obj (𝟙_ D) := t.choose_spec.some
    (s.inducedHom k a).symm h =
      s.entry k t.choose (F.map e.hom ≫ h) (a.homEquiv _ _ e.inv) := by
  dsimp only
  conv_rhs => rw [← comp_id h]
  rfl

theorem entry_natural {X Y : B} (g : X ⟶ Y)
    (f : F.obj (i.obj Y) ⟶ 𝟙_ D) (v : 𝟙_ D ⟶ F.obj (i.obj X)) :
    s.entry k X (F.map (i.map g) ≫ f) v = s.entry k Y f (v ≫ F.map (i.map g)) := by
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  have e : ((W).map g).hom.dualMap (functional k _ f) = functional k _ (F.map (i.map g) ≫ f) := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (coord k ((J).obj X)).surjective z
    change functional k _ f ((functor k).map (F.map (i.map g)) (coord k _ x)) = _
    erw [map_coord,functional_coord,functional_coord,assoc]
  dsimp only [entry]
  erw [← e,relation]
  exact congrArg (coeff (W) Y _) (map_coord k (F.map (i.map g)) v)

/-- In the trivial fiber, pull back the row along the adjoint of the column. -/
theorem entry_value (X : B) (f : F.obj (i.obj X) ⟶ 𝟙_ D)
    (v : 𝟙_ D ⟶ F.obj (i.obj X)) :
    s.inducedHom k a (s.entry k X f v) = F.map ((a.homEquiv _ _).symm v) ≫ f := by
  let := s.full
  apply (s.inducedHom k a).symm.injective
  rw [LinearEquiv.symm_apply_apply,entry_regular]
  let t := (s.kernel _).mpr (s.normal.trivial_left k a)
  let e : i.obj t.choose ≅ (P) := t.choose_spec.some
  let g := i.preimage (e.hom ≫ (a.homEquiv _ _).symm v)
  have eq : i.map g = e.hom ≫ (a.homEquiv _ _).symm v := Functor.map_preimage _ _
  have w : a.homEquiv _ _ e.inv ≫ F.map (i.map g) = v := by
    rw [← a.homEquiv_naturality_right,eq,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  exact (congrArg (s.entry k X f) w.symm).trans
    ((s.entry_natural k g f (a.homEquiv _ _ e.inv)).symm.trans (by rw [eq,F.map_comp,assoc]))

end TensorExactSequence
end CatLib