/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:52:10 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.UnitPairing
public import CatLib.TensorCategory.Center.RelativeDimensionAbelian
public import CatLib.TensorCategory.Center.RelativeRigid

/-! # Trivial objects in the relative center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace IsSumOfTensorUnits
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]

omit [MonoidalCategory D] in
theorem matrix {X Y : C} (x : IsSumOfTensorUnits X) (y : IsSumOfTensorUnits Y)
    (s : Function.Surjective (F.map (X := 𝟙_ C) (Y := 𝟙_ C))) :
    Function.Surjective (F.map (X := X) (Y := Y)) := by
  classical
  obtain ⟨m,⟨i⟩⟩ := x
  obtain ⟨n,⟨j⟩⟩ := y
  intro f
  let V := fun _ : Fin m => 𝟙_ C
  let W := fun _ : Fin n => 𝟙_ C
  choose a ha using fun p q => s (F.map (biproduct.ι V p ≫ i.inv) ≫ f ≫
    F.map (j.hom ≫ biproduct.π W q))
  refine ⟨i.hom ≫ biproduct.desc (fun p => biproduct.lift (a p)) ≫ j.inv, ?_⟩
  apply (cancel_epi ((F.mapBiproduct V).inv ≫ F.map i.inv)).mp
  apply (cancel_mono (F.map j.hom ≫ (F.mapBiproduct W).hom)).mp
  apply biproduct.hom_ext'
  intro p
  apply biproduct.hom_ext
  intro q
  simp only [assoc,Functor.mapBiproduct_hom, Functor.mapBiproduct_inv]
  erw [biproduct.lift_π]
  simp only [assoc,
    ← F.map_comp, ← F.map_comp_assoc, i.inv_hom_id_assoc, j.inv_hom_id_assoc,
    biproduct.ι_desc_assoc]
  erw [biproduct.lift_π, ha]

theorem isIso_of_vectors {X Y : C} (x : IsSumOfTensorUnits X) (y : IsSumOfTensorUnits Y)
    (f : X ⟶ Y) (h : Function.Bijective (fun v : 𝟙_ C ⟶ X => v ≫ f)) : IsIso f := by
  obtain ⟨g,e⟩ := y.factor f h.surjective (𝟙 Y)
  exact ⟨g,x.ext fun p => h.injective (by simp [e]),e⟩

end IsSumOfTensorUnits

namespace RelativeCenter
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [TensorCategory k D] {F : C ⥤ D} [F.Monoidal]

@[instance_reducible] def tensor [RigidCategory C] : TensorCategory k (RelativeCenter F) := by
  let : IsMultitensorCategory k (RelativeCenter F) := { }
  let : IsTensorCategory k (RelativeCenter F) := {
    unit_scalars := scalarEnd k _ (IsTensorCategory.unit_scalars (k := k) (C := D)) }
  exact { }

include k in
theorem full_trivial {P Q : RelativeCenter F} (p : IsSumOfTensorUnits P)
    (q : IsSumOfTensorUnits Q) : Function.Surjective ((forget F).map (X := P) (Y := Q)) := by
  apply p.matrix _ q
  intro f
  obtain ⟨r,hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := D)).surjective (End.of f)
  refine ⟨r • 𝟙 _,?_⟩
  rw [Functor.map_smul,(forget F).map_id]
  exact congrArg End.asHom hr

theorem trivial_iff {P : RelativeCenter F} (h : IsSumOfTensorUnits P.1) :
    IsSumOfTensorUnits P ↔
      Function.Surjective ((forget F).map (X := P) (Y := 𝟙_ (RelativeCenter F))) := by
  refine ⟨fun p => full_trivial k p IsSumOfTensorUnits.unit, fun s => ?_⟩
  obtain ⟨n,⟨i⟩⟩ := h
  let V := fun _ : Fin n => 𝟙_ (RelativeCenter F)
  let j : (forget F).obj P ≅ (⨁ fun t => (forget F).obj (V t)) := i
  choose a ha using fun t => s (j.hom ≫ biproduct.π _ t)
  let f : P ⟶ ⨁ V := biproduct.lift a
  have eq : (forget F).map f ≫ ((forget F).mapBiproduct V).hom = j.hom := by
    apply biproduct.hom_ext
    intro t
    unfold f
    rw [assoc,Functor.mapBiproduct_hom]
    erw [biproduct.lift_π,← Functor.map_comp,biproduct.lift_π,ha]
    rfl
  have : IsIso ((forget F).map f) := by
    rw [(Iso.eq_comp_inv _).mpr eq]
    infer_instance
  let := isIso_of_reflects_iso f (forget F)
  exact ⟨n,⟨asIso f⟩⟩

end RelativeCenter
end CatLib
