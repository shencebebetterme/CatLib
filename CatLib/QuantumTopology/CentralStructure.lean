/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:09:25 +08:00
-/
module

public import CatLib.QuantumTopology.Centralizer
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Identity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CentralizerBimonad
public import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Quasitriangular
public import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.CentreIso

/-! # Identify the central bimonad with CatLib's centralizer of the identity

Bending the coend legs recovers the given universal family. Thus all
the comparisons reduce to the uniqueness of factorizations, including
the multiplication for which one needs uniqueness in two variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Centralizer
open CategoryTheory MonoidalCategory Category CentralMonad
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (P : HopfDouble.Centralizer (𝟭 C))

abbrev centralStructure := (asCentralCoend P).uniqueStructure.default

theorem bend_eq (X Y : C) :
    bend ((asCentralCoend P).leg X) Y = (P X).part.app Y := by
  unfold bend CategoryTheory.Centralizer.leg
  rw [asCentralCoend_ι, Iso.inv_hom_id_assoc]
  exact Equiv.apply_symm_apply _ _

theorem universal_eq (X Y : C) :
    ((asCentralCoend P).conjCoend X).u Y = (P X).part.app Y := P.bend_eq X Y

theorem central_map {X Y : C} (f : X ⟶ Y) :
    (asCentralCoend P).map f = P.map f := by
  apply P.map_unique
  intro A
  rw [CategoryTheory.Centralizer.map_eq, ← P.universal_eq, ← P.universal_eq]
  exact u_map _ f A

theorem central_unit (X : C) : P.centralStructure.η.app X = P.unit X := by
  rw [CategoryTheory.Centralizer.Structure.η_app, ConjCoend.ι, P.universal_eq]
  change _ = (ρ_ X).inv ≫ (P X).part.app (𝟙_ C) ≫ 𝟙 (𝟙_ C) ▷ (P X).obj ≫ (λ_ _).hom
  erw [id_whiskerRight, id_comp]
  rfl

theorem central_mul (X : C) : P.centralStructure.μ.app X = P.mul X := by
  apply (P (P X).obj).hom_ext
  intro B
  rw [P.mul_spec]
  apply P.tensor_ext X
  intro A
  rw [P.cross, CategoryTheory.Centralizer.Structure.μ_app]
  have h := u_u_mu (asCentralCoend P).conjCoend X A B
  rw [P.universal_eq, P.universal_eq, P.universal_eq] at h
  change _ = (α_ X A B).hom ≫ (P X).part.app (A ⊗ B) ≫
    𝟙 (A ⊗ B) ▷ (P X).obj ≫ (α_ A B (P X).obj).hom
  erw [id_whiskerRight, id_comp]
  exact h

theorem central_delta (X Y : C) :
    P.centralStructure.δ X Y = P.delta (T := Monad.id C) X Y := by
  apply (P (X ⊗ Y)).hom_ext
  intro A
  erw [P.delta_spec (T := Monad.id C)]
  have h := P.centralStructure.u_δ X Y A
  rw [P.bend_eq, P.bend_eq, P.bend_eq] at h
  change _ = (α_ X Y A).hom ≫ X ◁ (P Y).part.app A ≫ (α_ X A (P Y).obj).inv ≫
    (P X).part.app A ▷ (P Y).obj ≫ (α_ A (P X).obj (P Y).obj).hom ≫
      𝟙 A ▷ ((P X).obj ⊗ (P Y).obj)
  rw [id_whiskerRight, comp_id]
  exact h

theorem central_counit :
    P.centralStructure.ε = P.counit (T := Monad.id C) := by
  apply (P (𝟙_ C)).hom_ext
  intro A
  erw [P.counit_spec (T := Monad.id C)]
  have h := P.centralStructure.u_ε A
  rw [P.bend_eq] at h
  change _ = (λ_ A).hom ≫ 𝟙 A ≫ (ρ_ A).inv
  rw [id_comp]
  exact h

end CatLib.HopfDouble.Centralizer
