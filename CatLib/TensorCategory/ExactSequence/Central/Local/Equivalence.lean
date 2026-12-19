/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:16:24 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Inverse

/-! # Schauenburg’s equivalence for the balanced algebra tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {M : C} [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
local notation "T" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
variable [Canonical M]
local notation "L" => liftAlgebra M
set_option backward.isDefEq.respectTransparency false

section
variable {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
  (h : F.FullyFaithful) (G : E → D) (e : ∀ X, F.obj (G X) ≅ X)

def chosenInverse : E ⥤ D where
  obj := G
  map {X Y} f := h.preimage ((e X).hom ≫ f ≫ (e Y).inv)
  map_id X := h.map_injective (by simp)
  map_comp f g := h.map_injective (by simp)

def chosenEquivalence : D ≌ E where
  functor := F
  inverse := chosenInverse F h G e
  unitIso := NatIso.ofComponents (fun X => (h.preimageIso (e (F.obj X))).symm)
    (fun f => h.map_injective (by simp [chosenInverse,Functor.FullyFaithful.preimageIso]))
  counitIso := NatIso.ofComponents e (by simp [chosenInverse])
  functor_unitIso_comp X := by simp [Functor.FullyFaithful.preimageIso]

end

variable (A : LocalModules (liftAlgebra M))

def recoverLocal : (comparison M).obj (upstairs A) ≅ A :=
  ObjectProperty.isoMk _ (Monad.Algebra.isoMk (recoverCenter A) (by
    apply Center.ext
    change (𝟙 A.obj.A.1 ▷ M) ≫ A.obj.a.f = A.obj.a.f ≫ 𝟙 _
    rw [id_whiskerRight,id_comp,comp_id]))

variable (M)

/-- The comparison is an equivalence, with inverse defined by balanced descent. -/
def equivalence : Center (RightModules M) ≌ LocalModules (liftAlgebra M) :=
  chosenEquivalence (comparison M) fullyFaithful upstairs recoverLocal

theorem inverse_crossing (A : LocalModules (liftAlgebra M)) (B : RightModules M) :
    q (underlying A) B ≫ ((((equivalence M).inverse.obj A).2.β B).hom).f =
      (A.obj.A.2.β B.A).hom ≫ q B (underlying A) := descend_eq A B

theorem unit_carrier (Z : Center (RightModules M)) :
    ((equivalence M).unit.app Z).f.f = 𝟙 Z.1.A := by
  change (recoverCenter (localObj Z)).inv.f = _
  rw [recoverCenter,Center.isoMk_inv_f]
  exact IsIso.inv_id

end CatLib.CentralLocal
