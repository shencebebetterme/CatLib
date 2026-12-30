/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:21:40 +08:00
-/
module

public import CatLib.Models.IzumiXu.Center.Braiding
public import CatLib.TensorCategory.SimpleFamily

/-! # The pointed part of the Izumi–Xu center -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Double
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096

variable (s : Branch) (σ : ℂ ≃+* ℂ)
local notation "C" => Galois.Space s σ
local notation "Z" => Center C
local notation "L" => Galois.labels s σ

theorem diagonal : FusionTable.DiagonalSupport (rule s) := by
  intro i
  exact ⟨3,by cases s <;> fin_cases i <;> decide⟩

theorem central_injective {g h : Fin 3} (e : central s σ g ≅ central s σ h) : g = h := by
  have he : (L g.castSucc) = L h.castSucc :=
    SimpleClass.eq_of_nonempty_rep_iso ⟨forgetIso s σ g ≪≫
      (Center.forget C).mapIso e ≪≫ (forgetIso s σ h).symm⟩
  exact Fin.castSucc_injective _ ((L).injective he)

theorem central_zero : Nonempty (central s σ 0 ≅ 𝟙_ (Z)) := by
  let := SimpleClass.fintype ℂ C
  exact (diagonal s).unit_lift (Galois.table s σ) _ (Iso.refl _)

/-- Forgetting the half-braiding identifies all invertibles with their
underlying group labels. -/
theorem exhaust (X : Z) (h : IsTensorInvertible X) :
    ∃! g : Fin 3, Nonempty (X ≅ central s σ g) := by
  let := SimpleClass.fintype ℂ C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have i := (FusionCenter.invertible_iff _).mp h
  let := i.simple
  obtain ⟨g,hg⟩ := (base_invertible s σ (SimpleClass.of X.1)).mp
    (i.of_iso (SimpleClass.repOfIso _).symm)
  have iso : X.1 ≅ (central s σ g).1 :=
    (SimpleClass.repOfIso _).symm ≪≫ eqToIso (congrArg SimpleClass.rep hg) ≪≫ forgetIso s σ g
  obtain ⟨E⟩ := FusionCenter.reflect_invertible_iso
    ((diagonal s).forgetUnits_injective (Galois.table s σ)) h (invertible s σ g) iso
  refine ⟨g,⟨E⟩,?_⟩
  rintro a ⟨f⟩
  exact central_injective s σ (f.symm ≪≫ E)

theorem self_nontrivial (X : Z) (h : IsTensorInvertible X)
    (nonunit : ¬ Nonempty (X ≅ 𝟙_ (Z))) : (β_ X X).hom = σ omega • 𝟙 _ := by
  obtain ⟨g,⟨e⟩,_⟩ := exhaust s σ X h
  apply TensorCategory.braiding_self_eq_smul_of_iso e.symm
  rw [self]
  have t : g ≠ 0 := by
    rintro rfl
    exact nonunit ⟨e ≪≫ (central_zero s σ).some⟩
  have a : g.val * g.val % 3 = 1 := by fin_cases g <;> first | decide | contradiction
  rw [← Diagonal.pow_mod,a,pow_one]

def pointedLabels [Fintype (SimpleClass (Z))] : Fin 3 ≃ (invertibles ℂ (Z)).Label := by
  let f : Fin 3 → (invertibles ℂ (Z)).Label :=
    fun g => ⟨SimpleClass.of (central s σ g),
      (invertible s σ g).of_iso (SimpleClass.repOfIso _).symm⟩
  refine Equiv.ofBijective f ⟨fun i j h => ?_,?_⟩
  · exact central_injective s σ (SimpleClass.of_eq_iff.mp (congrArg Subtype.val h)).some
  intro i
  obtain ⟨a,⟨e⟩,_⟩ := exhaust s σ i.val.rep i.property
  exact ⟨a,Subtype.ext ((SimpleClass.of_eq_iff.mpr ⟨e.symm⟩).trans i.val.of_rep)⟩

end CatLib.IzumiXu.Double
