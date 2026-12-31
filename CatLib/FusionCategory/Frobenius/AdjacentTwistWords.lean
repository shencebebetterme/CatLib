/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:44:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfiniteAlgebra
public import CatLib.FusionCategory.Frobenius.BraidSpectrum

/-! # Words in the adjacent double crossings on a triple -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

omit [BraidedCategory C] in
theorem finite_end (X : C) : FiniteDimensional ℂ (End X) :=
  FiniteDimensional.of_injective (End.linearEquiv (X := X) (R := ℂ)).toLinearMap
    End.linearEquiv.injective

attribute [local instance] finite_end

omit [BraidedCategory C] in
theorem free_intertwines (s : FreeGroup (Fin 2) →* End X) (t : FreeGroup (Fin 2) →* End Y)
    (i : X ⟶ Y)
    (a : (s (FreeGroup.of 0)).asHom ≫ i = i ≫ (t (FreeGroup.of 0)).asHom)
    (b : (s (FreeGroup.of 1)).asHom ≫ i = i ≫ (t (FreeGroup.of 1)).asHom)
    (g : FreeGroup (Fin 2)) : (s g).asHom ≫ i = i ≫ (t g).asHom := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of j => fin_cases j; exacts [a,b]
  | mul g h e d =>
    rw [map_mul,map_mul,End.mul_asHom,End.mul_asHom,Category.assoc,e,← Category.assoc,d,
      Category.assoc]
  | inv_of j e =>
    let g : FreeGroup (Fin 2) := FreeGroup.of j
    have h := congrArg (fun z => (s g⁻¹).asHom ≫ z ≫ (t g⁻¹).asHom) e
    change (s g⁻¹).asHom ≫ ((s g).asHom ≫ i) ≫ (t g⁻¹).asHom =
      (s g⁻¹).asHom ≫ (i ≫ (t g).asHom) ≫ (t g⁻¹).asHom at h
    rw [Category.assoc,Category.assoc,← Category.assoc,← End.mul_asHom,← map_mul,
      mul_inv_cancel,map_one,End.one_asHom,Category.id_comp,← End.mul_asHom,← map_mul,
      inv_mul_cancel,map_one,End.one_asHom,Category.comp_id] at h
    exact h.symm

omit [BraidedCategory C] in
theorem profinite_intertwines {s : FreePair →* End X} {t : FreePair →* End Y}
    (cs : PlaceContinuous κ.toRingHom s) (ct : PlaceContinuous κ.toRingHom t)
    (i : X ⟶ Y)
    (a : (s first).asHom ≫ i = i ≫ (t first).asHom)
    (b : (s second).asHom ≫ i = i ≫ (t second).asHom)
    (g : FreePair) : (s g).asHom ≫ i = i ≫ (t g).asHom :=
  ((cs.map End.linearEquiv.toLinearMap).map (Linear.rightComp ℂ X i)).dense_ext
    ((ct.map End.linearEquiv.toLinearMap).map (Linear.leftComp ℂ Y i)) (incl_dense _)
    (free_intertwines (s.comp (incl _)) (t.comp (incl _)) i a b) g

def turn (A B : C) := β_ A B ≪≫ β_ B A

def fst (A B D : C) : Aut ((A ⊗ B) ⊗ D) :=
  Aut.of (whiskerRightIso (turn A B) D)

def snd (A B D : C) : Aut ((A ⊗ B) ⊗ D) :=
  Aut.of (α_ A B D ≪≫ whiskerLeftIso A (turn B D) ≪≫ (α_ A B D).symm)

def letters (A B D : C) : FreeGroup (Fin 2) →* End ((A ⊗ B) ⊗ D) :=
  Aut.toEnd.comp (pairHom (fst A B D) (snd A B D))

theorem letter_zero (A B D : C) :
    (letters A B D (FreeGroup.of 0)).asHom = (turn A B).hom ▷ D := by
  rw [letters,MonoidHom.comp_apply,pairHom_first]
  rfl

theorem letter_one (A B D : C) :
    (letters A B D (FreeGroup.of 1)).asHom =
      (α_ A B D).hom ≫ A ◁ (turn B D).hom ≫ (α_ A B D).inv := by
  rw [letters,MonoidHom.comp_apply,pairHom_second]
  rfl

@[reassoc]
theorem natural_turn (a : A ⟶ X) (b : B ⟶ Y) :
    (turn A B).hom ≫ (a ⊗ₘ b) = (a ⊗ₘ b) ≫ (turn X Y).hom := by
  simp only [turn,Iso.trans_hom,Category.assoc,braiding_naturality,braiding_naturality_assoc]

theorem natural_letters (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ Z) (g : FreeGroup (Fin 2)) :
    (letters A B D g).asHom ≫ ((a ⊗ₘ b) ⊗ₘ d) =
      ((a ⊗ₘ b) ⊗ₘ d) ≫ (letters X Y Z g).asHom := by
  apply free_intertwines
  · rw [letter_zero,letter_zero,whiskerRight_comp_tensorHom,tensorHom_comp_whiskerRight,natural_turn]
  rw [letter_one,letter_one,Category.assoc,Category.assoc,← associator_inv_naturality,
    whiskerLeft_comp_tensorHom_assoc,associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc,natural_turn]

end Cable


end CatLib.Frobenius.Growth
