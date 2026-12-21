/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:19:18 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.CentralFusion

/-! # The modular object for right modules over a braided Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

open Bimonad Augmented RightModules Radford BraidedCategory

structure Data (H : C) [MonObj H] [ComonObj H] extends Bialgebra H where
  S : H ⟶ H
  left : Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H]
  right : Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H]

open scoped HopfObj
def braided [BraidedCategory C] (H : C) [HopfObj H] : Data H where
  s X := β_ X H
  natural f := braiding_naturality_left f H
  tensor X Y := braiding_tensor_left_hom X Y H
  unit := braiding_tensorUnit_left H
  comul X := by
    have h := braiding_naturality_right X Δ[H]
    rw [braiding_tensor_right_hom] at h
    exact h
  counit X := by
    have h := braiding_naturality_right X ε[H]
    rw [braiding_tensorUnit_right] at h
    exact h
  one X := by
    have h := braiding_naturality_right X η[H]
    rw [braiding_tensorUnit_right] at h
    exact h
  mul X := by
    have h := braiding_naturality_right X μ[H]
    rw [braiding_tensor_right_hom] at h
    exact h
  one_comul := Bimon.one_comul H
  mul_comul := BimonObj.mul_comul H
  one_counit := BimonObj.one_counit H
  mul_counit := Bimon.mul_counit H
  S := 𝒮[H]
  left := HopfObj.antipode_left H
  right := HopfObj.antipode_right H

section
variable (k : Type*) [Field k] {V : Type*} [Category* V] [FiniteMultitensorCategory k V]
    {H : V} [MonObj H] [ComonObj H] (r : Data H)

/-- Modules with the diagonal action from the coproduct. -/
@[instance_reducible] def Data.modules : FiniteMultitensorCategory k (RightModules H) :=
  letI := r.bimonad
  finiteAlgebras k (rightModuleMonad H) (r.fusion r.S r.left r.right)

theorem Data.formula :
    letI := r.modules k
    ∃ (I : V) (d : Integral r.augmentation I) (χ : Mon.mk H ⟶ Mon.trivial V),
      IsTensorInvertible I ∧ d.Character χ ∧
        Nonempty (modular k (RightModules H) ≅
          (restrictCharacter _ χ).obj (modular k V ⊗ (Iᘁ : V))) := by
  let := r.bimonad
  exact module_formula k (e := r.augmentation) (r.fusion r.S r.left r.right) rfl

theorem Data.formula_of_character {I : V} (d : Integral r.augmentation I)
    {χ : Mon.mk H ⟶ Mon.trivial V} (h : d.Character χ) :
    letI := r.modules k
    Nonempty (modular k (RightModules H) ≅
      (restrictCharacter _ χ).obj (modular k V ⊗ (Iᘁ : V))) := by
  let := r.bimonad
  exact d.module_formula k (r.fusion r.S r.left r.right) rfl h

end

section
variable (k : Type*) [Field k] {V : Type*} [Category* V] [FiniteMultitensorCategory k V]
    [BraidedCategory V] (H : V) [HopfObj H]

/-- The diagonal action in (5.1). -/
theorem diagonal (M N : RightModules H) :
    letI := (braided H).modules k
    (M ⊗ N).a = (M.A ⊗ N.A) ◁ Δ[H] ≫
      tensorμ M.A N.A H H ≫ (M.a ⊗ₘ N.a) := (assoc _ _ _)

/-- Theorem 5.2, with the character acting on the rightmost factor. -/
theorem braided_formula :
    letI := (braided H).modules k
    ∃ (I : V) (d : Integral (braided H).augmentation I) (χ : Mon.mk H ⟶ Mon.trivial V),
      IsTensorInvertible I ∧ d.Character χ ∧
        Nonempty (modular k (RightModules H) ≅
          (restrictCharacter _ χ).obj ((Iᘁ : V) ⊗ modular k V)) := by
  obtain ⟨I,d,χ,h,w,⟨j⟩⟩ := (braided H).formula k
  exact ⟨I,d,χ,h,w,⟨j ≪≫ (restrictCharacter _ χ).mapIso (β_ _ _)⟩⟩

end
end CatLib.CentralHopf
