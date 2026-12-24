/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:59:14 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.CoordinateAlgebra
public import CatLib.TensorCategory.Condensation.SchurProduct
public import CatLib.FusionCategory.Grothendieck.FusionRules

/-! # Orthogonal coordinates and the nonvanishing question

On two copies of the unit, the coordinate projections are nonzero and
positive with zero convolution, even for a normalized Q-system.
Compare Liu–Palcoux–Wu, Theorem 7.1, if `> 0` means nonzero positive.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonoidalPreadditive CStarCategory Limits
open UnitaryMonoidalCategory QuantumSchur MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem dagger_frobenius_of_left {C : Type*} [Category* C] [DaggerCategory C]
    [MonoidalCategory C] [UnitaryMonoidalCategory C] {A : C} [MonObj A]
    (h : μ[A] ≫ dagger μ[A] = A ◁ dagger μ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    IsBimoduleComultiplication (dagger μ[A]) := by
  refine ⟨h,?_⟩
  simpa only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    show dagger (α_ A A A).inv = (α_ A A A).hom from (associator_unitary A A A).symm,
    DaggerCategory.dagger_dagger,assoc] using congrArg dagger h

namespace CoordinateAlgebra
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    {J : Type*} [Fintype J] {A : C} (r : Resolution (fun _ : J => 𝟙_ C) A)
local notation "u" => λ_ (𝟙_ C)

def coord (i : J) : A ⟶ A := r.proj i ≫ r.incl i

theorem coord_idem (i : J) : coord r i ≫ coord r i = coord r i := by
  rw [coord,assoc,← assoc (r.incl i),r.self,id_comp]

theorem coord_ne_zero [Simple (𝟙_ C)] (i : J) : coord r i ≠ 0 := by
  intro h
  have t := congrArg (fun f => r.incl i ≫ f ≫ r.proj i) h
  simp only [coord,assoc,r.self,comp_id,zero_comp,comp_zero] at t
  exact id_nonzero _ t

variable [Linear ℂ C] [CStarCategory C] (sa : ∀ i, dagger (r.proj i) = r.incl i)
include sa

theorem coord_positive (i : J) : Positive (coord r i) :=
  by simpa only [sa,coord] using positive_square (r.proj i)

variable [UnitaryMonoidalCategory C]

@[reassoc]
theorem comul_incl (i : J) :
    r.incl i ≫ dagger (mul r) = (u).inv ≫ (r.incl i ⊗ₘ r.incl i) := by
  simpa only [DaggerCategory.dagger_comp,tensor_dagger,sa,
    show dagger (u).hom = _ from leftUnitor_unitary _] using congrArg dagger (mul_proj r i)

variable [MonoidalPreadditive C]

theorem qsystem : letI := algebra r; IsNormalizedQSystem A := by
  let := algebra r
  constructor
  · apply dagger_frobenius_of_left
    change mul r ≫ dagger (mul r) = A ◁ dagger (mul r) ≫ (α_ A A A).inv ≫ mul r ▷ A
    apply r.tensor_ext r
    intro i j
    rw [tensorHom_comp_whiskerLeft_assoc,comul_incl r sa,
      ← whiskerLeft_comp_tensorHom_assoc,associator_inv_naturality_assoc,
      tensorHom_comp_whiskerRight]
    by_cases h : i = j
    · subst j
      rw [mul_same_assoc,comul_incl r sa,mul_same,← whiskerRight_comp_tensorHom,
        ← assoc,← assoc,← assoc]
      congr 1
      monoidal
    · simp only [mul_other_assoc r h,mul_other r h,zero_tensor,comp_zero,zero_comp]
  · change dagger (mul r) ≫ mul r = 𝟙 _
    apply r.from_ext
    intro i
    rw [comul_incl_assoc r sa,mul_same,Iso.inv_hom_id_assoc,comp_id]

omit sa [UnitaryMonoidalCategory C] in
theorem convolution_coord {i j : J} (h : i ≠ j) :
    letI := algebra r; convolution (coord r i) (coord r j) = 0 := by
  change dagger (mul r) ≫ (coord r i ⊗ₘ coord r j) ≫ mul r = 0
  rw [coord,coord,← tensorHom_comp_tensorHom_assoc,mul_other r h,comp_zero,comp_zero]

end CoordinateAlgebra

namespace QuantumSchur
open CoordinateAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

theorem disconnected (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    ∃ (A : C) (m : MonObj A), letI := m;
      IsNormalizedQSystem A ∧ ∃ x y : A ⟶ A,
        Positive x ∧ x ≠ 0 ∧ Positive y ∧ y ≠ 0 ∧ convolution x y = 0 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let r := Resolution.ofBiproduct (fun _ : Bool => 𝟙_ C)
  exact ⟨_,algebra r.orthogonal,qsystem _ r.orthogonal_proj,
    _,_,coord_positive _ r.orthogonal_proj true,coord_ne_zero _ true,
    coord_positive _ r.orthogonal_proj false,coord_ne_zero _ false,
    convolution_coord _ (by decide : true ≠ false)⟩

end QuantumSchur
end CatLib
