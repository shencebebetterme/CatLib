/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:56:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerTransfer
public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.TensorCategory.Equivariantization.Dimension

/-! # Central descent of prime index

A fully faithful central copy of Rep(H) of prime index in a complex
fusion category exhibits it as an equivariantization of a pointed
category of that prime dimension. The comparison is linear monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {H : Type} [Group H] [Fintype H]

/-- The actual quotient by the regular function algebra, retaining the
relative tensor product supplied by the central lift. -/
theorem pointed_modules_of_prime_index {q : ℕ} (prime : q.Prime)
    (dim : fusionGlobalFPDim (C:=C) ℂ = (Nat.card H : ℝ) * q)
    (J : FDRep ℂ H ⥤ Center C) [J.Braided] [J.Additive] [J.Linear ℂ]
    [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful] :
    let F := J ⋙ Center.forget C
    let D := Modules F
    letI := moduleFusion J
    letI := moduleTensor J
    letI := action F
    letI := tensorAction J
    IsPointedTensorCategory (C:=D) ∧ Nat.card (Skeleton D)ˣ = q ∧
      ∃ E : C ≌ EquivariantObject H D, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  let D := Modules (J ⋙ Center.forget C)
  let := moduleFusion J
  let := moduleTensor J
  let := action (J ⋙ Center.forget C)
  let := tensorAction J
  let : NeZero (Fintype.card H : ℂ) := ⟨by exact_mod_cast Fintype.card_ne_zero⟩
  let E := centralRecovery J
  let : E.functor.Linear ℂ := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f (algebra (J ⋙ Center.forget C)).X))⟩
  let : E.functor.Additive := ⟨EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalPreadditive.add_whiskerRight _ _))⟩
  let : E.functor.Monoidal := centralRecoveryMonoidal J
  have d : fusionGlobalFPDim (C := D) ℂ = q := by
    have eq : fusionGlobalFPDim (C := C) ℂ = fusionGlobalFPDim (C := EquivariantObject H D) ℂ :=
      fusionGlobalFPDim_equivalence ℂ E
    rw [dim,EquivariantObject.globalFPDim,← Nat.card_eq_fintype_card] at eq
    exact mul_left_cancel₀ (by exact_mod_cast Nat.card_pos.ne' : (Nat.card H : ℝ) ≠ 0) eq.symm
  let := SimpleClass.fintype ℂ D
  have pointed := FusionGrading.pointed_of_prime_globalFPDim_of_charZero ℂ prime d
  have card : Nat.card (Skeleton D)ˣ = q := by
    exact_mod_cast ((pointed_iff_card_units ℂ).mp pointed).trans d
  exact ⟨pointed,card,E,inferInstance,⟨inferInstance⟩⟩

theorem pointed_quotient_of_prime_index {q : ℕ} (prime : q.Prime)
    (dim : fusionGlobalFPDim (C:=C) ℂ = (Nat.card H : ℝ) * q)
    (J : FDRep ℂ H ⥤ Center C) [J.Braided] [J.Additive] [J.Linear ℂ]
    [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful] :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction H D) (_ : TensorGroupAction ℂ H D),
      IsPointedTensorCategory (C:=D) ∧ Nat.card (Skeleton D)ˣ = q ∧
      ∃ E : C ≌ EquivariantObject H D, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  let D := Modules (J ⋙ Center.forget C)
  let := moduleFusion J
  let := moduleTensor J
  let := action (J ⋙ Center.forget C)
  let := tensorAction J
  exact ⟨D,_,_,_,_,pointed_modules_of_prime_index prime dim J⟩

end CatLib.Deequivariantization
