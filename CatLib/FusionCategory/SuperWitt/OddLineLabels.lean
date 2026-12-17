/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:13:07 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.OddLineAction
public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.FusionCategory.Pointed.Rank

/-! # The odd simple of super vector spaces -/

@[expose] public section
noncomputable section
namespace CatLib.SVec
open CategoryTheory MonoidalCategory SuperVectorSpaces
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The sign representation is simple because its underlying space is a line. -/
theorem oddLine_simple : Simple (oddLine k) := by
  let F := Action.forget (FGModuleCat k) ParityGroup.{u}
  let : Simple (F.obj (FDRep.of (sign k))) := FiniteVectorSpaces.simple_line k
  exact F.simple_of_simple_obj (FDRep.of (sign k))

/-- Its Frobenius–Perron dimension is the ordinary dimension of the sign representation. -/
theorem oddLine_fpDim : fusionFPDim k (oddLine k) = 1 := by
  let := FiniteGroupRepresentations.rigid k ParityGroup.{u}
  let := FusionCategory.ofExisting k (FDRep k ParityGroup.{u})
  change fusionFPDim k (FDRep.of (sign k)) = _
  rw [FiniteGroupRepresentations.fusionFPDim_eq_finrank]
  change (Module.finrank k k : ℝ) = 1
  simp

theorem oddLine_invertible : IsTensorInvertible (oddLine k) := by
  let := oddLine_simple k
  let i := SimpleClass.of (oddLine k)
  let e := SimpleClass.repOfIso (oddLine k)
  have one : fusionFPDim k i.rep ^ 2 = 1 := by rw [fusionFPDim_iso k e,oddLine_fpDim,one_pow]
  obtain ⟨W,⟨l⟩,⟨r⟩⟩ := tensorInvertible_of_fusionFPDim_sq k i one
  exact ⟨W,⟨whiskerRightIso e.symm W ≪≫ l⟩,⟨whiskerLeftIso W e.symm ≪≫ r⟩⟩

theorem oddLine_not_unit : ¬ Nonempty (oddLine k ≅ 𝟙_ (SVec k)) := by
  let := FusionCategory.simpleUnit (C := SVec k) k
  rintro ⟨e⟩
  exact oddLine_tensor_not_iso k (𝟭 (SVec k)) (𝟙_ (SVec k)) (Centralizes.unit_left _).symm
    ⟨ρ_ (oddLine k) ≪≫ e⟩

end CatLib.SVec
