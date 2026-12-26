/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:43:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalGlobal

/-! # Lagrangian extensions of connected étale algebras

If A → B is an extension in a nondegenerate braided fusion category C,
then FPdim(B)² = FPdim(C) is equivalent to the corresponding equality
in C_A⁰. Both sides are divided by FPdim(A)².
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]
    [IsCommMonObj A] [IsCommMonObj B] (u : A ⟶ B) [IsMonHom u]
    (hA : IsConnectedEtaleAlgebraObject k A)

omit [IsCommMonObj A] [CharZero k] in
/-- A connected étale algebra is nonzero, hence has positive FP dimension. -/
theorem fpDim_pos_of_connectedEtale (h : IsConnectedEtaleAlgebraObject k A) :
    0 < fusionFPDim k A := by
  apply fusionFPDim_pos_of_nonzero k
  intro z
  let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
  exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2)

include hA in
omit [CharZero k] in
/-- An extension A → B has dimension d in C_A⁰ iff FPdim(B) = FPdim(A) d. -/
theorem fromExtension_fpDim_iff (d : ℝ) :
    letI := braidedFusion k A hA
    letI := (braidedFusion k A hA).rigid
    fusionFPDim k (fromExtension u).X = d ↔ fusionFPDim k B = fusionFPDim k A * d := by
  let := braidedFusion k A hA
  let := (braidedFusion k A hA).rigid
  have e : fusionFPDim k B = fusionFPDim k A * fusionFPDim k (fromExtension u).X :=
    fpDim_carrier k A hA (fromExtension u).X
  rw [e,mul_right_inj' (fpDim_pos_of_connectedEtale k hA).ne']

include hA in
/-- A connected étale extension B of A is Lagrangian in C iff its
induced local algebra is Lagrangian in C_A⁰. -/
theorem fromExtension_lagrangian_iff (hB : IsConnectedEtaleAlgebraObject k B)
    (nd : IsMugerNondegenerate C) :
    letI := braidedFusion k A hA
    letI := (braidedFusion k A hA).rigid
    IsLagrangianAlgebra k (fromExtension u).X ↔ IsLagrangianAlgebra k B := by
  let := braidedFusion k A hA
  let := (braidedFusion k A hA).rigid
  have e : fusionFPDim k B = fusionFPDim k A * fusionFPDim k (fromExtension u).X :=
    fpDim_carrier k A hA (fromExtension u).X
  rw [IsLagrangianAlgebra,IsLagrangianAlgebra,and_iff_right (fromExtension_connectedEtale k A u hB),
    and_iff_right hB,globalFPDim k A hA nd,eq_div_iff (pow_ne_zero 2
      (fpDim_pos_of_connectedEtale k hA).ne'),e,mul_pow,mul_comm]

end CatLib.LocalModules
