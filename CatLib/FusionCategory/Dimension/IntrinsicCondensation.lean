/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:00:35 +08:00
-/
module

public import CatLib.FusionCategory.Center.Condensation
public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.FusionCategory.Dimension.ExteriorProduct
public import CatLib.FusionCategory.Dimension.Intrinsic

/-! # Intrinsic dimension after condensation

Central induction and the local embedding give the two factors of the center
of the category of right modules. Taking intrinsic dimensions computes the
dimension of the local modules and detects Lagrangian algebras without
choosing a ribbon structure. See Davydov–Müger–Nikshych–Ostrik, §3. -/

public section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory Limits FusionCenter LocalModules
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid productBraiding
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include nd in
/-- Central induction and the embedding of local modules exhibit the center of
right modules as the braided Deligne product of the reversed ambient category
and the local modules. Reversing all crossings gives the wall category convention
`Z(C_A)ʳᵉᵛ ≃ C ⊠ (C_A⁰)ʳᵉᵛ`. -/
theorem center_isDeligneProduct :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    let H := (induction A).prod (centerEmbedding A) ⋙ tensor (Center (RightModules A))
    TensorCategory.IsDeligneProduct k H ∧
      @TensorCategory.IsProdBraided C _ _ (reverseBraiding C) (LocalModules A) _ _ _
        (Center (RightModules A)) _ _ _ H _ := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := FusionCategory.center k (RightModules A)
  let := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  let F := induction A
  let G := centerEmbedding A
  let ff := inductionFullyFaithful k A nd h.2
  let gg := centerEmbeddingFullyFaithful A
  have test := local_essImage_iff A
  have nr := nondegenerate_reverse nd
  let br := inductionBraided A
  let : F.Linear k := inductionLinear k A
  let : G.Linear k := centerEmbeddingLinear k A
  let := reverseBraiding C
  let := BraidedFusionCategory.ofExisting k C
  let : F.Braided := br
  exact ⟨FusionImage.isDeligneProduct_pair k F G ff gg test nr,
    TensorCategory.isProdBraided_prod_comp_tensor F G (fun X Y => (test _).mp (G.obj_mem_essImage Y) X)⟩

end CatLib.CentralCondensation

namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include nd

/-- The intrinsic dimension of the local modules is the square of the
dimension of the right modules divided by the ambient dimension. -/
theorem LocalModules.intrinsicDim :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := (LocalModules.braidedFusion k A h).rigid
    globalDim k (LocalModules A) = globalDim k (RightModules A) ^ 2 / globalDim k C := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  let := FusionCategory.center k (RightModules A)
  rw [eq_div_iff (FusionCategory.intrinsicDim_ne_zero k C), mul_comm,
    ← FusionCategory.intrinsicDim_center k (RightModules A)]
  exact (CentralCondensation.center_isDeligneProduct k A h nd).1.globalDim_eq_mul.symm

/-- The intrinsic index of the module category detects exactly the same
Lagrangian algebras as the Frobenius–Perron dimension criterion. -/
theorem isLagrangianAlgebra_iff_intrinsicIndex :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    IsLagrangianAlgebra k A ↔ (globalDim k C / globalDim k (RightModules A)) ^ 2 =
      globalDim k C := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  have nz := FusionCategory.intrinsicDim_ne_zero k C
  have nz' := FusionCategory.intrinsicDim_ne_zero k (RightModules A)
  have one : IsLagrangianAlgebra k A ↔ globalDim k (LocalModules A) = 1 := by
    rw [isLagrangianAlgebra_iff_local_dimension_one k A h nd,
      fusionGlobalFPDim_eq_one_iff_unitClass, FusionCategory.intrinsicDim_eq_one_iff]
    exact ⟨fun u => ⟨fun i j => (u i).trans (u j).symm⟩, fun s _ => s.elim _ _⟩
  rw [one, LocalModules.intrinsicDim k A h nd, div_eq_one_iff_eq nz, div_pow,
    div_eq_iff (pow_ne_zero 2 nz'), sq (globalDim k C), mul_right_inj' nz, eq_comm]

end CatLib
