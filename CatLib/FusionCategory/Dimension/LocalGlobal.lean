module

public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.CondensationInduction
public import CatLib.TensorCategory.Condensation.CentralTensor
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.Dimension.DimensionOne

/-! # Global dimension after local condensation

The images of central induction and local modules in `Z(C_A)` are related
by Müger centralization. Therefore `FPdim(C) FPdim(C_A⁰) = FPdim(C_A)²`.
See Davydov–Müger–Nikshych–Ostrik, Corollary 3.32.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace LocalModules
open CentralCondensation FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include nd

/-- For a connected étale algebra in nondegenerate `C`, the local modules are nondegenerate
and have dimension `FPdim(C_A⁰) = FPdim(C) / FPdim(A)²`. -/
theorem nondegenerate_and_globalFPDim :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    IsMugerNondegenerate (LocalModules A) ∧
      fusionGlobalFPDim (C := LocalModules A) k = fusionGlobalFPDim (C := C) k / fusionFPDim k A ^ 2 := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := FusionCategory.center k (RightModules A)
  let := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  let F := induction A
  let G := centerEmbedding A
  let : F.Additive := ⟨by
    intro X Y f g
    apply Center.ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ A = f ▷ A + g ▷ A
    simp⟩
  let : F.Linear k := ⟨by
    intro X Y f a
    apply Center.ext
    apply Monad.Algebra.Hom.ext
    change (a • f) ▷ A = a • (f ▷ A)
    simp⟩
  let : G.Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : G.Linear k := ⟨fun _ _ => Center.ext _ _ rfl⟩
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := LocalModules A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := RightModules A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center (RightModules A))
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass (LocalModules A))
  let := Fintype.ofFinite (SimpleClass (RightModules A))
  let := Fintype.ofFinite (SimpleClass (Center (RightModules A)))
  let ff := inductionFullyFaithful k A nd h.2
  let gg := centerEmbeddingFullyFaithful A
  constructor
  · let := BraidedFusionCategory.ofExisting k C
    have nr := nondegenerate_reverse nd
    have ne := isMugerNondegenerate_center (C := RightModules A) k
    have test := local_essImage_iff A
    let br := inductionBraided A
    let rev := reverseBraiding C
    let : BraidedCategory C := rev
    let := BraidedFusionCategory.ofExisting k C
    let : F.Braided := br
    exact FusionImage.nondegenerate_complement k F ff G gg nr ne test
  · have eq := (FusionImage.classes k F ff).fpDim_mul_centralizer_of_ambient_nondegenerate
      (isMugerNondegenerate_center k)
    rw [FusionImage.centralizer_eq k F ff G gg (local_essImage_iff A),
      FusionImage.fpDim, FusionImage.fpDim, globalFPDim_center, RightModules.globalFPDim k A h] at eq
    have pos : 0 < fusionGlobalFPDim (C := C) k := by
      let := BraidedFusionCategory.ofExisting k C
      rw [← ClosedSimpleClasses.fpDim_top]; exact ClosedSimpleClasses.fpDim_pos _
    apply (mul_left_cancel₀ pos.ne')
    rw [eq, div_pow, sq]
    ring

/-- In nondegenerate `C`, the transparent objects of `C_A⁰` are the sums of its tensor unit. -/
theorem nondegenerate :
    letI := braidedFusion k A h
    IsMugerNondegenerate (LocalModules A) :=
  (nondegenerate_and_globalFPDim k A h nd).1

/-- The global local-module dimension is `FPdim(C_A⁰) = FPdim(C) / FPdim(A)²`. -/
theorem globalFPDim :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    fusionGlobalFPDim (C := LocalModules A) k = fusionGlobalFPDim (C := C) k / fusionFPDim k A ^ 2 :=
  (nondegenerate_and_globalFPDim k A h nd).2

end LocalModules

attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
include nd

/-- A connected étale algebra in nondegenerate `C` is Lagrangian iff `FPdim(C_A⁰) = 1`. -/
theorem isLagrangianAlgebra_iff_local_dimension_one :
    letI := LocalModules.braidedFusion k A h
    letI := (LocalModules.braidedFusion k A h).rigid
    IsLagrangianAlgebra k A ↔ fusionGlobalFPDim (C := LocalModules A) k = 1 := by
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  rw [LocalModules.globalFPDim k A h nd]
  have pos := fusionFPDim_pos_of_nonzero k A (by
    intro z
    let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2))
  rw [div_eq_iff (pow_ne_zero 2 pos.ne'), one_mul]
  exact ⟨fun lag => lag.2.symm, fun eq => ⟨h, eq.symm⟩⟩

/-- A connected étale algebra is Lagrangian iff every local module is a finite direct sum of
the regular module `A_A`, the tensor unit for `⊗_A`. -/
theorem isLagrangianAlgebra_iff_local_units :
    letI := LocalModules.braidedFusion k A h
    IsLagrangianAlgebra k A ↔ ∀ M : LocalModules A, IsSumOfTensorUnits M := by
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  exact (isLagrangianAlgebra_iff_local_dimension_one k A h nd).trans
    (fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k)

end CatLib
