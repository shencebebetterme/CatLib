/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:39:36 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.UniformPeriod
public import CatLib.TensorCategory.Center.BraidingPeriod
public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.FusionCategory.Center.Multifusion
public import CatLib.HopfAlgebra.QuasiExponent.Torsion

/-! # Quasi-exponents of finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits BraidingPeriod Vafa FusionCenter DualModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-- Etingof's quasi-exponent is the least positive quasi-period in the center. -/
def quasiExponent (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive (Center C)] : ℕ :=
  leastPeriod (Center C)

section
variable (k : Type*) [Field k] (C : Type*) [Category* C]

theorem quasiExponent_spec [IsAlgClosed k] [FiniteMultitensorCategory k C] :
    letI := CentralEnd.finiteMultitensor k C
    IsLeast {n : ℕ | 0 < n ∧ ∀ X Y : Center C, IsNilpotent (monodromyEnd X Y ^ n - 1)}
      (quasiExponent C) := by
  let := CentralEnd.finiteMultitensor k C
  let := centerRigid (C := C)
  exact leastPeriod_spec k (Center C)

open MonoidalLeftAction
variable [FiniteTensorCategory k C] (M : Type*) [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]

local instance linearRight (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance exactLeft (X : C) : PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2

/-- Proposition 6.3(2). The center equivalence reverses braiding for
the dual's composition convention. Reversal preserves every period. -/
theorem quasiExponent_dual : quasiExponent C = quasiExponent (DualModuleCategory C M k) := by
  let J := centerAction C M k
  let := centerActionIsEquivalenceOfFaithful k (isFaithfulModuleCategory_of_nonempty k C M)
  let h := leastPeriod_reverse (C := Center (DualModuleCategory C M k))
  let := reverseBraiding (Center (DualModuleCategory C M k))
  let : J.Braided := centerActionBraided k C M
  have : HasBinaryProducts (Center (DualModuleCategory C M k)) :=
    Adjunction.hasLimitsOfShape_of_equivalence J.asEquivalence.inverse
  exact (leastPeriod_braided J).trans h.symm

end

universe u

/-- Proposition 6.3(1), including nonsemisimple categories. -/
theorem quasiExponent_center (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1))
    [Category.{u} C] [FiniteTensorCategory k C] :
    letI := CentralEnd.finiteTensor k C
    quasiExponent C = quasiExponent (Center C) := by
  let := CentralEnd.finiteTensor k C
  unfold quasiExponent leastPeriod
  congr 1
  ext n
  apply and_congr_right
  intro _
  exact ⟨fun ⟨m,h⟩ => ⟨_,double_center k C h⟩, fun ⟨m,h⟩ => ⟨m,of_center k (Center C) h⟩⟩

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (C : Type*) [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

theorem monodromy_period [IsMultifusionCategory k C] [BraidedCategory C] (X Y : C) :
    monodromyEnd X Y ^ leastPeriod C = 1 := by
  let := FiniteAbelianCategory.finite_simples (C := C) k
  obtain ⟨n,p,h⟩ := casimir_unipotent (C := C) k
  have z (A : C) : casimirEnd A ^ n = 1 := by
    apply End.ext
    apply hom_ext_from_simple k
    intro i f
    have u : casimirEnd i.rep ^ n = 1 := sub_eq_zero.mp (h i.rep).eq_zero
    rw [natural_power casimirEnd z_natural f n,u,End.one_asHom,End.one_asHom,
      Category.comp_id,Category.id_comp]
  have e : monodromyEnd X Y ^ (2*n) = 1 := by
    have b := congrArg (fun t : End (X ⊗ Y) => t^n) (mz_eq X Y)
    rw [(z_comm _).mul_pow,z,mul_one,(factors_comm X Y).mul_pow] at b
    have t (F : C ⥤ C) (Z : C) : F.mapEnd Z (casimirEnd Z) ^ n = 1 := by
      rw [← map_pow,z,map_one]
    have l : leftFactor X Y ^ n = 1 := t (tensorLeft X) Y
    have r : rightFactor X Y ^ n = 1 := t (tensorRight Y) X
    rw [l,r,one_mul] at b
    rw [pow_mul]
    exact b
  let : FiniteDimensional k (End (X ⊗ Y)) := End.linearEquiv.symm.finiteDimensional
  apply QuasiExponent.Near.torsion_eq k (show 0 < 2*n by omega)
  · exact ⟨.one_right _,(leastPeriod_spec k C).1.2 X Y⟩
  · rw [← pow_mul,mul_comm,pow_mul,e,one_pow]
  · rw [one_pow]

/-- Proposition 6.3(3). In the semisimple case the least quasi-period
already kills the monodromy in the center. -/
theorem quasiExponent_semisimple [IsMultifusionCategory k C] (X Y : Center C) :
    monodromyEnd X Y ^ quasiExponent C = 1 := by
  let := centerRigid (C := C)
  let := multifusionCategory_center k C
  exact monodromy_period k (Center C) X Y

end

end CatLib
