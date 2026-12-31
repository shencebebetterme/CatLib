/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:39:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConstantExtension
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Linear disjointness over the relative algebraic closure -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Scalars

open scoped TensorProduct

variable {B S F L C : Type} [CommRing B] [IsDomain B] [CommRing S] [Field F] [Field L]
    [Field C] [Algebra B S] [Algebra B F] [IsFractionRing B F] [Algebra F L] [Algebra F C]
    [Algebra B C] [IsScalarTower B F C] [IsAlgClosure F C]

variable {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra C Ω] [Algebra F Ω]
    [IsScalarTower F C Ω] [IsScalarTower F L Ω] [IsGalois L Ω]

def witnesses (C Ω : Type) [Field C] [Field Ω] [Algebra F C] [Algebra B C] [IsScalarTower B F C]
    [IsAlgClosure F C] [Algebra L Ω] [Algebra C Ω] [Algebra F Ω]
    [IsScalarTower F C Ω] [IsScalarTower F L Ω] [IsGalois L Ω]
    (rel : ∀ z : L, IsAlgebraic F z → ∃ y : F, algebraMap F L y = z)
    (j : S →+* L) (inj : Injective j)
    (comm : ∀ b, j (algebraMap B S b) = algebraMap F L (algebraMap B F b)) :
    Conjugates (algebraMap B C) (algebraMap B S) ((algebraMap L Ω).comp j) Gal(Ω/L) where
  inj := (algebraMap L Ω).injective.comp inj
  commute b := by
    rw [RingHom.comp_apply,comm,← IsScalarTower.algebraMap_apply F L Ω,
      IsScalarTower.algebraMap_apply B F C,← IsScalarTower.algebraMap_apply F C Ω]
  act g := g.toRingEquiv.toRingHom
  onC g := ((g.restrictScalars F).restrictNormal C).toRingEquiv.toRingHom
  fixed g x := g.commutes (j x)
  compatible g c := ((g.restrictScalars F).restrictNormal_commutes C c).symm
  small z h := by
    have u : ∀ g : Gal(Ω/L), g (algebraMap C Ω z) = algebraMap C Ω z :=
      fun g => ((g.restrictScalars F).restrictNormal_commutes C z).symm.trans
        (congrArg (algebraMap C Ω) (h g))
    obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr u)
    have m : IsAlgebraic F x := (isAlgebraic_algebraMap_iff ((algebraMap L Ω).injective)).mp (by
      rw [hx]
      exact IsAlgebraic.algebraMap (Algebra.IsAlgebraic.isAlgebraic z))
    obtain ⟨y,rfl⟩ := rel x m
    have ez : algebraMap F C y = z := (algebraMap C Ω).injective (by
      rw [← IsScalarTower.algebraMap_apply F C Ω,IsScalarTower.algebraMap_apply F L Ω,hx])
    obtain ⟨a,b,mb,rfl⟩ := IsFractionRing.div_surjective B y
    have nb : algebraMap B C b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply B F C]
      exact (map_ne_zero_iff _ (algebraMap F C).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective B F)).mpr (nonZeroDivisors.ne_zero mb))
    refine ⟨a,b,nb,?_⟩
    rw [map_div₀,← IsScalarTower.algebraMap_apply B F C,← IsScalarTower.algebraMap_apply B F C] at ez
    rw [← ez,mul_div_cancel₀ _ nb]

theorem domain [CharZero L] (C : Type) [Field C] [Algebra F C] [Algebra B C]
    [IsScalarTower B F C] [IsAlgClosure F C]
    (rel : ∀ z : L, IsAlgebraic F z → ∃ y : F, algebraMap F L y = z)
    (j : S →+* L) (inj : Injective j)
    (comm : ∀ b, j (algebraMap B S b) = algebraMap F L (algebraMap B F b)) :
    IsDomain (C ⊗[B] S) := by
  let Ω := AlgebraicClosure L
  let l : C →ₐ[F] Ω := IsAlgClosed.lift
  let _ := l.toRingHom.toAlgebra
  have : IsScalarTower F C Ω := IsScalarTower.of_algebraMap_eq (fun x => (l.commutes x).symm)
  exact (witnesses C Ω rel j inj comm).domain

end Scalars

end CatLib.Frobenius.External.Companion.Specialization
