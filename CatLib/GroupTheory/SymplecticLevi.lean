/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:14:04 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticSL2

/-! # The standard symplectic parabolic subgroup

The upper unipotent radical is abelian. Its normalizer contains the
block diagonal copy of SL₂ in symplectic rank two.
-/

@[expose] public section
noncomputable section
namespace CatLib.SymplecticPrime

open Matrix
open scoped MatrixGroups Matrix

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

def Upper (g : symplecticGroup ι F) : Prop :=
  ∃ B : Matrix ι ι F, g.val = fromBlocks 1 B 0 1

theorem upper_commute {g h : symplecticGroup ι F} (a : Upper g) (b : Upper h) : Commute g h := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  apply Subtype.ext
  simp [Submonoid.coe_mul,ha,hb,fromBlocks_multiply,add_comm]

variable (e : Fin 2 ≃ ι)

def leviBlock (e : Fin 2 ≃ ι) : SL(2,F) →* Matrix ι ι F where
  toFun g := reindexAlgEquiv F F e g.val
  map_one' := by simp
  map_mul' a b := by simp

def levi : SL(2,F) →* symplecticGroup ι F where
  toFun g := ⟨fromBlocks (leviBlock e g) 0 0 (leviBlock e g⁻¹)ᵀ, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [← Matrix.transpose_mul, ← map_mul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := by
    apply Subtype.ext
    simp [fromBlocks_multiply]

theorem levi_injective : Function.Injective (levi e (F := F)) := by
  intro g h eq
  have same : leviBlock e g = leviBlock e h :=
    (fromBlocks_inj.mp (congrArg Subtype.val eq)).1
  exact Subtype.ext ((reindexAlgEquiv F F e).injective same)

theorem levi_normalizes (g : SL(2,F)) {u : symplecticGroup ι F} (hu : Upper u) :
    Upper (levi e g⁻¹ * u * levi e g) := by
  obtain ⟨U,hU⟩ := hu
  refine ⟨leviBlock e g⁻¹ * U * (leviBlock e g⁻¹)ᵀ, ?_⟩
  simp [levi,Submonoid.coe_mul,hU,fromBlocks_multiply, ← Matrix.transpose_mul, ← map_mul]

theorem upper_transfer {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (e' : Fin 2 ⊕ κ ≃ ι) (b : Module.Basis (Fin 2) F E) (a : E) :
    Upper (embedSL2 e' b (SpecialLinearGroup.transvection zero_ne_one a)) := by
  refine ⟨extendBlock e' (block b b.traceDual a) 0, ?_⟩
  simp [embedSL2,transferMatrix,SpecialLinearGroup.transvection_coe]

end CatLib.SymplecticPrime
