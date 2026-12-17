/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:54:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidIntegrality
public import Mathlib.RepresentationTheory.Irreducible

/-! # Integral monodromy in rank one

A finite determinant character generates a number field and takes values
in its ring of integers. In rank one the character is the whole action,
so that the ring itself gives a free integral model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open NumberField TensorProduct Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finite_character (χ : G →* ℂ) (h : (Set.range χ).Finite) (g : G) :
    IsIntegral ℤ (χ g) := by
  obtain ⟨i,j,ij,e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => χ (g^n)) (fun n => Set.mem_range_self _) h
  have p : χ g ^ (j-i) = 1 := by
    rw [← map_pow,show g^(j-i) = g^j * (g^i)⁻¹ by
      rw [← mul_inv_cancel_right (g^(j-i)) (g^i),← pow_add,Nat.sub_add_cancel ij.le],
      map_mul,← e,← map_mul,mul_inv_cancel,map_one]
  exact IsIntegral.of_pow (by omega : 0 < j-i) (p.symm ▸ isIntegral_one)

theorem integralModel_rank_one (ρ : Representation ℂ G V) (dim : finrank ℂ V = 1)
    (det : (Set.range fun g => LinearMap.det (ρ g)).Finite) : IntegralModel ρ := by
  let χ := LinearMap.det.comp ρ
  have fin : (Set.range χ).Finite := det
  let := fin.to_subtype
  let K := IntermediateField.adjoin ℚ (Set.range χ)
  let fd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨g,rfl⟩
    exact (finite_character χ fin g).tower_top)
  let : NumberField K := { to_finiteDimensional := fd }
  let : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  let : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a (g : G) : K := ⟨χ g,IntermediateField.subset_adjoin _ _ (Set.mem_range_self g)⟩
  have ha (g : G) : IsIntegral ℤ (a g) :=
    (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp (finite_character χ fin g)
  let u : G →* 𝓞 K := {
    toFun := fun g => ⟨a g,ha g⟩
    map_one' := RingOfIntegers.ext (Subtype.ext (map_one χ))
    map_mul' := fun g h => RingOfIntegers.ext (Subtype.ext (map_mul χ g h)) }
  let σ : Representation (𝓞 K) G (𝓞 K) := (algebraMap (𝓞 K) (End (𝓞 K) (𝓞 K))).toMonoidHom.comp u
  let e : ℂ ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ (by rw [dim,finrank_self])
  let E := (AlgebraTensorModule.rid (𝓞 K) ℂ ℂ).trans e
  have scalar (g : G) : ρ g = χ g • (1 : End ℂ V) := by
    let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
    have hd : finrank ℂ (End ℂ V) = 1 := by rw [finrank_linearMap ℂ ℂ V V,dim,one_mul]
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd one_ne_zero (ρ g)
    change ρ g = LinearMap.det (ρ g) • (1 : End ℂ V)
    rw [← hc,LinearMap.det_smul,dim,pow_one,map_one,mul_one]
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,𝓞 K,
    inferInstance,inferInstance,inferInstance,inferInstance,σ,E,?_⟩
  intro g c x
  rw [scalar,LinearMap.smul_apply,Module.End.one_apply]
  change χ g • e (x • c) = e ((u g * x) • c)
  rw [← map_smul,mul_smul]
  rfl

theorem rigidIntegrality_commutative [IsMulCommutative G] (X : Compactification G) :
    RigidIntegrality X := by
  intro V _ _ _ ρ irr det _ _
  exact integralModel_rank_one ρ
    (Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ) det

end CatLib.Frobenius.External
