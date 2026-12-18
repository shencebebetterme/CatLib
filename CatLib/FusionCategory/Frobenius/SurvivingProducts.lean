/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:22:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignedOrbitMinors
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Products of two surviving labels

The product can vanish in the finite quotient. It cannot vanish modulo
the square of the kernel. The proof uses the ideal lattice of a Dedekind
domain and the existence of a common nonzero multiple in the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C


theorem Residue.product_survives {A R : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing R] (v : A →+* R) (onto : Function.Surjective v)
    {D a b : A} (hd : v D ≠ 0) (soc : ∀ r : R, r ≠ 0 → r ∣ v D)
    (ha : v a ≠ 0) (hb : v b ≠ 0) : a*b ∉ RingHom.ker v * RingHom.ker v := by
  intro h
  let J := RingHom.ker v
  let F := fun x : A => J ⊔ Ideal.span {x}
  have mem (x : A) (hx : v x ≠ 0) : D ∈ F x := by
    obtain ⟨y,eq⟩ := soc _ hx
    obtain ⟨c,rfl⟩ := onto y
    refine Submodule.mem_sup.mpr ⟨D - x*c,?_,x*c,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      sub_add_cancel ..⟩
    change v (D - x*c) = 0
    rw [map_sub,map_mul,eq,sub_self]
  let U := F a ⊔ F b
  have ja : J ≤ F a := le_sup_left
  have jb : J ≤ F b := le_sup_left
  have au : F a ≤ U := le_sup_left
  have bu : F b ≤ U := le_sup_right
  have du : D ∈ U := au (mem a ha)
  have nz : U ≠ 0 := fun e => hd (show D ∈ J from (show U ≤ J from e ▸ bot_le) du)
  have eq : U * (F a ⊓ F b) = U * J := by
    refine le_antisymm ?_ (mul_le_mul_right (le_inf ja jb) _)
    rw [show U = F a ⊔ F b from rfl,Ideal.sup_mul_inf]
    apply Ideal.mul_le.mpr
    intro r hr s hs
    obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨t,ht,z,hz,rfl⟩ := Submodule.mem_sup.mp hs
    rw [mul_add]
    apply (U*J).add_mem (Ideal.mul_mem_mul (au hr) ht)
    rw [add_mul,mul_comm u]
    apply (U*J).add_mem (Ideal.mul_mem_mul (bu (Submodule.mem_sup_right hz)) hu)
    obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
    convert (U*J).mul_mem_left (x*w) ((show J*J ≤ U*J from mul_le_mul_left (ja.trans au) _) h) using 1
    ring
  exact hd (show D ∈ J from (mul_left_cancel₀ nz eq : F a ⊓ F b = J) ▸
    (show D ∈ F a ⊓ F b from ⟨mem a ha,mem b hb⟩))

namespace SignedElimination
local notation "M" => signedCoefficient C

def product (r s : I → ℤ) : I → ℤ := ∑ i, ∑ j, (r i * s j) • M i j

theorem evaluate_products (r s : I → ℤ) :
    evaluate C (product r s) = evaluate C r * evaluate C s := by
  simp only [product,map_sum,map_smul,evaluate_product]
  simp only [zsmul_eq_mul,Int.cast_mul]
  change _ = (∑ i, (r i : ℂ) * d i) * (∑ j, (s j : ℂ) * d j)
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Relations whose evaluations lie in the square of the kernel. -/
def squareRows (V : Set I) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ {t | ∃ r s, Row V r ∧ Row V s ∧ t = product r s}

theorem missing_product {V : Set I} {i j : I} (hi : i ∉ V) (hj : j ∉ V) :
    M i j ∈ squareRows V := by
  refine Submodule.subset_span ⟨_,_,Row.missing hi,Row.missing hj,?_⟩
  simp [product,Pi.single_apply,mul_ite,ite_smul]

end SignedElimination
end CatLib.Frobenius.Tower
