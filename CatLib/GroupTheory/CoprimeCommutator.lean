/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:55:59 +08:00
-/
module

public import CatLib.GroupTheory.ElementaryNormal

/-! # Fixed points in a coprime commutator subgroup

When M acts by conjugation on the abelian normal subgroup F, the product
over the image of M in Aut(F) kills every commutator. On a fixed point
this same product is raising to the order of the image. This is the
coprime-action argument needed to centralize the prime-to-p part of F.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Subgroup
open scoped IsMulCommutative
set_option backward.isDefEq.respectTransparency false

section Norm
variable {A : Type*} [CommGroup A] (U : Subgroup (MulAut A)) [Fintype U]

/-- The multiplicative norm over a group of automorphisms. -/
def automorphismNorm : A →* A where
  toFun x := ∏ u : U, u.val x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,Finset.prod_mul_distrib]

theorem automorphismNorm_apply (u : U) (x : A) :
    automorphismNorm U (u.val x) = automorphismNorm U x :=
  Equiv.prod_comp (Equiv.mulRight u) (fun v : U => v.val x)

theorem automorphismNorm_fixed (x : A) (h : ∀ u : U, u.val x = x) :
    automorphismNorm U x = x ^ Nat.card U := by
  change (∏ u : U, u.val x) = _
  simp [h,Nat.card_eq_fintype_card]

end Norm

variable {G : Type*} [Group G] {F M : Subgroup G} [F.Normal] [IsMulCommutative F]

theorem commutator_le_norm_ker
    [Fintype (M.map (MulAut.conjNormal (H := F)))] :
    ⁅M,F⁆ ≤ (automorphismNorm (M.map (MulAut.conjNormal (H := F)))).ker.map F.subtype := by
  apply commutator_le.mpr
  intro m hm x hx
  let U := M.map (MulAut.conjNormal (H := F))
  let u : U := ⟨MulAut.conjNormal m, m,hm,rfl⟩
  let y : F := ⟨x,hx⟩
  refine ⟨u.val y * y⁻¹,?_,rfl⟩
  change automorphismNorm U (u.val y * y⁻¹) = 1
  rw [map_mul,map_inv,automorphismNorm_apply,mul_inv_cancel]

/-- If a p-power of every element of M lies in F, the conjugation
action of M on F factors through a p-group. -/
theorem conjugation_isPGroup {p : ℕ} (h : ∀ x ∈ M, ∃ j : ℕ, x ^ (p ^ j) ∈ F) :
    IsPGroup p (M.map (MulAut.conjNormal (H := F))) := by
  rintro ⟨_,m,hm,rfl⟩
  obtain ⟨j,hj⟩ := h m hm
  refine ⟨j,Subtype.ext ?_⟩
  change (MulAut.conjNormal (H := F) m) ^ (p ^ j) = 1
  rw [← map_pow]
  let y : F := ⟨m ^ (p ^ j),hj⟩
  change MulAut.conjNormal (H := F) y.val = 1
  rw [MulAut.conjNormal_val]
  apply MulEquiv.ext
  intro x
  change y * x * y⁻¹ = x
  rw [mul_comm y x,mul_assoc,mul_inv_cancel,mul_one]

/-- Fixed points of order prime to p in the commutator subgroup are trivial. -/
theorem coprime_fixed_commutator_eq_one [Finite G] {p n : ℕ} (hp : p.Prime)
    (h : ∀ x ∈ M, ∃ j : ℕ, x ^ (p ^ j) ∈ F) (hn : p.Coprime n)
    {x : G} (hx : x ∈ ⁅M,F⁆) (hx' : x ^ n = 1)
    (hc : x ∈ Subgroup.centralizer (M : Set G)) : x = 1 := by
  let U := M.map (MulAut.conjNormal (H := F))
  let : Finite U := Finite.of_surjective _ ((MulAut.conjNormal (H := F)).subgroupMap_surjective M)
  let : Fintype U := Fintype.ofFinite U
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (conjugation_isPGroup h).exists_card_eq
  obtain ⟨y,hy,rfl⟩ := commutator_le_norm_ker hx
  have fixed (u : U) : u.val y = y := by
    obtain ⟨_,m,hm,rfl⟩ := u
    apply Subtype.ext
    change m * F.subtype y * m⁻¹ = F.subtype y
    rw [mem_centralizer_iff.mp hc m hm,mul_assoc,mul_inv_cancel,mul_one]
  have hpow : y ^ (p ^ r) = 1 := by
    rw [← hr,← automorphismNorm_fixed U y fixed]
    exact hy
  have dvd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    (orderOf_dvd_iff_pow_eq_one.mpr (show y ^ n = 1 from Subtype.ext hx'))
  rw [(hn.pow_left r).gcd_eq_one,Nat.dvd_one,orderOf_eq_one_iff] at dvd
  rw [dvd,map_one]

end CatLib
