/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:42:34 +08:00
-/
module

public import CatLib.Modular.CongruenceDescent
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! # A finite generator test for the principal congruence kernel -/

@[expose] public section
namespace CatLib.CongruenceProjection
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
variable {G : Type*} [Group G]

/-- Increasing the level by a multiple decreases the principal subgroup. -/
theorem gamma_le_of_dvd {n m : ℕ} (h : n ∣ m) :
    CongruenceSubgroup.Gamma m ≤ CongruenceSubgroup.Gamma n := by
  let f := ZMod.castHom h (ZMod n)
  intro g hg
  obtain ⟨a,b,c,d⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  apply CongruenceSubgroup.Gamma_mem.mpr
  exact ⟨by simpa only [map_intCast,map_one] using congrArg f a,
    by simpa only [map_intCast,map_zero] using congrArg f b,
    by simpa only [map_intCast,map_zero] using congrArg f c,
    by simpa only [map_intCast,map_one] using congrArg f d⟩

/-- The order of the image of a congruence representation is bounded by
the order of the finite special linear group at its level. -/
theorem range_card_le_of_gamma_le_ker {N : ℕ} [NeZero N] (ρ : SL(2,ℤ) →* G)
    (h : CongruenceSubgroup.Gamma N ≤ ρ.ker) :
    Finite ρ.range ∧ Nat.card ρ.range ≤ Nat.card SL(2,ZMod N) := by
  obtain ⟨q,eq⟩ := exists_congruence_descent ρ h
  have same : ρ.range = q.range := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,eq g⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨g,rfl⟩ := reduction_surjective N x
      exact ⟨_,(eq g).symm⟩
  rw [same]
  exact ⟨Finite.of_surjective _ q.rangeRestrict_surjective,
    Nat.card_le_card_of_surjective _ q.rangeRestrict_surjective⟩

/-- For any choice of integral lifts of the finite group, the principal
kernel condition is equivalent to two equalities for each residue matrix.
The lift of the identity can be arbitrary. -/
theorem gamma_le_ker_iff_generator_test (N : ℕ) [NeZero N] (ρ : SL(2,ℤ) →* G)
    (lift : SL(2,ZMod N) → SL(2,ℤ)) (section_eq : ∀ x, reduction N (lift x) = x) :
    CongruenceSubgroup.Gamma N ≤ ρ.ker ↔
      ∀ x, ρ (lift (x * reduction N S)) = ρ (lift x) * ρ S ∧
           ρ (lift (x * reduction N T)) = ρ (lift x) * ρ T := by
  let π := reduction N
  let L := ρ ∘ lift
  constructor
  · intro ker
    obtain ⟨q,h⟩ := exists_congruence_descent ρ ker
    intro x
    constructor <;> rw [←h,section_eq,map_mul,←section_eq x,h,h,section_eq]
  · intro test
    let K : Subgroup SL(2,ℤ) := {
      carrier := {g | ∀ x, L (x * π g) = L x * ρ g}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        simp only [map_mul,←mul_assoc]
        rw [hb,ha]
      inv_mem' := by
        intro a ha x
        have eq := ha (x * (π a)⁻¹)
        change L (x * (π a)⁻¹ * π a) = L (x * (π a)⁻¹) * ρ a at eq
        simpa only [map_inv,mul_inv_cancel_right] using (eq_mul_inv_of_mul_eq (by simpa using eq.symm)) }
    have all : (⊤ : Subgroup SL(2,ℤ)) ≤ K := by
      rw [←SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
      rintro g (rfl|h)
      · exact fun x => (test x).1
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact fun x => (test x).2
    intro g hg
    have h : L (1 * π g) = L 1 * ρ g := all (Subgroup.mem_top g) 1
    have id : π g = 1 := hg
    rw [id,one_mul] at h
    exact mul_left_cancel (show L 1 * ρ g = L 1 * 1 by simpa using h.symm)

/-- A family of functionals on a modular representation is equivariant
under every matrix if right multiplication by the reduced S and T generators
satisfies the two transformation formulas. -/
theorem modular_functionals_of_generators {N : ℕ} {α β : Type*}
    (ρ : SL(2,ℤ) →* Equiv.Perm α) (F : SL(2,ZMod N) → α → β)
    (s : ∀ x v, F (x * reduction N S) v = F x (ρ S v))
    (t : ∀ x v, F (x * reduction N T) v = F x (ρ T v))
    (g : SL(2,ℤ)) (x : SL(2,ZMod N)) (v : α) : F (x * reduction N g) v = F x (ρ g v) := by
  let π := reduction N
  let K : Subgroup SL(2,ℤ) := {
    carrier := {a | ∀ y w, F (y * π a) w = F y (ρ a w)}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb y w
      simp only [map_mul,←mul_assoc,Equiv.Perm.mul_apply]
      rw [hb,ha]
    inv_mem' := by
      intro a ha y w
      have eq := ha (y * (π a)⁻¹) ((ρ a)⁻¹ w)
      change F (y * (π a)⁻¹ * π a) ((ρ a)⁻¹ w) = F (y * (π a)⁻¹) (ρ a ((ρ a)⁻¹ w)) at eq
      simpa using eq.symm }
  have all : (⊤ : Subgroup SL(2,ℤ)) ≤ K := by
    rw [←SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
    rintro h (rfl|mem)
    · exact s
    · exact (Set.mem_singleton_iff.mp mem) ▸ t
  exact all (Subgroup.mem_top g) x v

/-- Translation generates the entire modular group as a normal subgroup. -/
theorem gamma_one_le_ker_of_translation (ρ : SL(2,ℤ) →* G) (period : ρ T = 1) :
    CongruenceSubgroup.Gamma 1 ≤ ρ.ker := by
  have relation : S*T*S = T⁻¹*S*T⁻¹ := by decide
  have ss : ρ S * ρ S = ρ S * 1 := by simpa [period] using congrArg ρ relation
  have s : ρ S = 1 := mul_left_cancel ss
  have all : (⊤ : Subgroup SL(2,ℤ)) ≤ ρ.ker := by
    rw [←SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
    rintro g (rfl|h)
    · exact s
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact period
  exact le_trans le_top all

end CatLib.CongruenceProjection
