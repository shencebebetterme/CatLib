/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:30:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitFunctions

/-! # A dual basis for the trace pairing of a free finite action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace FreeAction

variable {A B G J : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] [Fintype J] {a b : J → B}

def Pair (G : Type) [Group G] [MulSemiringAction G B] (a b : J → B) : Prop :=
  ∀ g : G, ∑ i, a i * (g • b i) = if g = 1 then 1 else 0

theorem Pair.one (h : Pair G a b) : ∑ i, a i * b i = 1 := by simpa using h 1

theorem Pair.swap (h : Pair G a b) : Pair G b a := by
  intro g
  have u := congrArg (fun x : B => g • x) (h g⁻¹)
  rw [Finset.smul_sum] at u
  simp only [smul_mul',smul_inv_smul,inv_eq_one] at u
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _),u]
  split <;> simp

variable [Fintype G]

theorem sum_invariant (G : Type) [Group G] [MulSemiringAction G B] [Fintype G]
    (x : B) (g : G) : g • (∑ h : G, h • x) = ∑ h : G, h • x := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => (mul_smul g h x).symm

variable [IsGaloisGroup G A B] [FaithfulSMul A B]

def pairing (A G : Type) [CommRing A] [Algebra A B] [Group G] [Fintype G]
    [MulSemiringAction G B] [IsGaloisGroup G A B] (x : B) : A :=
  (Algebra.IsInvariant.isInvariant (A := A) _ (sum_invariant G x)).choose

omit [FaithfulSMul A B] in
theorem pairing_eq (A G : Type) [CommRing A] [Algebra A B] [Group G] [Fintype G]
    [MulSemiringAction G B] [IsGaloisGroup G A B] (x : B) :
    algebraMap A B (pairing A G x) = ∑ g : G, g • x :=
  (Algebra.IsInvariant.isInvariant (A := A) _ (sum_invariant G x)).choose_spec

def tr (A G : Type) [CommRing A] [Algebra A B] [Group G] [Fintype G]
    [MulSemiringAction G B] [IsGaloisGroup G A B] [FaithfulSMul A B] : B →ₗ[A] A where
  toFun := pairing A G
  map_add' x y := by
    apply FaithfulSMul.algebraMap_injective A B
    simp [pairing_eq,smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    apply FaithfulSMul.algebraMap_injective A B
    rw [pairing_eq,RingHom.id_apply,smul_eq_mul,map_mul,pairing_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [smul_comm,Algebra.smul_def]

theorem Pair.dual (h : Pair G a b) (x : B) :
    ∑ j, tr A G (b j*x) • a j = x := by
  simp only [tr,LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def,pairing_eq,Finset.sum_mul,
    smul_mul']
  rw [Finset.sum_comm]
  have e (g : G) : ∑ j, g • b j * g • x * a j =
      (if g = 1 then 1 else 0) * g • x := by
    rw [← h g,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  simp

theorem Pair.finite (h : Pair G a b) :
    Module.Finite A B ∧ Module.Projective A B := by
  let l : B →ₗ[A] J → A := LinearMap.pi fun j => (tr A G).comp (LinearMap.mulLeft A (b j))
  let q : (J → A) →ₗ[A] B := ∑ j, (LinearMap.proj j).smulRight (a j)
  have eq (x : B) : q (l x) = x := by
    simp only [q,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,l,
      LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    exact h.dual x
  exact ⟨Module.Finite.of_surjective q (fun x => ⟨l x,eq x⟩),
    Module.Projective.of_split l q (LinearMap.ext eq)⟩

end FreeAction

end CatLib.Frobenius.External.Companion.Specialization
