/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:32:12 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Gauss
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic

/-! # Splitting a cyclic summand by a primitive diagonal pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

open IsSymmetricBicharacter

def restrict (U : AddSubgroup A) (a b : U) := χ a.val b.val

instance [IsSymmetricBicharacter χ] (U : AddSubgroup A) : IsSymmetricBicharacter (restrict χ U) where
  map_add_left _ _ _ := map_add_left (χ := χ) ..
  map_add_right _ _ _ := map_add_right (χ := χ) ..
  symm _ _ := IsSymmetricBicharacter.symm (χ := χ) ..

variable [IsNondegenerateBicharacter χ] (x : A) {n : ℕ} [NeZero n]
    (kill : n • x = 0) (prim : orderOf (χ x x) = n)

def perp : AddSubgroup A where
  carrier := {a | χ x a = 1}
  zero_mem' := map_zero_right (χ := χ) _
  add_mem' := fun {a b} ha hb => (map_add_right (χ := χ) x a b).trans
    (by rw [show χ x a = 1 from ha,show χ x b = 1 from hb,one_mul])
  neg_mem' := fun {a} ha => (map_neg_right (χ := χ) x a).trans
    (by rw [show χ x a = 1 from ha,inv_one])

def splitMap (kill : n • x = 0) : ZMod n × perp χ x →+ A where
  toFun z := z.1.val • x + z.2.val
  map_zero' := by simp
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    have mod (j : ℕ) : (j % n) • x = j • x := by
      conv_rhs => rw [← Nat.mod_add_div j n,add_smul,mul_comm n,mul_smul,kill,smul_zero,add_zero]
    simp only [Prod.fst_add,Prod.snd_add,ZMod.val_add,mod,add_smul,AddSubgroup.coe_add]
    abel

include prim kill in
theorem split_bijective : Function.Bijective (splitMap χ x kill) := by
  have h : IsPrimitiveRoot (χ x x) n := IsPrimitiveRoot.iff_orderOf.mpr prim
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ e
    change a.val • x + b.val = 0 at e
    have u := congrArg (χ x) e
    rw [map_add_right (χ := χ),nsmul_right χ,show χ x b.val = 1 from b.property,mul_one,
      map_zero_right (χ := χ)] at u
    have t : a.val = 0 := Classical.byContradiction fun ha => h.pow_ne_one_of_pos_of_lt ha a.val_lt u
    rw [t,zero_smul,zero_add] at e
    exact Prod.ext (by simpa [t] using (ZMod.natCast_zmod_val a).symm) (Subtype.ext e)
  · intro y
    have v : χ x y ^ n = 1 := by rw [← nsmul_left χ,kill,map_zero_left (χ := χ)]
    have h' : IsPrimitiveRoot (χ x x : ℂ) n := by
      refine ⟨by rw [← Units.val_pow_eq_pow_val,h.pow_eq_one,Units.val_one],fun i e => ?_⟩
      exact h.dvd_of_pow_eq_one i (Units.ext (by rw [Units.val_pow_eq_pow_val,e,Units.val_one]))
    obtain ⟨j,hj,he⟩ := h'.eq_pow_of_pow_eq_one (ξ := (χ x y : ℂ))
      (by rw [← Units.val_pow_eq_pow_val,v,Units.val_one])
    have m : y - j • x ∈ perp χ x := by
      change χ x _ = 1
      rw [map_sub_right (χ := χ),nsmul_right χ,show χ x x ^ j = χ x y from
        Units.ext (by rw [Units.val_pow_eq_pow_val,he]),mul_inv_cancel]
    exact ⟨(j,⟨_,m⟩),by simp [splitMap,ZMod.val_natCast,Nat.mod_eq_of_lt hj]⟩

def splitting (kill : n • x = 0) (prim : orderOf (χ x x) = n) :
    ZMod n × perp χ x ≃+ A := AddEquiv.ofBijective _ (split_bijective χ x kill prim)

include prim kill

theorem pairing_split (a b : ZMod n × perp χ x) :
    χ (splitting χ x kill prim a) (splitting χ x kill prim b) =
      (χ x x ^ b.1.val) ^ a.1.val * restrict χ (perp χ x) a.2 b.2 := by
  change χ (a.1.val • x + a.2.val) (b.1.val • x + b.2.val) = _
  rw [map_add_left (χ := χ),nsmul_left χ,map_add_right (χ := χ),nsmul_right χ,
    show χ x b.2.val = 1 from b.2.property,mul_one,map_add_right (χ := χ),
    nsmul_right χ, IsSymmetricBicharacter.symm (χ := χ) a.2.val x,
    show χ x a.2.val = 1 from a.2.property,one_pow,one_mul]
  rfl

theorem perp_nondegenerate : IsNondegenerateBicharacter (restrict χ (perp χ x)) where
  eq_zero_of_forall_eq_one a e := by
    apply Subtype.ext
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
    intro y
    obtain ⟨⟨i,b⟩,rfl⟩ := (splitting χ x kill prim).surjective y
    change χ a.val (i.val • x + b.val) = 1
    rw [map_add_right (χ := χ),nsmul_right χ,IsSymmetricBicharacter.symm (χ := χ) a.val x,
      show χ x a.val = 1 from a.property,one_pow,one_mul]
    exact e b

variable [Fintype A]

theorem moment_split (j : ℕ) :
    moment χ j = (∑ i : ZMod n, (((χ x x : ℂ) ^ i.val) ^ i.val) ^ j) *
      moment (restrict χ (perp χ x)) j := by
  unfold moment gauss
  rw [← (splitting χ x kill prim).toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (χ (splitting χ x kill prim (i,b)) (splitting χ x kill prim (i,b)) : ℂ) ^ j = _
  rw [pairing_split χ x kill prim (i,b) (i,b),Units.val_mul,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,mul_pow]

end CatLib.Bicharacter
