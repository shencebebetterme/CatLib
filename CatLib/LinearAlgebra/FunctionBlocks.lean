/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:32:08 +08:00
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fintype.Sets

/-! # Coordinates for a finite algebra of functions

A subspace closed under pointwise multiplication consists of all
functions constant on its nonzero evaluation classes and vanishing
at the remaining points. Interpolation works even if the subspace
does not contain the constant function one.
-/

@[expose] public section
noncomputable section
namespace CatLib.FunctionBlocks
open scoped Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {I K : Type*} [Field K] (S : Submodule K (I → K))

def eval (i : I) : S → K := fun x => x.val i

def Index := {φ : S → K // φ ∈ Set.range (eval S) ∧ φ ≠ 0}

instance [Finite I] : Fintype (Index S) :=
  ((Set.finite_range (eval S)).subset (t := {φ | φ ∈ Set.range (eval S) ∧ φ ≠ 0})
    (fun _ h => h.1)).fintype

def rep (j : Index S) : I := j.property.1.choose

theorem rep_eval (j : Index S) : eval S (rep S j) = j.val := j.property.1.choose_spec

def encode : S →ₗ[K] (Index S → K) where
  toFun x j := x.val (rep S j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem encode_apply (x : S) (j : Index S) : encode S x j = j.val x :=
  congrFun (rep_eval S j) x

def block {i : I} (h : eval S i ≠ 0) : Index S := ⟨_,⟨i,rfl⟩,h⟩

theorem encode_injective : Function.Injective (encode S) := by
  intro x y e
  ext i
  change eval S i x = eval S i y
  by_cases h : eval S i = 0
  · rw [h]; rfl
  have t := congrFun e (block S h)
  rw [encode_apply,encode_apply] at t
  exact t

variable {S}
def Closed (S : Submodule K (I → K)) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x*y ∈ S

variable (h : Closed S)
include h

/-- Multiply by linear factors to kill successive evaluation classes. -/
theorem interpolate (j : Index S) (s : Finset (Index S)) :
    ∃ x : S, encode S x j = 1 ∧ ∀ k ∈ s, k ≠ j → encode S x k = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨y,n⟩ := Function.ne_iff.mp j.property.2
    have p : encode S y j ≠ 0 := by rw [encode_apply]; exact n
    refine ⟨(encode S y j)⁻¹ • y,?_,by simp⟩
    rw [map_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ p]
  | @insert k s _ ih =>
    obtain ⟨x,hx,p⟩ := ih
    by_cases e : k = j
    · refine ⟨x,hx,?_⟩
      simpa [e] using p
    obtain ⟨y,a⟩ := Function.ne_iff.mp (show j.val ≠ k.val from
      fun t => e (Subtype.ext t.symm))
    let c := encode S y j - encode S y k
    have n : c ≠ 0 := by
      unfold c
      rw [sub_ne_zero,encode_apply,encode_apply]
      exact a
    let z : S := ⟨x.val * y.val,h x.property y.property⟩
    let v := c⁻¹ • (z - encode S y k • x)
    have eq (i) : encode S v i =
        c⁻¹ * ((encode S y i - encode S y k) * encode S x i) := by
      simp only [v,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [show encode S z i = encode S x i * encode S y i from rfl,sub_mul,mul_comm
        (encode S y i)]
    refine ⟨v,by rw [eq,hx,mul_one]; exact inv_mul_cancel₀ n,?_⟩
    intro i hi d
    rcases mem_insert.mp hi with rfl|u
    · rw [eq,sub_self,zero_mul,mul_zero]
    rw [eq,p i u d,mul_zero,mul_zero]

variable [Fintype I]

theorem encode_surjective : Function.Surjective (encode S) := by
  intro f
  choose x u t using fun j => interpolate h j univ
  refine ⟨∑ j, f j • x j,?_⟩
  ext i
  rw [map_sum,sum_apply,sum_eq_single i]
  · rw [map_smul,Pi.smul_apply,u,smul_eq_mul,mul_one]
  · intro j _ n
    rw [map_smul,Pi.smul_apply,t j i (mem_univ _) n.symm,smul_zero]
  simp

def coordinates : S ≃ₗ[K] (Index S → K) :=
  LinearEquiv.ofBijective (encode S) ⟨encode_injective S,encode_surjective h⟩

def decode : (Index S → K) →ₗ[K] (I → K) :=
  S.subtype.comp (coordinates h).symm.toLinearMap

theorem decode_rep (f : Index S → K) (j : Index S) :
    decode h f (rep S j) = f j :=
  congrFun ((coordinates h).apply_symm_apply f) j

theorem decode_mem (f : Index S → K) : decode h f ∈ S := ((coordinates h).symm f).property

theorem decode_encode (x : S) : decode h (encode S x) = x.val :=
  congrArg Subtype.val ((coordinates h).symm_apply_apply x)

theorem decode_injective : Function.Injective (decode h) :=
  S.subtype_injective.comp (coordinates h).symm.injective

theorem decode_zero (f : Index S → K) {i : I} (a : eval S i = 0) : decode h f i = 0 :=
  congrFun a ((coordinates h).symm f)

theorem decode_eval (f : Index S → K) {i : I} (a : eval S i ≠ 0) :
    decode h f i = f (block S a) := by
  rw [← decode_rep h f (block S a)]
  exact (congrFun (rep_eval S (block S a)) ((coordinates h).symm f)).symm

theorem decode_mul (f g : Index S → K) : decode h (f*g) = decode h f * decode h g := by
  ext i
  by_cases a : eval S i = 0
  · rw [decode_zero h _ a,Pi.mul_apply,decode_zero h _ a,zero_mul]
  rw [decode_eval h _ a,Pi.mul_apply,Pi.mul_apply,decode_eval h _ a,decode_eval h _ a]

end CatLib.FunctionBlocks
