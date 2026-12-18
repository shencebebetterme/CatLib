/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:52:26 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Pure
public import CatLib.GroupTheory.FiniteAssociators

/-! # Monomial actions and their pure braid periods -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {A W G H : Type*} [CommGroup A] [Group G] [Group H] {n : ℕ}

def scale (a : A) (v : W × A) := (v.1, a * v.2)

/-- The full monomial group on W with entries in A, acting on the nonzero
coordinate vectors with coefficient in A. -/
def monomial (W A : Type*) [CommGroup A] : Subgroup (Equiv.Perm (W × A)) where
  carrier := {e | ∀ a v, e (scale a v) = scale a (e v)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro e f he hf a v
    rw [Equiv.Perm.mul_apply,hf,he]; rfl
  inv_mem' := by
    intro e he a v
    apply e.injective
    rw [he,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,mul_inv_cancel]
    rfl

variable (f : Fin (n-1) → Word G n → A)

def signedStep (i : Fin (n-1)) : monomial (Word G n) A :=
  ⟨{ toFun := fun v => (step G i v.1,v.2 * f i v.1)
     invFun := fun v => ((step G i).symm v.1,v.2 / f i ((step G i).symm v.1))
     left_inv := by intro v; simp
     right_inv := by intro v; simp },
     fun a v => Prod.ext rfl (mul_assoc ..)⟩

def model : Script n →* monomial (Word G n) A := FreeGroup.lift (signedStep f)

theorem model_of (i : Fin (n-1)) (w : Word G n) (z : A) :
    (model f (.of i)).val (w,z) = (step G i w,z * f i w) := by
  rw [model,FreeGroup.lift_apply_of]; rfl

theorem model_fst (b : Script n) (v : Word G n × A) :
    ((model f b).val v).1 = run G n b v.1 := by
  induction b using FreeGroup.induction_on generalizing v with
  | one => simp
  | of i => rw [run_of,model,FreeGroup.lift_apply_of]; rfl
  | inv_of i ih =>
    apply (run G n (.of i)).injective
    rw [← ih,map_inv,map_inv,Subgroup.coe_inv,← Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply,mul_inv_cancel,mul_inv_cancel]; rfl
  | mul a b ha hb =>
    rw [map_mul,map_mul,Subgroup.coe_mul,Equiv.Perm.mul_apply,ha,hb,Equiv.Perm.mul_apply]

theorem run_eq_one (b : Script n) (h : model f b = 1) : run G n b = 1 := by
  apply Equiv.ext; intro w
  have e := model_fst f b (w,1)
  rw [h] at e
  exact e.symm

theorem model_period (b : Script n) (h : run G n b = 1) {l : ℕ} (hl : ∀ a : A, a^l = 1) :
    model f (b^l) = 1 := by
  rw [map_pow]
  apply Subtype.ext; apply Equiv.ext
  rintro ⟨w,z⟩
  let a := ((model f b).val (w,1)).2
  have e (t : A) : (model f b).val (w,t) = (w,t*a) := by
    have ht := (model f b).property t (w,1)
    simpa only [scale,mul_one,model_fst,h,Equiv.Perm.one_apply] using ht
  have iter (m : ℕ) : (model f b ^ m).val (w,z) = (w,z*a^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Subgroup.coe_mul,Equiv.Perm.mul_apply,ih,e,mul_assoc,pow_succ]
  rw [iter,hl,mul_one]
  rfl

abbrev Root (k G : Type*) [Field k] [Fintype G] := rootsOfUnity (Fintype.card G) k

theorem model_pure_period {k : Type*} [Field k] [Fintype G]
    (φ : Fin (n-1) → Word G n → Root k G)
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G) (b : Script n) (hb : ends n b = 1) :
    ∃ m : ℕ, model φ (b ^ (p^m)) = 1 := by
  obtain ⟨m,hm⟩ := pure_period hp b hb
  obtain ⟨l,hl⟩ := hp.exists_card_eq
  refine ⟨m+l,?_⟩
  rw [pow_add,← hl,Nat.card_eq_fintype_card,pow_mul]
  exact model_period φ _ hm fun a => Subtype.ext a.property

end CatLib.TwistedBraid
