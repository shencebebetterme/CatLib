/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:43:38 +08:00
-/
module

public import CatLib.Models.SlTwo.E7Recoupling
public import CatLib.FusionCategory.FusionChannels.SupportedProduct

/-! # The associative multiplication for E₇

Write the underlying object as the sum of the vacuum, weight eight
and the highest weight. Normalize the multiplication by the highest
weight to one. On the square of weight eight the two outer channels
have the same coefficient and the middle channel has coefficient one.
All trees other than the central block have at most one nonzero path.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E7
open FusionChannels Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "N" => channels 16

def scale : ℝ := Real.sqrt dim / (dim-2)

theorem scale_ne : scale ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr dim_pos).ne' dim_ne

/-- The exponent of the common outer coefficient on each supported channel. -/
def exponent (a b c : I) : Option ℕ :=
  if a ∈ support ∧ b ∈ support ∧ c ∈ support ∧ (N).allows a b c then
    some (if a=8 ∧ b=8 ∧ c≠8 then 1 else 0)
  else none

def eval : Option ℕ → ℂ
  | none => 0
  | some n => (scale : ℂ)^n

def product : (N).Multiplication ℂ where
  supp := support
  vacuum := by decide
  m a b c := eval (exponent a b c)
  support := by
    intro a b c h
    by_contra ne
    exact h (by simp [exponent,ne,eval])
  left := by
    intro a ha
    have e : exponent (N).unit a a = some 0 :=
      (by decide +kernel : ∀ i ∈ support, exponent (N).unit i i = some 0) a ha
    rw [e,eval,pow_zero]
  right := by
    intro a ha
    have e : exponent a (N).unit a = some 0 :=
      (by decide +kernel : ∀ i ∈ support, exponent i (N).unit i = some 0) a ha
    rw [e,eval,pow_zero]

local notation "m" => product.m
private def combine : Option ℕ → Option ℕ → Option ℕ
  | some i,some j => some (i+j)
  | _,_ => none

private theorem eval_mul (a b : Option ℕ) : eval (combine a b) = eval a * eval b := by
  cases a <;> cases b <;> simp [combine,eval,pow_add]

private def l (a b c d x : I) := combine (exponent a b x) (exponent x c d)
private def r (a b c d y : I) := combine (exponent b c y) (exponent a y d)

private theorem paths :
    ∀ a ∈ support, ∀ b ∈ support, ∀ c ∈ support, ∀ d ∈ support,
      (a,b,c,d) ≠ (8,8,8,8) →
      ∃ i ∈ support, ∃ j ∈ support, l a b c d i = r a b c d j ∧
      (∀ x ∈ support, x ≠ i → l a b c d x = none) ∧
      (∀ y ∈ support, y ≠ j → r a b c d y = none) := by
  decide +kernel

private theorem sparse {a b c d : I} (ha : a ∈ support) (hb : b ∈ support)
    (hc : c ∈ support) (hd : d ∈ support) (ne : (a,b,c,d) ≠ (8,8,8,8)) :
    ∃ i ∈ support, ∃ j ∈ support, m a b i * m i c d = m b c j * m a j d ∧
      (∀ x ∈ support, x ≠ i → m a b x * m x c d = 0) ∧
      (∀ y ∈ support, y ≠ j → m b c y * m a y d = 0) := by
  obtain ⟨i,hi,j,hj,v,t,u⟩ := paths a ha b hb c hc d hd ne
  refine ⟨i,hi,j,hj,?_,?_,?_⟩
  · exact (eval_mul _ _).symm.trans ((congrArg eval v).trans (eval_mul _ _))
  · intro x hx nx
    exact (eval_mul _ _).symm.trans (congrArg eval (t x hx nx))
  · intro y hy ny
    exact (eval_mul _ _).symm.trans (congrArg eval (u y hy ny))

private theorem central_products (i : I) (hi : i ∈ support) :
    m 8 8 i * m i 8 8 = ((if i=8 then 1 else scale : ℝ) : ℂ) ∧
    m 8 8 i * m 8 i 8 = ((if i=8 then 1 else scale : ℝ) : ℂ) := by
  have h : l 8 8 8 8 i = some (if i=8 then 0 else 1) ∧
      r 8 8 8 8 i = some (if i=8 then 0 else 1) :=
    (by decide +kernel : ∀ i ∈ support, l 8 8 8 8 i = some (if i=8 then 0 else 1) ∧
      r 8 8 8 8 i = some (if i=8 then 0 else 1)) i hi
  have t : eval (some (if i=8 then 0 else 1)) = ((if i=8 then 1 else scale : ℝ) : ℂ) := by
    split <;> simp [eval]
  exact ⟨(eval_mul _ _).symm.trans ((congrArg eval h.1).trans t),
    (eval_mul _ _).symm.trans ((congrArg eval h.2).trans t)⟩

private theorem norm_eq (a : I) (ha : a ∈ support) (b : I) (hb : b ∈ support)
    (c : I) (hc : c ∈ support) (d : I) (hd : d ∈ support) :
    ∑ x ∈ support, Complex.normSq (m a b x * m x c d) =
      ∑ y ∈ support, Complex.normSq (m b c y * m a y d) := by
  by_cases e : (a,b,c,d) = (8,8,8,8)
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using e
    exact sum_congr rfl fun i hi => congrArg Complex.normSq
      ((central_products i hi).1.trans (central_products i hi).2.symm)
  obtain ⟨i,hi,j,hj,v,t,u⟩ := sparse ha hb hc hd e
  rw [sum_eq_single_of_mem i hi (fun x hx nx => by rw [t x hx nx,map_zero]),
    sum_eq_single_of_mem j hj (fun y hy ny => by rw [u y hy ny,map_zero]),v]

private theorem central_vector (x : I) (hx : x ∈ support) :
    m 8 8 x * m x 8 8 = ∑ y ∈ support, racahF 16 8 8 8 8 x y * (m 8 8 y * m 8 y 8) := by
  rw [(central_products x hx).1,support,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [(central_products 0 (by decide)).2,(central_products 8 (by decide)).2,
    (central_products 16 (by decide)).2,central_entry x 0 hx (by decide),
    central_entry x 8 hx (by decide),central_entry x 16 hx (by decide)]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  have d := dim_pos
  have e := dim_ne
  by_cases b : x = 8
  · subst x
    norm_num [scale]
    field_simp
    nlinarith [Real.sq_sqrt d.le]
  · norm_num [b,scale]
    field_simp
    ring

theorem assoc : product.Associative (data 16).recoupling := by
  apply product.associative_of_support (data 16).recoupling (racahF_real 16) norm_eq
  intro a ha b hb c hc d hd x hx nz
  by_cases e : (a,b,c,d) = (8,8,8,8)
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using e
    exact central_vector x hx
  obtain ⟨i,hi,j,hj,v,t,u⟩ := sparse ha hb hc hd e
  have w : x = i := by_contra fun ne => nz (t x hx ne)
  subst x
  have q := v ▸ nz
  have eq : (data 16).recoupling.F a b c d i j = 1 :=
    sparse_entry ha hb hc hd hi hj e (product.support (left_ne_zero_of_mul nz)).2.2.2
      (product.support (right_ne_zero_of_mul nz)).2.2.2
      (product.support (left_ne_zero_of_mul q)).2.2.2
      (product.support (right_ne_zero_of_mul q)).2.2.2
  rw [sum_eq_single_of_mem j (show j ∈ product.supp from hj),eq,one_mul,v]
  intro y hy n
  rw [u y hy n,mul_zero]

end CatLib.SlTwo.SU2.E7
