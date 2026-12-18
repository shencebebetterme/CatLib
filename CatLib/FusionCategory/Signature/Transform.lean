/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:10:57 +08:00
-/
module

public import CatLib.Modular.SignedCongruence
public import Mathlib.GroupTheory.Torsion

/-! # Reconstruction of higher central charges and the normalization in Remark 4.7 -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev Aut := ℂ ≃+* ℂ
abbrev Roots := CommGroup.torsion ℂˣ
abbrev Pair := Roots × (Aut → ℤˣ)

def scalar (x : Roots) : ℂ := x.val.val

theorem scalar_injective : Function.Injective scalar := fun _ _ e => Subtype.ext (Units.ext e)

@[simp] theorem scalar_one : scalar 1 = 1 := rfl
@[simp] theorem scalar_mul (a b : Roots) : scalar (a*b) = scalar a * scalar b := rfl
theorem scalar_ne (a : Roots) : scalar a ≠ 0 := a.val.ne_zero

theorem scalar_fin (x : Roots) : IsOfFinOrder (scalar x) := by
  obtain ⟨n,hn,e⟩ := (show IsOfFinOrder x.val from x.property).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Units.val e⟩

def ofFin {x : ℂ} (h : IsOfFinOrder x) : Roots := by
  refine ⟨h.unit,show IsOfFinOrder h.unit from ?_⟩
  obtain ⟨n,hn,e⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Units.ext e⟩

@[simp] theorem scalar_ofFin {x : ℂ} (h : IsOfFinOrder x) : scalar (ofFin h) = x := rfl

theorem cube_action (σ : Aut) {x : ℂ} (h : x^3 = 1) : σ x = σ.symm x := by
  obtain ⟨a,_,⟨k,e⟩,act⟩ := CubicMultiplier.residue σ 3
  apply σ.injective
  rw [σ.apply_symm_apply,act _ h,map_pow,act _ h,← pow_mul,← sq,e,pow_add,pow_one,
    show 12*k = 3*(4*k) by ring,pow_mul,h,one_pow,mul_one]

def expression (p : Pair) (γ : ℂ) (σ : Aut) :=
  (((p.2 σ.symm : ℤ) : ℂ)) * σ.symm (scalar p.1) * (σ γ / σ.symm γ)

theorem independent (p : Pair) (σ : Aut) {a b : ℂ}
    (ha : a^3 = scalar p.1) (hb : b^3 = scalar p.1) :
    expression p a σ = expression p b σ := by
  have ea : a ≠ 0 := by intro e; exact scalar_ne p.1 (by rw [← ha,e];norm_num)
  have eb : b ≠ 0 := by intro e; exact scalar_ne p.1 (by rw [← hb,e];norm_num)
  have key := cube_action σ (x := a/b) (by rw [div_pow,ha,hb,div_self (scalar_ne _)])
  rw [map_div₀,map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr eb)
    ((map_ne_zero σ.symm).mpr eb)] at key
  unfold expression
  congr 1
  rw [div_eq_div_iff ((map_ne_zero σ.symm).mpr ea) ((map_ne_zero σ.symm).mpr eb),key,mul_comm]

theorem expression_fin (p : Pair) (σ : Aut) {a : ℂ} (ha : a^3 = scalar p.1) :
    IsOfFinOrder (expression p a σ) := by
  have h : IsOfFinOrder a := IsOfFinOrder.of_pow (ha.symm ▸ scalar_fin _) (by decide : 3 ≠ (0:ℕ))
  have map (τ : Aut) {x : ℂ} (hx : IsOfFinOrder x) : IsOfFinOrder (τ x) := by
    obtain ⟨n,hn,e⟩ := hx.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,e,map_one]⟩
  have s : IsOfFinOrder (((p.2 σ.symm : ℤ) : ℂ)) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,?_⟩
    rcases Int.units_eq_one_or (p.2 σ.symm) with e|e <;> simp [e]
  unfold expression
  rw [div_eq_mul_inv]
  apply (s.mul (map _ (scalar_fin _))).mul
  apply (map σ h).mul
  obtain ⟨n,hn,e⟩ := (map σ.symm h).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [inv_pow,e,inv_one]⟩

def transformFn (p : Pair) (σ : Aut) : Roots :=
  ofFin (expression_fin p σ (IsAlgClosed.exists_pow_nat_eq (scalar p.1)
    (by decide : 0 < (3:ℕ))).choose_spec)

private theorem transformFn_eq (p : Pair) (σ : Aut) {a : ℂ} (ha : a^3 = scalar p.1) :
    scalar (transformFn p σ) = expression p a σ :=
  independent p σ (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < (3:ℕ))).choose_spec ha

def transform : Pair →* (Aut → Roots) where
  toFun := transformFn
  map_one' := by
    funext σ
    apply scalar_injective
    rw [transformFn_eq _ _ (a := 1) (by simp)]
    simp [expression]
  map_mul' p q := by
    funext σ
    apply scalar_injective
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (scalar p.1) (by decide : 0 < (3:ℕ))
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (scalar q.1) (by decide : 0 < (3:ℕ))
    rw [Pi.mul_apply,scalar_mul,transformFn_eq p σ ha,transformFn_eq q σ hb,
      transformFn_eq _ _ (a := a*b) (by rw [mul_pow,ha,hb];rfl)]
    simp only [expression,Prod.snd_mul,Prod.fst_mul,Pi.mul_apply,Units.val_mul,Int.cast_mul,
      scalar_mul,map_mul,div_eq_mul_inv,mul_inv_rev]
    ring

theorem transform_eq (p : Pair) (σ : Aut) {a : ℂ} (ha : a^3 = scalar p.1) :
    scalar (transform p σ) = expression p a σ := transformFn_eq p σ ha

/-- The literal domain in Remark 4.7 admits the constant negative signature. -/
theorem transform_not_injective : ¬ Function.Injective transform := by
  let x := ofFin (x := -1) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩)
  let p : Pair := (x,fun _ => -1)
  have e : transform p = transform 1 := by
    rw [map_one]
    funext σ
    apply scalar_injective
    rw [transform_eq _ _ (a := -1) (by norm_num [p,x])]
    simp [expression,p,x]
  intro h
  have := congrArg (fun q : Pair => scalar q.1) (h e)
  norm_num [p,x] at this

/-- The identity value recovers the ordinary charge for normalized signatures. -/
theorem transform_id (p : Pair) (hp : p.2 (RingEquiv.refl ℂ) = 1) :
    transform p (RingEquiv.refl ℂ) = p.1 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (scalar p.1) (by decide : 0 < (3:ℕ))
  have ea : a ≠ 0 := by intro e; exact scalar_ne p.1 (by rw [← ha,e];norm_num)
  apply scalar_injective
  rw [transform_eq p _ ha]
  simp [expression, hp,ea]

theorem transform_injOn : Set.InjOn transform {p : Pair | p.2 (RingEquiv.refl ℂ) = 1} := by
  intro p hp q hq h
  have e := (transform_id p hp).symm.trans
    ((congrFun h (RingEquiv.refl ℂ)).trans (transform_id q hq))
  refine Prod.ext e (funext fun σ => Units.ext (Int.cast_injective (α := ℂ) ?_))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (scalar p.1) (by decide : 0 < (3:ℕ))
  have ea : a ≠ 0 := by intro z; exact scalar_ne p.1 (by rw [← ha,z];norm_num)
  have t := congrArg scalar (congrFun h σ.symm)
  rw [transform_eq p _ ha,transform_eq q _ (ha.trans (congrArg scalar e))] at t
  simp only [expression, RingEquiv.symm_symm,e] at t
  exact mul_right_cancel₀ ((map_ne_zero σ).mpr (scalar_ne _)) (mul_right_cancel₀
    (div_ne_zero ((map_ne_zero σ.symm).mpr ea) ((map_ne_zero σ).mpr ea)) t)

end CatLib.Signature
