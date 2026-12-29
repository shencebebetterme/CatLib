/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:39:33 +08:00
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # All roots of unity along a field embedding

An embedding of an algebraically closed field induces one multiplicative
bijection on all roots of unity, so powers and primitive orders can be
compared simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.TorsionRoots

variable {K L : Type*} [Field K] [Field L]

/-- A root of unity lifts through the algebraically closed subfield. -/
theorem lift [IsAlgClosed K] (f : K →+* L) {x : L} (h : IsOfFinOrder x) :
    ∃ z : Kˣ, f (z : K) = x := by
  let := f.toAlgebra
  obtain ⟨n,p,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have t : IsIntegral K x := IsIntegral.of_pow p (by rw [e];exact isIntegral_one)
  obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K)).2
    (⟨x,t⟩ : integralClosure K L)
  have a : f z = x := congrArg Subtype.val hz
  exact ⟨Units.mk0 z (fun u => h.isUnit.ne_zero (a.symm.trans (by rw [u,map_zero]))),a⟩

theorem mem_iff (f : K →+* L) {z : K} :
    IsOfFinOrder (f z) ↔ IsOfFinOrder z := by
  rw [isOfFinOrder_iff_pow_eq_one,isOfFinOrder_iff_pow_eq_one]
  simp only [← map_pow,map_eq_one_iff _ f.injective]

/-- The homomorphism on roots of unity induced by a field embedding. -/
def map (f : K →+* L) : CommMonoid.torsion K →* CommMonoid.torsion L where
  toFun x := ⟨f x.val,(mem_iff f).mpr x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

def equiv [IsAlgClosed K] (f : K →+* L) : CommMonoid.torsion K ≃* CommMonoid.torsion L :=
  MulEquiv.ofBijective (map f) (by
    refine ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)),?_⟩
    intro x
    obtain ⟨z,h⟩ := lift f (show IsOfFinOrder x.val from x.property)
    exact ⟨⟨z.val,(mem_iff f).mp (h.symm ▸ x.property)⟩,Subtype.ext h⟩)

@[simp] theorem equiv_apply [IsAlgClosed K] (f : K →+* L) (x : CommMonoid.torsion K) :
    (equiv f x).val = f x.val := rfl

@[simp] theorem equiv_symm_apply [IsAlgClosed K] (f : K →+* L) (y : CommMonoid.torsion L) :
    f ((equiv f).symm y).val = y.val :=
  congrArg Subtype.val ((equiv f).apply_symm_apply y)

variable (e : CommMonoid.torsion K ≃* CommMonoid.torsion L) {n : ℕ}

theorem primitive_iff (x : CommMonoid.torsion K) :
    IsPrimitiveRoot (e x).val n ↔ IsPrimitiveRoot x.val n := by
  have a (y : CommMonoid.torsion L) : IsPrimitiveRoot y.val n ↔ IsPrimitiveRoot y n :=
    IsPrimitiveRoot.map_iff_of_injective (f:=(CommMonoid.torsion L).subtype) Subtype.val_injective
  have b : IsPrimitiveRoot x.val n ↔ IsPrimitiveRoot x n :=
    IsPrimitiveRoot.map_iff_of_injective (f:=(CommMonoid.torsion K).subtype) Subtype.val_injective
  exact (a _).trans ((IsPrimitiveRoot.map_iff_of_injective (f:=e) e.injective).trans b.symm)

def ofPrimitive (pos : 0 < n) (x : {z : K // IsPrimitiveRoot z n}) : CommMonoid.torsion K :=
  ⟨x.val,isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,x.property.pow_eq_one⟩⟩

/-- Restriction to the roots of a specified positive order. -/
def primitiveEquiv (pos : 0 < n) :
    {z : K // IsPrimitiveRoot z n} ≃ {z : L // IsPrimitiveRoot z n} where
  toFun x := ⟨_,(primitive_iff e (ofPrimitive pos x)).mpr x.property⟩
  invFun y := ⟨_,(primitive_iff e.symm (ofPrimitive pos y)).mpr y.property⟩
  left_inv x := Subtype.ext (congrArg (fun x : CommMonoid.torsion K => x.val) (e.symm_apply_apply (ofPrimitive pos x)))
  right_inv y := Subtype.ext (congrArg (fun y : CommMonoid.torsion L => y.val) (e.apply_symm_apply (ofPrimitive pos y)))

theorem primitiveEquiv_val (pos : 0 < n) (x : {z : K // IsPrimitiveRoot z n}) :
    (primitiveEquiv e pos x).val = (e (ofPrimitive pos x)).val := rfl

theorem primitiveEquiv_inv (pos : 0 < n) (x : {z : K // IsPrimitiveRoot z n}) :
    (primitiveEquiv e pos ⟨x.val⁻¹,x.property.inv⟩).val =
      (primitiveEquiv e pos x).val⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ ((primitiveEquiv e pos x).property.ne_zero pos.ne')).mp
  have q : ofPrimitive pos (⟨x.val⁻¹,x.property.inv⟩ : {z : K // IsPrimitiveRoot z n}) *
      ofPrimitive pos x = 1 := Subtype.ext (inv_mul_cancel₀ (x.property.ne_zero pos.ne'))
  exact congrArg (fun z : CommMonoid.torsion L => z.val)
    ((map_mul e _ _).symm.trans ((congrArg e q).trans (map_one e)))

variable (K) {d : ℕ}

/-- Raising to a power coprime to the order permutes all primitive roots. -/
def primitivePower (gt : 1 < n) (h : d.Coprime n) :
    {z : K // IsPrimitiveRoot z n} ≃ {z : K // IsPrimitiveRoot z n} := by
  let j := (Nat.exists_mul_mod_eq_one_of_coprime h gt).choose
  have a : d * j % n = 1 := (Nat.exists_mul_mod_eq_one_of_coprime h gt).choose_spec.2
  have b : j.Coprime n := Nat.coprime_of_mul_modEq_one d (by
    rw [Nat.mul_comm j]
    exact a.trans (Nat.mod_eq_of_lt gt).symm)
  refine ⟨fun x => ⟨_,x.property.pow_of_coprime d h⟩,
    fun y => ⟨_,y.property.pow_of_coprime j b⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    change (x.val ^ d) ^ j = _
    rw [← pow_mul,← pow_mod_orderOf,← x.property.eq_orderOf,a,pow_one]
  intro y
  apply Subtype.ext
  change (y.val ^ j) ^ d = _
  rw [← pow_mul,Nat.mul_comm j,← pow_mod_orderOf,← y.property.eq_orderOf,a,pow_one]

@[simp] theorem primitivePower_val (gt : 1 < n) (h : d.Coprime n)
    (x : {z : K // IsPrimitiveRoot z n}) :
    (primitivePower K gt h x).val = x.val ^ d := rfl

end CatLib.TorsionRoots
