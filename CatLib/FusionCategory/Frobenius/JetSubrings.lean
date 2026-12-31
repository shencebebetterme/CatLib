/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:56:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcRepresentatives

/-! # Coefficients of truncated expansions in a subring -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

namespace Infinitesimal

open Polynomial Affine.Jets
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {q : ℕ}

theorem onto (q : ℕ) : Surjective (cut (E := A) q) := AdjoinRoot.mk_surjective

def changeRing (q : ℕ) (f : A →+* B) : Truncated A q →+* Truncated B q :=
  AdjoinRoot.map f _ _ (by simp)

theorem change_cut (q : ℕ) (f : A →+* B) (a : A[X]) :
    changeRing q f (cut q a) = cut q (a.map f) := by
  induction a using Polynomial.induction_on' with
  | add a b h t => rw [map_add,map_add,h,t,Polynomial.map_add,map_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,Polynomial.map_mul,map_C,
      Polynomial.map_pow,map_X,map_mul,map_pow,map_pow,map_pow]
    rw [show changeRing q f (cut q (C c)) = cut q (C (f c)) from AdjoinRoot.map_of ..,
      show changeRing q f (cut q X) = cut q X from AdjoinRoot.map_root ..]

theorem change_ct (q : ℕ) (f : A →+* B) (a : A) :
    changeRing q f (ct q a) = ct q (f a) := AdjoinRoot.map_of ..

theorem reduce_change (h : 0 < q) (f : A →+* B) (a : Truncated A q) :
    reduce h (changeRing q f a) = f (reduce h a) := by
  obtain ⟨a,rfl⟩ := onto q a
  rw [change_cut,reduce_cut,reduce_cut,← map_zero f,eval_map_apply]

theorem change_inj (q : ℕ) {f : A →+* B} (inj : Injective f) :
    Injective (changeRing q f) := by
  intro x y h
  obtain ⟨x,rfl⟩ := onto q x
  obtain ⟨y,rfl⟩ := onto q y
  rw [change_cut,change_cut] at h
  exact reflect_equality inj h

theorem change_comp (q : ℕ) (f : A →+* B) (g : B →+* E) :
    (changeRing q g).comp (changeRing q f) = changeRing q (g.comp f) := by
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := onto q x
  rw [RingHom.comp_apply,change_cut,change_cut,change_cut,Polynomial.map_map]

def jets (q : ℕ) (D : Subring A) : Subring (Truncated A q) :=
  (changeRing q D.subtype).range

variable {D : Subring A} {a : A[X]}

theorem cut_mem :
    cut q a ∈ jets q D ↔ ∀ i < q, a.coeff i ∈ D := by
  constructor
  · rintro ⟨b,h⟩ i hi
    obtain ⟨b,rfl⟩ := onto q b
    rw [change_cut] at h
    rw [← cut_eq.mp h i hi,coeff_map]
    exact Subtype.property _
  intro h
  let b : D[X] := ∑ i ∈ Finset.range q,
    monomial i (if w : i < q then (⟨_,h i w⟩ : D) else 0)
  refine ⟨cut q b,?_⟩
  rw [change_cut,cut_eq]
  intro i hi
  simp [coeff_map,b,coeff_monomial,hi]

theorem ct_mem {x : A} (m : x ∈ D) : ct q x ∈ jets q D :=
  ⟨ct q ⟨_,m⟩,change_ct ..⟩

theorem step : cut q X ∈ jets q D :=
  ⟨cut q X,by rw [change_cut,map_X]⟩

variable {w : Truncated A q}

theorem divide (h : 0 < q) {x y : Truncated A q} (mx : x ∈ jets q D) (my : y ∈ jets q D)
    {z : A} (mz : z ∈ D) (u : reduce h y * z = 1) (e : w * y = x) : w ∈ jets q D := by
  obtain ⟨a,rfl⟩ := mx
  obtain ⟨b,rfl⟩ := my
  rw [reduce_change] at u
  have unit : IsUnit (reduce h b) := IsUnit.of_mul_eq_one ⟨_,mz⟩ (Subtype.ext u)
  have nil : IsNilpotent (b - ct q (reduce h b)) :=
    ⟨q,nil_elem h (by rw [map_sub,reduce_ct,sub_self])⟩
  have t : IsUnit b := by
    simpa using nil.isUnit_add_left_of_commute (unit.map (ct q)) (Commute.all _ _)
  refine ⟨a * (t.unit⁻¹).val,?_⟩
  rw [map_mul,← e,mul_assoc,← map_mul,show b * (t.unit⁻¹).val = 1 from t.unit.val_inv,map_one,mul_one]

theorem preimage {p : A →+* E} {u : B →+* E} (inj : Injective u)
    (le : ∀ x, p x ∈ u.range) : ∃ v : A →+* B, ∀ x, u (v x) = p x := by
  let e := RingEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h),u.rangeRestrict_surjective⟩
  let a := p.codRestrict u.range le
  exact ⟨e.symm.toRingHom.comp a,fun x => congrArg Subtype.val (e.apply_symm_apply (a x))⟩

theorem restrict {f : B →+* A} (inj : Injective f) {τ : A →+* Truncated A q}
    (h : 0 < q) (r : ∀ x, reduce h (τ x) = x)
    (m : ∀ x, τ (f x) ∈ (changeRing q f).range) :
    ∃ t : B →+* Truncated B q,
      (∀ x, changeRing q f (t x) = τ (f x)) ∧ ∀ x, reduce h (t x) = x := by
  obtain ⟨t,e⟩ := preimage (p := τ.comp f) (change_inj q inj) m
  exact ⟨t,e,fun x => inj (by rw [← reduce_change,e,RingHom.comp_apply,r])⟩

end Infinitesimal

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
