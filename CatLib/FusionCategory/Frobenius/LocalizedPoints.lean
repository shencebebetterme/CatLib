/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:20:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureNormalization

/-! # Localizing the normalization at a geometric point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Mixed
variable {S L K E : Type} [CommRing S] [Field L] [Field K] [Field E] {p : ℕ} {j : S →+* K}

/-- A point extended through integral elements with denominators
nonzero at the point. Here the target is algebraically closed. -/
structure LocalPoint (j : S →+* K) (u : S →+* E) (p : ℕ) where
  A : Subring K
  value : A →+* E
  closed : ∀ x : K, IsIntegral A x → x ∈ A
  contains : ∀ a, j a ∈ A
  extends_point : ∀ a, value ⟨_,contains a⟩ = u a
  inverse : ∀ a, u a ≠ 0 → (j a)⁻¹ ∈ A
  clear : ∀ x ∈ A, ∃ (t : S), u t ≠ 0 ∧ ∃ (n : ℕ) (s : S), j s = (j t * x) ^ p ^ n

theorem PureExtension.local_point [IsAlgClosed E] (d : PureExtension j p) (u : S →+* E) :
    Nonempty (LocalPoint j u p) := by
  let I := RingHom.ker u
  have : I.IsPrime := RingHom.ker_isPrime u
  let B := Localization.AtPrime I
  have unit (x : I.primeCompl) : IsUnit (j x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff j d.inj).mpr
      (fun h => x.2 (h.symm ▸ Ideal.zero_mem _)))
  let r : B →+* K := IsLocalization.lift unit
  have eq (x) : r (algebraMap S B x) = j x := IsLocalization.lift_eq unit x
  have inj : Injective r := (IsLocalization.lift_injective_iff unit).mpr fun a b =>
    ⟨fun h => by rw [← eq,h,eq],fun h => congrArg _ (d.inj h)⟩
  have ok (x : I.primeCompl) : IsUnit (u x) := isUnit_iff_ne_zero.mpr
    (fun h => x.2 (RingHom.mem_ker.mpr h))
  let f : B →+* E := IsLocalization.lift ok
  let _ := j.toAlgebra
  let _ := r.toAlgebra
  have : IsScalarTower S B K := IsScalarTower.of_algebraMap_eq (fun x => (eq x).symm)
  let D := integralClosure B K
  obtain ⟨w,h⟩ := extend_to_integral (S := D)
    (fun a b t => inj (show r a = r b from congrArg (fun x : D => x.val) t)) f
  have mem (a) : j a ∈ D := by rw [← eq]; exact isIntegral_algebraMap (R := B) (x := algebraMap S B a)
  refine ⟨D.toSubring,w,fun x m => isIntegral_trans (R := B) (A := D) x m,mem,
    fun a => ?_,fun a n => ?_,fun x m => ?_⟩
  · exact (congrArg w (show (⟨_,mem a⟩ : D) = algebraMap B D (algebraMap S B a)
      from Subtype.ext (eq a).symm)).trans
      ((h _).trans (IsLocalization.lift_eq ok a))
  · have t : a ∈ I.primeCompl := fun v => n (RingHom.mem_ker.mp v)
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units B (⟨a,t⟩ : I.primeCompl))
    have e : j a * r b = 1 := by rw [← eq,← map_mul,hb,map_one]
    rw [inv_eq_of_mul_eq_one_right e]
    exact isIntegral_algebraMap (R := B) (x := b)
  obtain ⟨t,i⟩ := (show IsIntegral B x from m).exists_multiple_integral_of_isLocalization I.primeCompl x
  change IsIntegral S (t.val • x) at i
  rw [Algebra.smul_def] at i
  exact ⟨t, (ok t).ne_zero,d.integral _ i⟩

namespace LocalPoint

variable {u : S →+* E} (a : LocalPoint j u p)

def i : S →+* a.A := j.codRestrict _ a.contains

theorem at_base (s) : a.value (a.i s) = u s := a.extends_point s

theorem equivariant [ExpChar E p] (g : K ≃+* K) (t : E ≃+* E)
    (h : ∀ s, ∃ s', j s' = g (j s) ∧ u s' = t (u s))
    (x y : a.A) (r : y.val = g x.val) : a.value y = t (a.value x) := by
  obtain ⟨b,nz,n,c,q⟩ := a.clear _ x.2
  obtain ⟨b',eb,fb⟩ := h b
  obtain ⟨c',ec,fc⟩ := h c
  have e : a.i c = (a.i b * x) ^ p ^ n := Subtype.ext q
  have e' : a.i c' = (a.i b' * y) ^ p ^ n := Subtype.ext (show j c' = (j b' * y.val) ^ p ^ n by
    rw [ec,q,map_pow,map_mul,eb,r])
  have m := congrArg a.value e
  have m' := congrArg a.value e'
  rw [map_pow,map_mul,a.at_base,a.at_base] at m m'
  rw [fc,fb,m,map_pow,map_mul] at m'
  exact mul_left_cancel₀ ((map_ne_zero_iff _ t.injective).mpr nz)
    (iterateFrobenius_inj E p n m'.symm)

end LocalPoint

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
