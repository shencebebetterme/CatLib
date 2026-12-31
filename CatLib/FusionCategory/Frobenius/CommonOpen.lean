/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:25:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SectionCharts
public import CatLib.FusionCategory.Frobenius.RingSymmetries

/-! # The common open where all projective coordinates are nonzero -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {B R K k I : Type} [CommRing B] [CommRing R] [Field K] [Field k] [Algebra k K]
    {p : ℕ} {r : R →+* K} {e : B →+* R} {f : I → Rˣ} {U : I → Subring K}
    {T : I → I → Subring K} {D S : Subring R} {A : Atlas p r f U T} {x y : R} {m d : ℕ}

def unscale (B D S : Subring R) : Subring R where
  carrier := {x | ∃ u : Rˣ, u.val ∈ B ∧ (u⁻¹).val ∈ D ∧ u.val ∈ S ∧ u.val*x ∈ S}
  one_mem' := ⟨1,by simp⟩
  zero_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro x y ⟨u,bu,du,su,m⟩ ⟨v,bv,dv,sv,n⟩
    refine ⟨u*v,B.mul_mem bu bv,by rw [mul_inv_rev]; exact D.mul_mem dv du,S.mul_mem su sv,?_⟩
    rw [Units.val_mul,mul_add,mul_right_comm, mul_assoc u.val v.val y]
    exact S.add_mem (S.mul_mem m sv) (S.mul_mem su n)
  neg_mem' := by
    rintro x ⟨u,bu,du,su,m⟩
    exact ⟨u,bu,du,su,by rw [mul_neg]; exact S.neg_mem m⟩
  mul_mem' := by
    rintro x y ⟨u,bu,du,su,m⟩ ⟨v,bv,dv,sv,n⟩
    exact ⟨u*v,B.mul_mem bu bv,by rw [mul_inv_rev]; exact D.mul_mem dv du,S.mul_mem su sv,
      by rw [Units.val_mul,mul_mul_mul_comm]; exact S.mul_mem m n⟩

def openBase (e : B →+* R) (f : I → Rˣ) : Subring R := ⨆ i, baseRing e f i

theorem base_open (e : B →+* R) (f : I → Rˣ) (i : I) : baseRing e f i ≤ openBase e f :=
  le_iSup _ i

namespace Atlas

variable (A : Atlas p r f U T)

def openRing : Subring R := ⨆ i, A.localRing i

theorem local_le (i : I) : A.localRing i ≤ A.openRing := le_iSup _ i

theorem clear (e : B →+* R) (i : I) (h : x ∈ A.openRing) :
    ∃ u : Rˣ, u.val ∈ baseRing e f i ∧ (u⁻¹).val ∈ openBase e f ∧
      u.val ∈ A.localRing i ∧ u.val*x ∈ A.localRing i := by
  suffices A.openRing ≤ unscale (baseRing e f i) (openBase e f) (A.localRing i) from this h
  apply iSup_le
  intro j y hy
  obtain ⟨n,hn⟩ := A.local_cross i j hy
  refine ⟨((f i)⁻¹ * f j)^n,?_,?_,?_,?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact (baseRing e f i).pow_mem (base_ratio _ _ _ _) n
  · rw [← inv_pow,mul_inv_rev,inv_inv,Units.val_pow_eq_pow_val]
    exact base_open e f j ((baseRing e f j).pow_mem (base_ratio e f j i) n)
  · rw [Units.val_pow_eq_pow_val]; exact (A.localRing i).pow_mem (A.local_ratio i j) n
  rw [Units.val_pow_eq_pow_val]; exact hn

theorem drop_open [Nonempty I] [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R]
    (h : (p:R)*x ∈ A.openRing) : x ∈ A.openRing := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨u,_,iv,_,m⟩ := A.clear (algebraMap ℤ R) i h
  rw [mul_left_comm] at m
  have le : openBase (algebraMap ℤ R) f ≤ A.openRing := iSup_le fun j =>
    (base_le (fun n => by simp) (A.local_ratio j)).trans (A.local_le j)
  have v := A.openRing.mul_mem (le iv) (A.local_le i (A.local_drop i m))
  rwa [← mul_assoc,Units.inv_mul,one_mul] at v

end Atlas

namespace FixedBase

variable (F : FixedBase k A e D)
include F

theorem open_sub : openBase e f ≤ A.openRing :=
  iSup_le fun i => (F.le_local i).trans (A.local_le i)

theorem open_eq [Nonempty I] (eq : ∀ i, A.localRing i ⊓ D = baseRing e f i) :
    A.openRing ⊓ D = openBase e f := by
  refine le_antisymm ?_ (le_inf F.open_sub (iSup_le F.le_fixed))
  obtain ⟨i⟩ := ‹Nonempty I›
  rintro x ⟨a,b⟩
  obtain ⟨u,h,iv,_,m⟩ := A.clear e i a
  have c : u.val*x ∈ baseRing e f i := (eq i).le ⟨m,D.mul_mem (F.le_fixed i h) b⟩
  have v := (openBase e f).mul_mem iv (base_open e f i c)
  rwa [← mul_assoc,Units.inv_mul,one_mul] at v

end FixedBase

end CatLib.Frobenius.External.Companion.Specialization
