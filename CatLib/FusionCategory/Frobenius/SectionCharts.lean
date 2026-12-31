/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:14:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BaseSections

/-! # The ring of lifted sections on a standard open -/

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

namespace Atlas

variable (A : Atlas p r f U T)

def Local (i : I) (x : R) : Prop := ∃ d : ℕ, (f i).val ^ d * x ∈ A.Section d

theorem longer (i : I) (h : (f i).val ^ d * x ∈ A.Section d) (m : ℕ) :
    (f i).val ^ (d+m) * x ∈ A.Section (d+m) := by
  rw [pow_add,mul_right_comm]
  exact A.mul h (A.weight i m)

def localRing (i : I) : Subring R where
  carrier := {x | A.Local i x}
  one_mem' := ⟨0,by rw [mul_one]; exact A.weight i 0⟩
  zero_mem' := ⟨0,by rw [mul_zero]; exact A.zero _⟩
  add_mem' := by
    rintro x y ⟨d,h⟩ ⟨m,g⟩
    refine ⟨d+m,?_⟩
    rw [mul_add]
    exact A.add (A.longer i h m) (by rw [Nat.add_comm]; exact A.longer i g d)
  neg_mem' := by
    rintro x ⟨d,h⟩
    exact ⟨d,by rw [mul_neg,← zero_sub]; exact A.sub (A.zero _) h⟩
  mul_mem' := by
    rintro x y ⟨d,h⟩ ⟨m,g⟩
    exact ⟨d+m,by rw [pow_add,mul_mul_mul_comm]; exact A.mul h g⟩

theorem scaled (i : I) (h : x ∈ A.Section d) : scale (f i) d x ∈ A.localRing i := by
  refine ⟨d,?_⟩
  rwa [scale,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]

theorem local_ratio (i j : I) : ((f i)⁻¹).val * (f j).val ∈ A.localRing i := by
  simpa [scale] using A.scaled i (A.weight j 1)

theorem local_regular (i : I) : A.localRing i ≤ (A.chart i).regular := by
  rintro x ⟨d,h⟩
  specialize h i
  rwa [scale,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at h

theorem local_reduce (i : I) (h : x ∈ A.localRing i) : r x ∈ U i :=
  (A.chart i).reduce ((A.chart i).all_iff.mp (A.local_regular i h) 1)

theorem local_drop [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R]
    (i : I) (h : (p:R)*x ∈ A.localRing i) : x ∈ A.localRing i := by
  obtain ⟨d,m⟩ := h
  exact ⟨d,A.drop (by rw [mul_left_comm]; exact m)⟩

theorem local_invert {u : Rˣ} (i : I) (h : u.val ∈ A.localRing i)
    (g : (r u.val)⁻¹ ∈ U i) [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R] :
    (u⁻¹).val ∈ (A.chart i).regular :=
  (A.chart i).invert (A.local_regular i h) g

theorem local_cross (i j : I) (h : x ∈ A.localRing j) :
    ∃ n : ℕ, (((f i)⁻¹).val * (f j).val)^n * x ∈ A.localRing i := by
  obtain ⟨d,m⟩ := h
  exact ⟨d,by rw [mul_pow,mul_assoc]; exact A.scaled i m⟩

theorem local_surj [Finite I] (C : Cover k (weights r f) U T)
    (l : ∃ N : ℕ, ∀ d ≥ N, ∀ x : K, Bounded (weights r f) U d x →
      ∃ y ∈ A.Section d, r y = x)
    (i : I) : (A.localRing i).map r = U i := by
  refine le_antisymm (by rintro _ ⟨y,h,rfl⟩; exact A.local_reduce i h) ?_
  intro z h
  obtain ⟨N,u⟩ := l
  obtain ⟨m,g⟩ := C.extend i h
  obtain ⟨x,hx,ex⟩ := u _ (le_max_left N m) _ (g _ (le_max_right N m))
  refine ⟨_,A.scaled i hx,?_⟩
  rw [scale_mod,ex]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (C.nz i))

end Atlas

def baseRing (e : B →+* R) (f : I → Rˣ) (i : I) : Subring R :=
  Subring.closure (range e ∪ range fun j => ((f i)⁻¹).val * (f j).val)

theorem base_le {i : I} (sc : ∀ b, e b ∈ S) (coord : ∀ j, ((f i)⁻¹).val * (f j).val ∈ S) :
    baseRing e f i ≤ S :=
  Subring.closure_le.mpr (union_subset (range_subset_iff.mpr sc) (range_subset_iff.mpr coord))

theorem base_scalar (e : B →+* R) (f : I → Rˣ) (i : I) (b : B) : e b ∈ baseRing e f i :=
  Subring.subset_closure (Or.inl (mem_range_self _))

theorem base_ratio (e : B →+* R) (f : I → Rˣ) (i j : I) :
    ((f i)⁻¹).val * (f j).val ∈ baseRing e f i :=
  Subring.subset_closure (Or.inr (mem_range_self _))

namespace FixedBase

variable (F : FixedBase k A e D)
include F

theorem le_local (i : I) : baseRing e f i ≤ A.localRing i := by
  apply base_le _ (A.local_ratio i)
  exact fun b => ⟨0,by rw [pow_zero,one_mul]; exact F.constant b⟩

theorem le_fixed (i : I) : baseRing e f i ≤ D :=
  base_le F.scalar (fun j => D.mul_mem (F.inv i) (F.coord j))

theorem equality [Finite I] [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R]
    [IsAdicComplete (Ideal.span {(p:B)}) B] [IsAdicComplete (Ideal.span {(p:R)}) R]
    (red : Reduction p r) (high : High k (weights r f)) (i : I) :
    A.localRing i ⊓ D = baseRing e f i := by
  refine le_antisymm ?_ (le_inf (F.le_local i) (F.le_fixed i))
  rintro x ⟨⟨d,h⟩,m⟩
  have v := F.fixed i (base_scalar e f i) (base_ratio e f i) red high
    (D.mul_mem (D.pow_mem (F.coord i) d) m) h
  rwa [scale,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at v

end FixedBase

end CatLib.Frobenius.External.Companion.Specialization
