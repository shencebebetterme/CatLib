/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:13:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantSections

/-! # Recognizing the fixed ring on every lifted chart -/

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

def High (k : Type) [Field k] [Algebra k K] (w : I → K) : Prop :=
  ∃ N : ℕ, ∀ d ≥ N, ∀ x : K, (∀ i, x / w i ^ d ∈ affine k w i) → x ∈ forms k w d

/-- The constant lifts and the descent test in the residue field. -/
structure FixedBase (k : Type) [Field k] [Algebra k K] (A : Atlas p r f U T)
    (e : B →+* R) (D : Subring R) : Prop where
  lift : ∀ c : k, ∃ b, r (e b) = algebraMap k K c
  constant : ∀ b, e b ∈ A.Section 0
  scalar : ∀ b, e b ∈ D
  coord : ∀ i, (f i).val ∈ D
  inv : ∀ i, ((f i)⁻¹).val ∈ D
  sat : ∀ x : R, (p:R)*x ∈ D → x ∈ D
  descend : ∀ x ∈ D, ∀ i, r x ∈ U i → r x ∈ affine k (weights r f) i

theorem Atlas.power (A : Atlas p r f U T) (h : x ∈ A.Section d) (n : ℕ) :
    x^n ∈ A.Section (d*n) := by
  intro i
  rw [scale,pow_mul,← mul_pow]
  exact (A.chart i).regular.pow_mem (h i) n

theorem Atlas.weight (A : Atlas p r f U T) (i : I) (n : ℕ) :
    (f i).val ^ n ∈ A.Section n := by
  intro j
  rw [scale,← mul_pow]
  exact (A.chart j).regular.pow_mem (A.ratio j i) n

namespace FixedBase

def scaled (D S : Subring R) (u : Rˣ) (d : ℕ) : Set R :=
  {x | x ∈ D ∧ scale u d x ∈ S}

variable (F : FixedBase k A e D)
    (i : I) (sc : ∀ b, e b ∈ S) (coord : ∀ j, ((f i)⁻¹).val * (f j).val ∈ S)
include F sc coord

theorem coefficients : Coefficients k A e (scaled D S (f i)) where
  lift := F.lift
  constant := F.constant
  scalar := fun b => ⟨F.scalar b,by simpa [scale] using sc b⟩
  coord := fun j => ⟨F.coord j,by simpa [scale] using coord j⟩
  zero := fun d => ⟨D.zero_mem,by simp [scale]⟩
  add := fun h g => ⟨D.add_mem h.1 g.1,by rw [scale,mul_add]; exact S.add_mem h.2 g.2⟩
  mul := fun h g => ⟨D.mul_mem h.1 g.1,by
    rw [scale,pow_add,mul_mul_mul_comm]; exact S.mul_mem h.2 g.2⟩

variable [Finite I] [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R]
    [IsAdicComplete (Ideal.span {(p:B)}) B] [IsAdicComplete (Ideal.span {(p:R)}) R]

theorem fixed (red : Reduction p r) (high : High k (weights r f))
    (u : x ∈ D) (h : x ∈ A.Section d) : scale (f i) d x ∈ S := by
  obtain ⟨N,q⟩ := high
  have desc (z) (m : z ∈ D) (hz : z ∈ A.Section (d+N)) : r z ∈ forms k (weights r f) (d+N) :=
    q _ (Nat.le_add_left N d) _ (fun j => by
      have g := A.reduce hz j
      rw [weights,← scale_mod] at g ⊢
      exact F.descend _ (D.mul_mem (D.pow_mem (F.inv j) _) m) j g)
  have t := (F.coefficients i sc coord).invariant red D (fun _ b => b.1)
    F.sat desc (D.mul_mem u (D.pow_mem (F.coord i) N)) (A.mul h (A.weight i N))
  have eq : scale (f i) (d+N) (x * (f i).val^N) = scale (f i) d x := by
    rw [scale,pow_add,mul_mul_mul_comm,← mul_pow,Units.inv_mul,one_pow,mul_one]
    rfl
  exact eq ▸ t.2

end FixedBase

end CatLib.Frobenius.External.Companion.Specialization
