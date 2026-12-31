/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:22:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedActions
public import Mathlib.Data.Fintype.Order

/-! # Tame coordinates as sections on the standard opens -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S T : Subring K} {x y : R} {m n : ℕ}
variable {J I : Type} [Fintype J] {z : J → R} {Z : I → J → Rˣ} {f : I → Rˣ}
    {U : I → Subring K} {V : I → I → Subring K}
variable [IsDomain R] [CharZero R] {U' : I → Subring K} {V' : I → I → Subring K}
    {Z' : I → J → Rˣ} {f' : I → Rˣ}

omit [Fact p.Prime] [CharP K p] [IsDomain R] [CharZero R] in
theorem Atlas.root (A : Atlas p r f U V) (i : I)
    (z : Rˣ) (pos : 0 < m) (h : z.val ^ m ∈ A.localRing i)
    (c : ∀ j, z.val ∈ (A.chart j).regular ∨ (z⁻¹).val ∈ (A.chart j).regular) :
    z.val ∈ A.localRing i := by
  obtain ⟨d,a⟩ := h
  refine ⟨d,fun j => ?_⟩
  cases c j with
  | inl t =>
    rw [scale,← mul_assoc,← mul_pow]
    exact (A.chart j).regular.mul_mem ((A.chart j).regular.pow_mem (A.ratio j i) d) t
  | inr t =>
    have u := (A.chart j).regular.mul_mem (a j) ((A.chart j).regular.pow_mem t (m-1))
    have e : z.val^m * (z⁻¹).val^(m-1) = z.val := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel pos,pow_succ']
      rw [mul_assoc,← mul_pow,Units.mul_inv,one_pow,mul_one]
    rw [scale,mul_assoc,mul_assoc,e] at u
    exact u

theorem Frames.local_coord (F : Frames p r f U V Z) (i : I) (j : J)
    (u : (m:K) ≠ 0) (h : (Z i j).val ^ m ∈ F.atlas.localRing i) :
    (Z i j).val ∈ F.atlas.localRing i :=
  F.atlas.root i (Z i j) (Nat.pos_of_ne_zero (fun e => u (by rw [e,Nat.cast_zero])))
    h (fun a => F.compare a i j)

def residueMap (r : R →+* K) {D : Subring R} (onto : D.map r = S) : D →+* S :=
  (r.comp D.subtype).codRestrict S (fun x => by rw [← onto]; exact ⟨x.val,x.2,rfl⟩)

omit [IsDomain R] [CharZero R] in
theorem residue_surj {D : Subring R} (onto : D.map r = S) :
    Surjective (residueMap r onto) := by
  rintro ⟨x,hx⟩
  rw [← onto] at hx
  obtain ⟨a,h,rfl⟩ := hx
  exact ⟨⟨a,h⟩,rfl⟩

omit [Fact p.Prime] [CharP K p] [IsDomain R] [CharZero R] in
theorem residue_factor {D : Subring R} (onto : D.map r = S)
    (red : Reduction p r) (drop : ∀ x : R, (p:R)*x ∈ D → x ∈ D)
    {L : Type} [CommRing L] (ψ : D →+* L) (p0 : (p:L) = 0) :
    ∃ φ : S →+* L, ∀ a, φ (residueMap r onto a) = ψ a := by
  have le : RingHom.ker (residueMap r onto) ≤ RingHom.ker ψ := by
    intro x m
    obtain ⟨a,e⟩ := (red.ker x.val).mp
      (congrArg Subtype.val (show residueMap r onto x = 0 from m))
    let b : D := ⟨a,drop a (e ▸ x.2)⟩
    have eb : x = (p:D) * b := Subtype.ext (by simpa [b] using e)
    rw [RingHom.mem_ker,eb,map_mul,map_natCast,p0,zero_mul]
  exact ⟨_,fun x => RingHom.liftOfSurjective_comp_apply _ (residue_surj onto) ⟨ψ,le⟩ x⟩

end CatLib.Frobenius.External.Companion.Specialization
