/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Modal

/-! # Finite census of possible restrictions

The four primary restrictions are numbered 0–3. For the others,
the residual Gram bounds and the norm divisibility of the reciprocal
dimension leave fourteen possible types. The last two are ruled out
immediately by the scalar product of the two rational columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

abbrev Kind := Fin 18

namespace K
def p : Kind → ℕ := ![1,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def h : Kind → ℕ := ![0,8,7,5,1,7,1,5,3,9,4,12,14,6,3,15,11,16]
def v : Kind → ℕ := ![0,2,2,1,0,1,0,1,1,2,1,3,2,1,0,3,2,3]
def z : Kind → ℕ := ![0,2,1,2,1,2,0,1,1,2,1,3,4,1,0,3,4,5]
def b (k : Kind) : ℤ := (p k : ℤ) + v k - z k
def c (k : Kind) : ℤ := (p k : ℤ) + v k + 3 * z k - h k
def x (k : Kind) : ℤ := 30 * (p k : ℤ) - 15 * b k - 6 * c k
def y (k : Kind) : ℤ := 4 * (v k : ℤ) + 4 * b k + 2 * c k - 10 * p k

def matchRow (P H V Z : ℕ) (i : Kind) : Prop :=
  P = p i ∧ H = h i ∧ V = v i ∧ Z = z i

theorem inj (i j : Kind) (a : p i = p j) (b : h i = h j) (c : v i = v j) (d : z i = z j) :
    i = j := by
  revert i j
  decide +kernel

private def ok (H V Z : ℕ) : Prop :=
  let B := (V : ℤ) - Z
  let C := (V : ℤ) + 3 * Z - H
  let X := -15 * B - 6 * C
  let Y := 4 * (V : ℤ) + 4 * B + 2 * C
  B^2 ≤ 5 ∧ C^2 ≤ 14 ∧ X^2 - 5 * Y^2 ∣ (3600 : ℤ)

set_option maxHeartbeats 5000000 in
private theorem all_extra : ∀ (V : Fin 6) (Z : Fin 7) (H : Fin 25),
    ok H V Z → ∃ i, matchRow 0 H V Z i := by
  unfold ok matchRow
  decide +kernel

theorem census (H V Z : ℕ) (vh : V < 6) (zh : Z < 7) (hh : H < 25)
    (a : ((V : ℤ) - Z)^2 ≤ 5) (b : ((V : ℤ) + 3*Z - H)^2 ≤ 14)
    (c : (-15 * ((V : ℤ) - Z) - 6 * ((V : ℤ) + 3*Z - H))^2 -
      5 * (4 * (V : ℤ) + 4 * ((V : ℤ) - Z) + 2 * ((V : ℤ) + 3*Z - H))^2 ∣ (3600 : ℤ)) :
    ∃ i, matchRow 0 H V Z i :=
  all_extra ⟨V,vh⟩ ⟨Z,zh⟩ ⟨H,hh⟩ ⟨a,b,c⟩

end K
namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

theorem picked (j : Fin 4) :
    K.matchRow (d.m (d.pick j)) (d.h (d.pick j)) (d.v (d.pick j)) (d.z (d.pick j))
      (j.castLE (by decide)) := by
  obtain ⟨a,b,c,-⟩ := d.primary d.uq j
  rw [a,b,c,d.m_pick]
  exact (show ∀ i, K.matchRow (weights i) (Data.primH i) (Data.primV i) (Data.primZ i)
    (i.castLE (by decide)) by unfold K.matchRow; decide) j

theorem exists_kind (i : L) : ∃ k, K.matchRow (d.m i) (d.h i) (d.v i) (d.z i) k := by
  by_cases hi : i ∈ d.extra
  · obtain ⟨v,z,h,b,c⟩ := d.bounds d.uq hi
    have n := d.norm_dvd i
    rw [d.m_zero hi]
    simp only [Data.X,Data.Y,Data.beta,Data.gamma,d.m_zero hi,Nat.cast_zero,mul_zero,
      zero_add,zero_sub,sub_zero,← neg_mul] at b c n
    exact K.census _ _ _ v z h b c n
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((not_not.mp fun hn => hi
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)))
    exact ⟨_,d.picked j⟩

def kind (i : L) := (d.exists_kind i).choose

theorem kind_row (i : L) :
    K.matchRow (d.m i) (d.h i) (d.v i) (d.z i) (d.kind i) := (d.exists_kind i).choose_spec

theorem kind_pick (j : Fin 4) : d.kind (d.pick j) = j.castLE (by decide) := by
  obtain ⟨a,b,c,e⟩ := d.kind_row (d.pick j)
  obtain ⟨A,B,C,E⟩ := d.picked j
  exact K.inj _ _ (a.symm.trans A) (b.symm.trans B) (c.symm.trans C) (e.symm.trans E)

theorem km (i : L) : d.m i = K.p (d.kind i) := (d.kind_row i).1
theorem kh (i : L) : d.h i = K.h (d.kind i) := (d.kind_row i).2.1
theorem kv (i : L) : d.v i = K.v (d.kind i) := (d.kind_row i).2.2.1
theorem kz (i : L) : d.z i = K.z (d.kind i) := (d.kind_row i).2.2.2
theorem kb (i : L) : d.beta i = K.b (d.kind i) := by rw [Data.beta,d.km,d.kv,d.kz]; rfl
theorem kc (i : L) : d.gamma i = K.c (d.kind i) := by rw [Data.gamma,d.km,d.kv,d.kz,d.kh]; rfl
theorem kx (i : L) : d.X i = K.x (d.kind i) := by rw [Data.X,d.km,d.kb,d.kc]; rfl
theorem ky (i : L) : d.Y i = K.y (d.kind i) := by rw [Data.Y,d.kv,d.kb,d.kc,d.km]; rfl

theorem extra_kind {i : L} (hi : i ∈ d.extra) : K.p (d.kind i) = 0 :=
  (d.km i).symm.trans (d.m_zero hi)

theorem cross_nonpos {i : L} (hi : i ∈ d.extra) :
    d.beta i * d.gamma i ≤ 0 := by
  rw [d.kb,d.kc]
  exact (show ∀ k, K.p k = 0 → K.b k * K.c k ≤ 0 by decide +kernel) _ (d.extra_kind hi)

theorem lower_cross {i : L} (hi : i ∈ d.extra) : -2 ≤ d.beta i * d.gamma i := by
  have n := Finset.single_le_sum (f := fun j => -(d.beta j * d.gamma j))
    (fun j hj => neg_nonneg.mpr (d.cross_nonpos hj)) hi
  rw [Finset.sum_neg_distrib,d.extra_cross d.uq] at n
  omega

theorem kind_lt (i : L) : d.kind i < 16 := by
  by_cases hi : i ∈ d.extra
  · have h := d.lower_cross hi
    rw [d.kb,d.kc] at h
    exact (show ∀ k, -2 ≤ K.b k * K.c k → k < 16 by decide +kernel) _ h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((not_not.mp fun hn => hi
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)))
    rw [d.kind_pick]
    exact (show ∀ j : Fin 4, (j.castLE (by decide) : Kind) < 16 by decide) j

end Modal
end Palcoux
end CatLib.MoritaClassification
