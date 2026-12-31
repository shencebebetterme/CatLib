/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:23:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslatedDigits
public import CatLib.FusionCategory.Frobenius.SeparableEquation

/-! # Recovering full Frobenius expansions by splitting one coordinate at a time -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

def part (z : J → K) (a : (J → Fin p) → K) (S : Finset (J → Fin p)) (U : Finset J) :=
  ∑ i ∈ S, (∏ j ∈ U, z j ^ (i j).val) * (a i)^p

theorem part_map (f : K →+* E) :
    f (part z a S U) = part (f ∘ z) (f ∘ a) S U := by
  simp [part,map_sum,map_prod]

theorem part_mem (mz : ∀ j, z j ∈ L) (ma : ∀ i, a i ∈ L) :
    part z a S U ∈ L :=
  L.sum_mem fun i _ => L.mul_mem (L.prod_mem fun j _ => pow_mem (mz j) _) (pow_mem (ma i) _)

def select (S : Finset (J → Fin p)) (j : J) (r : Fin p) :=
  S.filter fun i => i j = r

theorem part_sum {j : J} (h : j ∈ U) :
    part z a S U = ∑ r : Fin p, part z a (select S j r) (U.erase j) * z j ^ r.val := by
  unfold part select
  rw [← Finset.sum_fiberwise S (fun i => i j)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_right_comm,← (Finset.mem_filter.mp hi).2,Finset.prod_erase_mul _ _ h]

/-- Stability under taking the components of a coordinate expansion. -/
def Splits (p : ℕ) (z : J → K) (D : Subring K) (L : IntermediateField k K) : Prop :=
  ∀ (a : (J → Fin p) → K), (∀ i, a i ∈ L) → ∀ S U, part z a S U ∈ normRing D L →
    ∀ j ∈ U, ∀ r, part z a (select S j r) (U.erase j) ∈ normRing D L

theorem Splits.component (h : Splits p z D L) (ma : ∀ i, a i ∈ L)
    (m : part z a S U ∈ normRing D L)
    (i : J → Fin p) (hi : i ∈ S)
    (det : ∀ b ∈ S, (∀ j ∈ U, b j = i j) → b = i) : a i ^ p ∈ normRing D L := by
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · have e : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun b hb => det b hb (by simp)⟩
      simpa [e,part] using m
    apply ih _ (Finset.erase_ssubset hj) (h a ma S U m j hj (i j))
    · exact Finset.mem_filter.mpr ⟨hi,rfl⟩
    intro b hb e
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hb
    exact det b u fun l hl => if eq : l = j then eq.symm ▸ v
      else e _ (Finset.mem_erase.mpr ⟨eq,hl⟩)

variable [Fintype J]

theorem Splits.expanded (h : Splits p z D L) (hp : 0 < p) (ma : ∀ i, a i ∈ L)
    (m : ∑ i, digit z i * a i ^ p ∈ normRing D L) (i) : a i ∈ normRing D L :=
  norm_root hp (ma i) (h.component ma (S := Finset.univ) (U := Finset.univ)
    m i (Finset.mem_univ i) (fun _ _ e => funext fun j => e j (Finset.mem_univ _)))

end Axis

end CatLib.Frobenius.External.Companion.Specialization
