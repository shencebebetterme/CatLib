/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:40:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketGeneration

/-! # A short twist must move every proper invariant space containing its tail image -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



/-- The test involves only the matrices of the designated twist and
the twists avoiding its first endpoint. -/
def Escape (i j : S) (H : Submodule ℂ B) : Prop :=
  ∀ U : Submodule ℂ B, U ≠ ⊤ → H.map (changeMap B i j) ≤ U →
    (∀ a d : S, a ≠ i → d ≠ i → ∀ v ∈ U, B.ρ (T a d) v ∈ U) →
    ∃ v ∈ U, B.ρ (T i j) v ∉ U

variable {B}

private theorem inverse_mem (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    {U : Submodule ℂ B} {a d : S} (stable : ∀ v ∈ U, B.ρ (T a d) v ∈ U)
    (v : B) (hv : v ∈ U) : B.ρ (T a d)⁻¹ v ∈ U := by
  have h (m : ℕ) : B.ρ (T a d ^ m) v ∈ U := by
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [pow_succ',map_mul,End.mul_apply]
      exact stable _ ih
  have eq : T a d ^ (r-1) = (T a d)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hr,both_period ok]
  rw [← eq]
  exact h _

variable [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x)

include w in
omit [FiniteDimensional ℂ B] in
theorem escape_of_fills {i j : S} {H : Submodule ℂ B}
    (ip : i ≠ p) (iq : i ≠ q)
    (hit : ∀ a : S, a = p ∨ a = q → a = j ∨ ∀ v : B, transform b (T i a) v = v)
    (gen : Fills B p q (H.map (changeMap B i j))) : Escape B i j H := by
  intro U proper le stable
  by_contra! stays
  have all (k a : S) (ha : a = p ∨ a = q) : ∀ v ∈ U, B.ρ (T k a) v ∈ U := by
    by_cases ki : k = i
    · subst k
      rcases hit a ha with rfl|fix
      · exact stays
      intro v hv
      rw [← sub_zero v,← difference b,fix,fix,sub_zero]
      exact hv
    exact stable k a ki (by grind)
  apply proper
  apply gen U le
  intro k v hv
  rw [packetStep,map_mul,End.mul_apply]
  exact all k p (.inl rfl) _ (inverse_mem w.ok w.level (all k q (.inr rfl)) _ hv)

include w in
theorem crossing_escape (pq : Gap p q) (qc : Gap q c) (lp : CyclicGap l p) :
    Escape B p c (fixed B p q) ∧ Escape B q l (fixed B p q) := by
  obtain ⟨gen₁,gen₂⟩ := fills_neighbors w pq qc lp
  constructor
  · refine escape_of_fills w pq.lt.ne (pq.lt.trans qc.lt).ne ?_ gen₁
    rintro a (rfl|rfl)
    · exact .inr (side_action w pq)
    exact .inl rfl
  refine escape_of_fills w (CyclicGap.two w.size lp (.inl pq)).symm pq.lt.ne' ?_ gen₂
  rintro a (rfl|rfl)
  · exact .inl rfl
  exact .inr (by rw [both_swap n r q a]; exact side_action w pq)

end CatLib.Frobenius.External.Chord.PacketTest
