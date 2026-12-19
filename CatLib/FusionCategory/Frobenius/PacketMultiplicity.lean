/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:31:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCyclic

/-! # Multiplicities and fixed spaces after projection to a packet quotient -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]


variable {B} {M : S → End ℂ W} {b : cocycles₁ B} {x : S → B}
    [FiniteDimensional ℂ B] (w : WindowWitness B b x) (gap : CyclicGap p q)
local notation "L" => intertwining B p q M

include w in
omit [FiniteDimensional ℂ B] in
theorem solve_step {k a : S} (kp : k ≠ p) (kq : k ≠ q) (ak : a ≠ k) :
    B.ρ (D a) (x k) - x k = b (D a) :=
  (fixesNegative b (x k)).mul_mem (w.omitMark k a p ak kp.symm)
    ((fixesNegative b (x k)).inv_mem (w.omitMark k a q ak kq.symm))

variable {c : S} (cp : c ≠ p) (cq : c ≠ q)

include w cp cq
omit [FiniteDimensional ℂ B] in
theorem evaluation (a : S) (ac : a ≠ c) (i : S) (f : L) :
    (M a - 1) (f.val (x i - x c)) =
      f.val (transform b (D a) (x i) - x i) := by
  have h := solve_step w cp cq ac
  change M a (f.val (x i - x c)) - f.val (x i - x c) =
    f.val (B.ρ (D a) (x i) - b (D a) - x i)
  rw [← f.property a,← map_sub f.val,← h,map_sub (B.ρ (D a))]
  apply congrArg f.val
  abel

omit [FiniteDimensional ℂ B] in
theorem off (a : S) (ac : a ≠ c) {i : S} (ip : i ≠ p) (iq : i ≠ q)
    (ai : a ≠ i) (f : L) :
    (M a - 1) (f.val (x i - x c)) = 0 := by
  rw [evaluation w cp cq a ac]
  change f.val (B.ρ _ _ - b _ - x i) = 0
  rw [← solve_step w ip iq ai,sub_sub_cancel,sub_self,map_zero]

def fixedOutside (M : S → End ℂ W) (A : Finset S) (c : S) : Submodule ℂ W :=
  ⨅ a : S, ⨅ (_ : a ∉ A), ⨅ (_ : a ≠ c), LinearMap.ker (M a - 1)

variable (A : Finset S) (hp : p ∉ A) (hq : q ∉ A) (hc : c ∉ A)
include gap hp hq hc

/-- The summand for i is evaluated on the difference between the
primitive omitting i and the reference primitive omitting c. Applying
the i-th motion difference kills every other summand. -/
theorem independent (M : S → End ℂ W) :
    ∃ F : (↥A → intertwining B p q M) →ₗ[ℂ] fixedOutside M A c, Function.Injective F := by
  have ne (i : ↥A) (a : S) (ha : a ∉ A) : i.val ≠ a := fun h => ha (h ▸ i.property)
  let U : (↥A → intertwining B p q M) →ₗ[ℂ] W := {
    toFun f := ∑ i, (f i).val (x i.val - x c)
    map_add' f g := by simp [Finset.sum_add_distrib]
    map_smul' a f := by
      change (∑ i, a • (f i).val (x i.val - x c)) = a • (∑ i, (f i).val (x i.val - x c))
      rw [Finset.smul_sum] }
  have mem (f) : U f ∈ fixedOutside M A c := by
    simp only [fixedOutside,Submodule.mem_iInf,LinearMap.mem_ker]
    intro a ha ac
    change (M a - 1) (∑ i, (f i).val (x i.val - x c)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      off w cp cq a ac (ne i _ hp) (ne i _ hq) (ne i a ha).symm (f i)
  refine ⟨U.codRestrict _ mem,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro f hf
  have e : ∑ i, (f i).val (x i.val - x c) = 0 := congrArg Subtype.val hf
  funext i
  apply cyclic w gap i.val (ne i _ hp) (ne i _ hq)
  have h := congrArg (fun y => (M i.val - 1 : End ℂ W) y) e
  rw [map_sum,map_zero,Finset.sum_eq_single i] at h
  · rw [evaluation w cp cq i.val (ne i _ hc)] at h
    exact h
  · intro k _ ki
    exact off w cp cq _ (ne i _ hc) (ne k _ hp) (ne k _ hq)
      (fun e => ki (Subtype.ext e.symm)) (f k)
  simp

theorem localized [FiniteDimensional ℂ W] (M : S → End ℂ W) :
    A.card * finrank ℂ (intertwining B p q M) ≤ finrank ℂ (fixedOutside M A c) := by
  obtain ⟨F,inj⟩ := independent w gap cp cq A hp hq hc M
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    smul_eq_mul] using h

end CatLib.Frobenius.External.Chord.PacketTest
