/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:48:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicLattice
public import CatLib.FusionCategory.Frobenius.EllCocycles
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Lifting a character to a cocycle modulo the open unit ball -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set IsUltrametricDist

variable {B J V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [AddCommGroup V] [Module ℂ V] {D : Set B} {x : J → B}
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}

theorem FreeAt.mul_induction (h : FreeAt ℓ D x) {C : B → Prop}
    (cl : IsClosed {g | C g}) (one : C 1) (mul : ∀ b g, C b → C g → C (b*g))
    (ker : ∀ g ∈ D ∪ otherPrimes B ℓ, ∀ b : B, C (b*g*b⁻¹))
    (gen : ∀ i, C (x i)) (a : B) : C a := by
  refine h.induction_on cl one mul ?_ ker gen a
  intro b hb
  have sub : range (b ^ · : ℕ → B) ⊆ {g | C g} := by
    rintro _ ⟨n,rfl⟩
    change C (b^n)
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hb
  apply closure_minimal sub cl
  rw [← closure_range_zpow_eq_pow]
  exact subset_closure ⟨-1,zpow_neg_one _⟩

omit [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] in
theorem ModCharacter.relations (a : ModCharacter ℓ D) (g : B)
    (hg : g ∈ D ∪ otherPrimes B ℓ) (b : B) : a.val (b*g*b⁻¹) = 0 := by
  have k : a.val g = 0 := by
    rcases hg with hg | ⟨p,pr,ne,r⟩
    · exact a.kill _ hg
    exact congrArg Multiplicative.toAdd (r.trivial pr a.hom a.open_ker (by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod ℓ) ≃ _),Nat.card_zmod]
      exact fun m => ne ((Nat.prime_dvd_prime_iff_eq pr Fact.out).mp m).symm))
  rw [a.mul,a.mul,k,a.inv,add_zero,add_neg_cancel]

omit [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] in
theorem relations_vanish (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    {z : adicCocycles κ.toRingHom α} (m : z ∈ vanishing κ.toRingHom α D)
    (g : B) (hg : g ∈ D ∪ otherPrimes B ℓ) (b : B) : eval (b*g*b⁻¹) z = 0 := by
  have t := triv g hg
  have e : eval g z = 0 := by
    rcases hg with hd | ⟨p,pr,ne,r⟩
    · exact m g hd
    exact primary_cocycle_zero ((Nat.coprime_primes Fact.out pr).mpr ne)
      z.val z.property g r t
  rw [law,law,e,map_zero,zero_add,map_mul,t,mul_one,← law,mul_inv_cancel,eval_one]

variable [FiniteDimensional ℂ V]
local notation "vκ" => vectorPlace V κ

theorem FreeAt.congruent (h : FreeAt ℓ D x) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) {e : V} (he : ‖vκ e‖ ≤ 1)
    (a : ModCharacter ℓ D) {y : adicCocycles κ.toRingHom α} (m : y ∈ vanishing κ.toRingHom α D)
    (eq : ∀ i, eval (x i) y = (a.val (x i)).val • e) (g : B) :
    ‖vκ (eval g y - (a.val g).val • e)‖ < 1 := by
  let w (g : B) := eval g y - (a.val g).val • e
  have c : Continuous (fun g => vκ (w g)) := by
    rw [continuous_vectorPlace]
    exact (adicCocycles.continuous y).sub
      (fun f => (a.lc.comp fun i => κ (f (i.val • e))).continuous)
  refine h.mul_induction (C := fun g => ‖vκ (w g)‖ < 1) ?_ ?_ ?_ ?_ ?_ g
  · simpa only [Metric.ball,dist_zero_right,preimage_ofPred_eq] using
      (isClosed_ball 0 1).preimage c
  · unfold w
    rw [eval_one,a.one]
    simp
  · intro b g u v
    have bnd : ‖vκ (eval g y)‖ ≤ 1 := by
      rw [← sub_add_cancel (eval g y) ((a.val g).val • e),map_add]
      exact (norm_add_le_max _ _).trans (max_le v.le (nsmul_bound he _))
    have r := (small b).move bnd
    have s := val_add_small he (a.val b) (a.val g)
    have eq : w (b*g) = (α b (eval g y) - eval g y) + w b + w g +
        ((a.val b).val • e + (a.val g).val • e - (a.val b+a.val g).val • e) := by
      simp only [w,law,a.mul]
      abel
    rw [eq,map_add,map_add,map_add]
    exact (norm_add_le_max _ _).trans_lt (max_lt ((norm_add_le_max _ _).trans_lt
      (max_lt ((norm_add_le_max _ _).trans_lt (max_lt r u)) v)) s)
  · intro b hb k
    unfold w
    rw [relations_vanish triv m b hb k,a.relations b hb k]
    simp
  · intro i
    unfold w
    rw [eq,sub_self]
    simp

end CatLib.Frobenius.External.Companion
