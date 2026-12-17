/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:22:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortEndpoints
public import CatLib.FusionCategory.Frobenius.CyclicShort

/-! # Common kernels on sets of marks

When two sets cover the marks and overlap in a consecutive pair, their
homogeneous fixed spaces have zero intersection. The packet on the
overlap has neither a fixed affine point nor a fixed direction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))


def markKernel (β : cocycles₁ B) (P : Set S) : Submodule ℂ (B × ℂ) where
  carrier := {u | ∀ i j, i ∈ P → j ∈ P → delta (homogeneous β) i j u = 0}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun {u z} hu hz i j a b => by rw [map_add,hu i j a b,hz i j a b,add_zero]
  smul_mem' := fun t u h i j a b => by rw [map_smul,h i j a b,smul_zero]

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem packet_zero_next {p q : S} (g : CyclicGap p q) {u : B × ℂ}
    (fix : ∀ i j, j = p ∨ j = q → F i j u = 0) : u = 0 := by
  have fixed (i) : packetStep n r p q i ∈ stabilizes (homogeneous β) u :=
    (stabilizes (homogeneous β) u).mul_mem (sub_eq_zero.mp (fix i p (.inl rfl)))
      ((stabilizes (homogeneous β) u).inv_mem (sub_eq_zero.mp (fix i q (.inr rfl))))
  apply packet_fixed_next B w.level w.ok w.size w.irr β w.localize w.fail g u _ fixed
  by_contra nz
  apply w.fail
  apply packet_detect_next B β w.ok w.size w.localize w.level w.irr g (u.2⁻¹ • u.1)
  intro i
  apply (zero_iff β _ _).mp
  rw [show (u.2⁻¹ • u.1,(1 : ℂ)) = u.2⁻¹ • u by
    ext <;> simp [nz],map_smul,LinearMap.sub_apply,End.one_apply,
    show homogeneous β _ u = u from fixed i,sub_self,smul_zero]

theorem packet_zero {p q : S} (g : Gap p q) {u : B × ℂ}
    (fix : ∀ i j, j = p ∨ j = q → F i j u = 0) : u = 0 :=
  w.packet_zero_next (.inl g) fix

theorem kernel_sum {P Q R : Set S} (cover : ∀ i, i ∈ P ∨ i ∈ Q)
    (sub : ∀ i ∈ R, i ∈ P ∧ i ∈ Q) {p q : S} (g : Gap p q) (hp : p ∈ R) (hq : q ∈ R) :
    finrank ℂ (K P) + finrank ℂ (K Q) ≤ finrank ℂ (K R) := by
  have inf : K P ⊓ K Q = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    apply w.packet_zero g
    intro i j hj
    have m := sub j (hj.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq))
    exact (cover i).elim (fun a => hu.1 i j a m.1) (fun a => hu.2 i j a m.2)
  have sup : K P ⊔ K Q ≤ K R := sup_le
    (fun _ h i j a b => h i j (sub _ a).1 (sub _ b).1)
    (fun _ h i j a b => h i j (sub _ a).2 (sub _ b).2)
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,inf,finrank_bot,add_zero]
  exact Submodule.finrank_mono sup

theorem kernel_step {P Q : Set S} (sub : Q ⊆ P)
    {p q i : S} (g : Gap p q) (hp : p ∈ Q) (hq : q ∈ Q) (hi : i ∈ P) (no : i ∉ Q) :
    finrank ℂ (K P) < finrank ℂ (K Q) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_iff_le_not_ge.mpr ⟨ (fun _ h k l a b => h k l (sub a) (sub b)),?_⟩
  intro le
  have mem : v i ∈ K Q := fun k l hk hl =>
    w.support k l i (fun e => no (e.symm ▸ hk)) (fun e => no (e.symm ▸ hl))
  obtain ⟨j,hj,hit⟩ := w.reaches i g (by grind) (by grind)
  exact hit (le mem i j hi (sub (by grind)))

omit [FiniteDimensional ℂ B] in
theorem short_mem {i m j : S} (adj : (CyclicGap i m ∧ CyclicGap m j) ∨ (CyclicGap j m ∧ CyclicGap m i)) :
    F i j (v i) ∈ K ({i,m} : Set S)ᶜ := by
  intro k l hk hl
  simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hk hl
  have sep : Separated k l i j := by
    rcases adj with ⟨a,b⟩|⟨a,b⟩
    · exact a.sep b hk.2 hl.2
    have t := CyclicGap.sep (k := k) (l := l) a b hk.2 hl.2
    unfold Separated at t ⊢
    rwa [min_comm j i,max_comm j i] at t
  have comm : Commute (F k l) (F i j) :=
    (((commute_of_separated w.ok sep).map (homogeneous β)).sub_left
      (Commute.one_left _)).sub_right (Commute.one_right _)
  rw [← End.mul_apply,comm.eq,End.mul_apply,w.support k l i (Ne.symm hk.1) (Ne.symm hl.1),map_zero]

end WindowWitness
end CatLib.Frobenius.External.Chord
