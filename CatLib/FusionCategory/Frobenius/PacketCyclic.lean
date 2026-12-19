/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:30:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NeighborProducts

/-! # A cyclic displacement for each generator of a moving packet -/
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


/-- Intertwining the packet generators is a finite linear system.
No presentation or relations are required of the target operators. -/
def intertwining (p q : S) (M : S → End ℂ W) : Submodule ℂ (B →ₗ[ℂ] W) where
  carrier := {f | ∀ (i : S) (x : B), f (B.ρ (packetStep n r p q i) x) = M i (f x)}
  zero_mem' := by intro i x; simp
  add_mem' := by intro f g hf hg i x; simp [hf i,hg i]
  smul_mem' := by intro a f hf i x; simp [hf i]

variable {B} {M : S → End ℂ W} {b : cocycles₁ B} {x : S → B}

/-- Invariance of the kernel under the motion generators propagates to
the entire packet since each generator has finite period. -/
theorem kernel_stable (f : intertwining B p q M) (ok : S ⊆ Finset.Icc 1 n)
    (hr : 0 < r) (g : N) {z : B} (hz : f.val z = 0) : f.val (B.ρ g.val z) = 0 := by
  let K := LinearMap.ker f.val
  have h (i : S) (u : B) (hu : u ∈ K) : B.ρ (D i) u ∈ K := by
    change f.val _ = 0
    rw [f.property i,show f.val u = 0 from hu,map_zero]
  have step (i : S) : D i ∈ preservesKernel B.ρ f.val := by
    intro u
    refine ⟨fun hu => ?_,h i u⟩
    have pow (k : ℕ) : B.ρ ((D i)^(k+1)) u ∈ K := by
      induction k with
      | zero => simpa only [zero_add,pow_one] using (show B.ρ (D i) u ∈ K from hu)
      | succ k ih =>
        rw [pow_succ' _ (k+1),map_mul,End.mul_apply]
        exact h i _ ih
    have per : (D i)^r = 1 := by
      unfold packetStep
      have comm : Commute (bothEnds n r i p) (bothEnds n r i q) :=
        commute_of_separated ok (by unfold Separated; grind)
      rw [comm.inv_right.mul_pow,inv_pow,both_period ok,both_period ok,inv_one,mul_one]
    have z' := pow (r-1)
    rw [Nat.sub_add_cancel hr,per,map_one,End.one_apply] at z'
    exact z'
  have le : N ≤ preservesKernel B.ρ f.val := by
    rw [packet,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact step i
  exact (le g.property z).mpr hz

/-- Vanishing on the motion generators propagates to the packet even
for reducible coefficients and arbitrary target operators. -/
theorem propagate (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (v : B) (f : intertwining B p q M)
    (h : ∀ j : S, f.val (transform b (D j) v - v) = 0)
    (g : N) : f.val (transform b g.val v - v) = 0 := by
  have hg : g.val ∈ Subgroup.closure (Set.range D) := g.property
  generalize g.val = y at *
  induction hg using Subgroup.closure_induction with
  | mem y hy => obtain ⟨j,rfl⟩ := hy; exact h j
  | one => simp
  | mul a c ha hc ia ic =>
    rw [map_mul,Equiv.Perm.mul_apply,← sub_add_sub_cancel _ (transform b a v),
      difference,map_add,kernel_stable f ok hr ⟨a,ha⟩ ic,ia,zero_add]
  | inv a ha ia =>
    have e := kernel_stable f ok hr ⟨a⁻¹,(N).inv_mem ha⟩ ia
    change f.val (B.ρ a⁻¹ _) = 0 at e
    rw [← difference,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one] at e
    change f.val (v - transform b a⁻¹ v) = 0 at e
    rw [← neg_sub,map_neg,e,neg_zero]

variable [FiniteDimensional ℂ B] (w : WindowWitness B b x) (gap : CyclicGap p q)
include w gap

/-- A common fixed point after projection forces the projection to vanish. -/
theorem cyclic_of_steps (v : B) (f : intertwining B p q M)
    (h : ∀ j : S, f.val (transform b (D j) v - v) = 0) : f = 0 := by
  let : (N).Normal := packet_normal_next w.ok gap w.level
  let U : Subrepresentation (part B N) := {
    toSubmodule := LinearMap.ker f.val
    apply_mem_toSubmodule := fun g _ hv => kernel_stable f w.ok w.level g hv }
  have no : ¬ ∃ v : B, N ≤ fixesNegative b v := by
    rintro ⟨v,hv⟩
    exact w.fail (packet_detect_next B b w.ok w.size w.localize w.level w.irr gap v
      (fun k => hv (motion_mem k)))
  have top : U = ⊤ := by
    apply full_support b N w.irr no
    refine ⟨v,fun g => ?_⟩
    exact propagate w.ok w.level v f h g
  apply Subtype.ext
  ext z
  exact (show z ∈ U.toSubmodule by rw [top]; trivial)

/-- An intertwiner killing one exceptional displacement is zero. -/
theorem cyclic (i : S) (ip : i ≠ p) (iq : i ≠ q)
    (f : intertwining B p q M)
    (zero : f.val (transform b (D i) (x i) - x i) = 0) : f = 0 := by
  apply cyclic_of_steps w gap (x i) f
  intro j
  by_cases e : j = i
  · exact e.symm ▸ zero
  have u : B.ρ (D j) (x i) - x i = b (D j) :=
    (fixesNegative b (x i)).mul_mem (w.omitMark i j p e ip.symm)
      ((fixesNegative b (x i)).inv_mem (w.omitMark i j q e iq.symm))
  change f.val (B.ρ (D j) (x i) - b (D j) - x i) = 0
  rw [← u,sub_sub_cancel,sub_self,map_zero]

end CatLib.Frobenius.External.Chord.PacketTest
