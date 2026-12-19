/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:00:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketConstituent

/-! # Surjectivity of the matrix intertwiners into a simple packet constituent -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q

variable {B} (U : Subrepresentation (part B (packet (n := n) r p q)))
local notation "L" => intertwining B p q (matrices B p q U)

private theorem extend {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (R : Representation ℂ G V) (T : Representation ℂ G W)
    (f : V →ₗ[ℂ] W) (A : Set G)
    (h : ∀ a ∈ A, ∀ v : V, f (R a v) = T a (f v))
    (g : G) (hg : g ∈ Subgroup.closure A) :
    ∀ v : V, f (R g v) = T g (f v) := by
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ _ ia ib =>
    intro x
    rw [map_mul R,map_mul T,End.mul_apply,End.mul_apply,ia,ib]
  | inv a _ ia =>
    intro x
    have eq := ia (R a⁻¹ x)
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at eq
    rw [eq,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]

theorem on_packet {W : Type} [AddCommGroup W] [Module ℂ W] (T : Representation ℂ N W)
    (f : intertwining B p q (fun i => T ⟨_,motion_mem i⟩)) (g : N) (v : B) :
    f.val (B.ρ g.val v) = T g (f.val v) := by
  let A : S → N := fun i => ⟨_,motion_mem i⟩
  have gen : N ≤ (Subgroup.closure (Set.range A)).map (N).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨A i,Subgroup.subset_closure (Set.mem_range_self _),rfl⟩
  obtain ⟨k,hk,e⟩ := gen g.property
  have eq : k = g := Subtype.ext e
  subst k
  apply extend (part B N) T f.val _ _ g hk v
  rintro _ ⟨i,rfl⟩
  exact f.property i

theorem equivariant (f : L) (g : N) (v : B) :
    f.val (B.ρ g.val v) = U.toRepresentation g (f.val v) :=
  on_packet U.toRepresentation f g v

theorem onto_simple (atom : IsAtom U) (f : L) (ne : f ≠ 0) :
    Function.Surjective f.val := by
  have := Constituent.irreducible_of_atom atom
  let F : Representation.IntertwiningMap (part B N) U.toRepresentation :=
    ⟨f.val,fun g => LinearMap.ext (equivariant U f g)⟩
  rcases Representation.IsIrreducible.surjective_or_eq_zero F with onto|zero
  · exact onto
  exact (ne (Subtype.ext (congrArg Representation.IntertwiningMap.toLinearMap zero))).elim

end CatLib.Frobenius.External.Chord.PacketTest
