/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:44:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.PermutationTwist

/-! # Determining the maximal rank of permutation-twisted invariants

Evaluation at orbit representatives embeds the invariant space into copies of the invariants on the kernel. The upper bound is attained when all stabilizers act trivially on these copies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000

open Module LinearMap Filter Topology
variable {G F V X : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V] [MulAction F X]

namespace permutationTwist
variable (f : G →* F) (ρ : Representation ℂ G V) (I : Subgroup G)

variable (X) in
def orbitRel : Setoid X where
  r x y := ∃ g ∈ I, f g • x = y
  iseqv := ⟨fun _ => ⟨1,I.one_mem,by rw [map_one,one_smul]⟩,by
    rintro _ x ⟨g,hg,rfl⟩
    exact ⟨g⁻¹,I.inv_mem hg,by rw [map_inv,inv_smul_smul]⟩,by
    rintro _ _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨h*g,I.mul_mem hh hg,by rw [map_mul,mul_smul]⟩⟩

abbrev Class (Y : Type) [MulAction F Y] := Quotient (orbitRel Y f I)

def orbit (x : X) : Class f I X := Quotient.mk _ x

theorem transport (x : X) : ∃ g ∈ I, f g • (orbit f I x).out = x :=
  Quotient.exact (Quotient.out_eq (orbit f I x))

abbrev localFixed := (pull ρ (I ⊓ f.ker).subtype).invariants

theorem local_iff {v : V} : v ∈ localFixed f ρ I ↔ ∀ g ∈ I, f g = 1 → ρ g v = v := by
  rw [localFixed,Representation.mem_invariants]
  exact ⟨fun h g hg e => h ⟨g,hg,e⟩,fun h g => h _ g.2.1 g.2.2⟩

abbrev fixed (Y : Type) [MulAction F Y] := (pull (permutationTwist Y f ρ) I.subtype).invariants

theorem fixed_iff {u : X → V} :
    u ∈ fixed f ρ I X ↔ ∀ g ∈ I, ∀ x, ρ g (u x) = u (f g • x) := by
  rw [fixed,Representation.mem_invariants]
  constructor
  · intro h g hg x
    have e := congrFun (h ⟨g,hg⟩) (f g • x)
    change ρ g (u ((f g)⁻¹ • f g • x)) = _ at e
    rwa [inv_smul_smul] at e
  intro h g
  funext x
  exact (h g.val g.property ((f g.val)⁻¹ • x)).trans (congrArg u (smul_inv_smul _ _))

theorem local_value (u : fixed f ρ I X) (x : X) : u.val x ∈ localFixed f ρ I := by
  apply (local_iff _ _ _).mpr
  intro g hg e
  rw [(fixed_iff _ _ _).mp u.2 g hg,e,one_smul]

variable (X)
def evaluate : fixed f ρ I X →ₗ[ℂ] (Class f I X → localFixed f ρ I) where
  toFun u x := ⟨u.val x.out,local_value _ _ _ u x.out⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective : Injective (evaluate X f ρ I) := by
  intro u v e
  apply Subtype.ext
  funext x
  obtain ⟨g,hg,a⟩ := transport f I x
  have b : u.val (orbit f I x).out = v.val (orbit f I x).out :=
    congrArg Subtype.val (congrFun e _)
  have z := ((fixed_iff _ _ _).mp u.2 g hg _).symm.trans
    ((congrArg (ρ g) b).trans ((fixed_iff _ _ _).mp v.2 g hg _))
  rwa [a] at z

def Saturated :=
  ∀ g ∈ I, ∀ x : X, f g • x = x → ∀ v ∈ localFixed f ρ I, ρ g v = v

theorem onto (a : Saturated X f ρ I) : Surjective (evaluate X f ρ I) := by
  choose s hs e using (transport (X := X) f I)
  let q := orbit (X := X) f I
  intro v
  let u (x : X) := ρ (s x) (v (q x)).val
  have value (x : X) (g : G) (hg : g ∈ I) (d : f g • (q x).out = x) :
      ρ g (v (q x)).val = u x := by
    have h := a ((s x)⁻¹ * g) (I.mul_mem (I.inv_mem (hs x)) hg) (q x).out
      (by rw [map_mul,map_inv,mul_smul,d,inv_smul_eq_iff]; exact (e x).symm)
      _ (v (q x)).2
    have := congrArg (ρ (s x)) h
    rwa [← End.mul_apply,← map_mul,mul_inv_cancel_left] at this
  refine ⟨⟨u,(fixed_iff f ρ I).mpr ?_⟩,?_⟩
  · intro g hg x
    have eq : q (f g • x) = q x := (Quotient.sound (s := orbitRel X f I) (a := x) (b := f g • x) ⟨g,hg,rfl⟩).symm
    have h := value (f g • x) (g*s x) (I.mul_mem hg (hs x))
      (by rw [eq,map_mul,mul_smul]; exact congrArg (f g • ·) (e x))
    rwa [eq,map_mul,End.mul_apply] at h
  funext y
  apply Subtype.ext
  have h := value y.out 1 I.one_mem (by rw [map_one,one_smul,show q y.out = y from Quotient.out_eq y])
  rw [map_one,End.one_apply,show q y.out = y from Quotient.out_eq y] at h
  exact h.symm

end permutationTwist

end CatLib.Frobenius.External.Companion
