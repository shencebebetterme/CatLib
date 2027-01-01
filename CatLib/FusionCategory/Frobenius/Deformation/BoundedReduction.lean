/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:22:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TransportLattice

/-! # Adic reduction inside a larger coefficient ring

Artin–Rees compares the intrinsic topology of a finite module with
that induced by a larger finite module. The target of a reduction
may itself be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {R K X : Type} [CommRing R] [Field K] [Algebra R K]
    [IsLocalRing R] [IsNoetherianRing R]

omit [IsLocalRing R] in
theorem change_lattice (I : Ideal R) (M W : Submodule R K) (f : M.FG) (n : ℕ) :
    ∃ k : ℕ, I ^ k • M ⊓ W ≤ I ^ n • W := by
  have := Module.Finite.of_fg f
  obtain ⟨k,h⟩ := I.exists_pow_inf_eq_pow_smul (W.comap M.subtype)
  refine ⟨n+k,?_⟩
  conv_lhs => rw [← M.map_subtype_top,← Submodule.map_smul'',
    Submodule.map_inf_eq_map_inf_comap,h _ (Nat.le_add_left _ _),Nat.add_sub_cancel,
    Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl
    ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _))

theorem reduced_range [Finite (ResidueField R)] (M : Submodule R K) (f : M.FG)
    {u : X → K} (m : ∀ x, u x ∈ M) (n : ℕ) {Y : Type} (r : X → Y)
    (a : ∀ x y, u x - u y ∈ maximalIdeal R ^ n • M → r x = r y) :
    (range r).Finite := by
  let N := maximalIdeal R ^ n • (⊤ : Submodule R M)
  have := Module.Finite.of_fg f
  have := quotient_finite (R := R) (n := n) le_rfl
  have : Finite (M ⧸ N) :=
    Submodule.finite_quotient_smul _ (IsNoetherian.noetherian (⊤ : Submodule R M))
  choose x hx using fun y : range r => y.property
  let q := fun y : range r => (⟨u (x y),m _⟩ : M)
  apply finite_coe_iff.mp
  refine Finite.of_injective (fun y => (Submodule.Quotient.mk (q y) : M ⧸ N)) ?_
  intro y z e
  apply Subtype.ext
  rw [← hx y,← hx z]
  apply a
  rw [← M.map_subtype_top,← Submodule.map_smul'']
  exact ⟨q y - q z,(Submodule.Quotient.eq N).mp e,rfl⟩

variable (O : Subalgebra R K)

abbrev cutIdeal (n : ℕ) := (maximalIdeal R ^ n).map (algebraMap R O)
abbrev cutMap (n : ℕ) := Ideal.Quotient.mk (cutIdeal O n)

omit [IsNoetherianRing R] in
theorem cut_eq (n : ℕ) (x y : O) :
    cutMap O n x = cutMap O n y ↔ (x : K) - y ∈ maximalIdeal R ^ n • O.toSubmodule := by
  have top : (⊤ : Submodule R O).map O.val.toLinearMap = O.toSubmodule :=
    O.toSubmodule.map_subtype_top
  rw [← top,← Submodule.map_smul'',Ideal.smul_top_eq_map]
  change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ y ↔ _
  rw [Ideal.Quotient.eq]
  refine ⟨fun a => ⟨x-y,a,rfl⟩,?_⟩
  rintro ⟨u,h,e⟩
  have : (u : O) = x - y := Subtype.ext e
  exact this ▸ h

theorem cut_finite [Finite (ResidueField R)] {u : X → O} (M : Submodule R K)
    (f : M.FG) (m : ∀ x, (u x : K) ∈ M) (n : ℕ) :
    (range fun x => cutMap O n (u x)).Finite := by
  obtain ⟨k,h⟩ := change_lattice (maximalIdeal R) M O.toSubmodule f n
  refine reduced_range M f m k _ fun x y e => (cut_eq _ _ _ _).mpr (h ⟨e,?_⟩)
  exact O.toSubmodule.sub_mem (u x).property (u y).property

theorem Bounded.cut [TopologicalSpace X] {u : X → O}
    (b : Bounded R (fun x => (u x : K))) (n : ℕ) (x : X) :
    ∀ᶠ y in 𝓝 x, cutMap O n (u y) = cutMap O n (u x) := by
  obtain ⟨M,f,_,a⟩ := b
  obtain ⟨k,h⟩ := change_lattice (maximalIdeal R) M O.toSubmodule f n
  refine (a k x).mono fun y e => (cut_eq _ _ _ _).mpr (h ⟨e,?_⟩)
  exact O.toSubmodule.sub_mem (u y).property (u x).property

end CatLib.Frobenius.Deformation
