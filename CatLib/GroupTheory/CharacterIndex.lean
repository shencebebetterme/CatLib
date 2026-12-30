/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:12:14 +08:00
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Index bounds from multiplicative characters -/

public section
namespace CatLib
open Subgroup
variable {k G : Type*} [Field k] [Group G] [Finite G]

/-- Dedekind independence bounds a family of distinct characters that
are trivial on a common subgroup. That subgroup need not be normal. -/
theorem card_le_index_of_characters {ι : Type*} [Finite ι] (χ : ι → G →* kˣ)
    (inj : Function.Injective χ) (U : Subgroup G) (triv : ∀ i, U ≤ (χ i).ker) :
    Nat.card ι ≤ U.index := by
  let K : Subgroup G := ⨅ i, (χ i).ker
  have : K.Normal := normal_iInf_normal (a := fun i => (χ i).ker) fun _ => inferInstance
  have le : U ≤ K := le_iInf triv
  let f (i : ι) : G ⧸ K →* k := (Units.coeHom k).comp
    (QuotientGroup.lift K (χ i) (iInf_le (fun i => (χ i).ker) i))
  have one : Function.Injective f := by
    intro i j e
    apply inj
    ext x
    exact DFunLike.congr_fun e (QuotientGroup.mk' K x)
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (G ⧸ K)
  have bd : Nat.card ι ≤ Nat.card (G ⧸ K) := by
    simpa using ((linearIndependent_monoidHom (G ⧸ K) k).comp f one).fintype_card_le_finrank
  exact bd.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero U.index_ne_zero_of_finite) (index_dvd_of_le le))

variable {H : Type*} [Group H] [Finite H]

private theorem kernel_index_le_flip (b : G →* H →* kˣ) :
    b.ker.index ≤ b.flip.ker.index := by
  let : Finite b.range := Finite.of_surjective b.rangeRestrict b.rangeRestrict_surjective
  rw [index_ker]
  apply card_le_index_of_characters (fun x : b.range => x.val) Subtype.val_injective
  rintro ⟨_,g,rfl⟩ y hy
  exact DFunLike.congr_fun (show b.flip y = 1 from hy) g

/-- A finite bicharacter has the same rank on both sides, without any
assumption about the roots of unity in the field. -/
theorem bicharacter_kernel_index (b : G →* H →* kˣ) :
    b.ker.index = b.flip.ker.index :=
  le_antisymm (kernel_index_le_flip b) (kernel_index_le_flip b.flip)

end CatLib
