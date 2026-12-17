/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:31:19 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RelativeLift
public import CatLib.RepresentationTheory.Projective.RelativeDescent
public import CatLib.RepresentationTheory.Projective.CoprimeWeight
public import CatLib.GroupTheory.NormalizerComplement

/-! # Lifting the normalizer problem to a finite central extension

For the character argument one keeps the invariant weight on the
kernel. Nilpotence lifts across a central extension and the two
relative indices downstairs and upstairs agree. The descent theorem
then turns the regular-coset conclusion back into central type for
the original normalizer.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

variable {D : Type*} [Group D] (π : E →* D) (sur : Function.Surjective π)

/-- Apply the commutator criterion to a quotient of any subgroup
of the common ambient group. -/
theorem isCentralType_of_subgroup_quotient {H : Subgroup E} [Finite D]
    (f : H →* D) (onto : Function.Surjective f)
    (ker : ∀ z : H, z ∈ f.ker ↔ z.val ∈ A)
    (w : InvariantWeight H A χ) (h : NoRegularCosets H A χ)
    (card : (Nat.card D : k) ≠ 0) : IsCentralType k D := by
  have surj : Function.Surjective (f.comp (⊤ : Subgroup H).subtype) := by
    intro x
    obtain ⟨y, rfl⟩ := onto x
    exact ⟨⟨y, mem_top y⟩, rfl⟩
  have wt : InvariantWeight ⊤ f.ker (fun x : H => χ x.val) := by
    refine ⟨le_top, by rw [normalizer_eq_top], fun ha hb =>
      w.mul ((ker _).mp ha) ((ker _).mp hb), ?_⟩
    exact fun {g _} _ ha => w.invariant g.property ((ker _).mp ha)
  apply isCentralType_of_no_regular_cosets f ⊤ surj (by rw [top_inf_eq]) wt _ card
  intro x _ reg
  apply (ker _).mpr
  exact h x.val x.property (fun t ht comm =>
    reg (⟨t,ht⟩ : H) (mem_top _) ((ker _).mpr comm))

include sur
/-- Descend the weight criterion to a subgroup of the quotient. -/
theorem isCentralType_of_preimage (L : Subgroup D) [Finite L]
    (w : InvariantWeight ⊤ π.ker χ) (h : NoRegularCosets (L.comap π) π.ker χ)
    (card : (Nat.card L : k) ≠ 0) : IsCentralType k L := by
  let H := L.comap π
  let f := π.subgroupComap L
  have ker (z : H) : z ∈ f.ker ↔ z.val ∈ π.ker :=
    ⟨fun e => congrArg Subtype.val (show f z = 1 from e), fun e => Subtype.ext e⟩
  exact isCentralType_of_subgroup_quotient f (π.subgroupComap_surjective L sur) ker
    (w.restrict (ker_le_comap _ _) le_top) h card

/-- Preimages have the original orders relative to the kernel. -/
theorem ker_relIndex_preimage (L : Subgroup D) :
    π.ker.relIndex (L.comap π) = Nat.card L := by
  change (comap π (⊥ : Subgroup D)).relIndex _ = _
  rw [relIndex_comap, map_comap_eq_self_of_surjective sur, relIndex_bot_left]

omit sur in
/-- The preimage of a nilpotent group under a central extension is nilpotent. -/
theorem nilpotent_preimage (central : π.ker ≤ center E)
    (L : Subgroup D) [Group.IsNilpotent L] : Group.IsNilpotent (L.comap π) := by
  apply Subgroup.isNilpotent_of_ker_le_center (π.subgroupComap L)
  intro x hx
  have e : π x.val = 1 := congrArg Subtype.val (show π.subgroupComap L x = 1 from hx)
  exact mem_center_iff.mpr fun t => Subtype.ext (mem_center_iff.mp (central e) t.val)

/-- The determinant-one extension supplies an initial coprime weight. -/
theorem coprimeWeight_preimage [Finite D]
    (central : π.ker ≤ center E) (order : (Nat.card E : k) ≠ 0)
    (w : InvariantWeight ⊤ π.ker χ) (h : NoRegularCosets ⊤ π.ker χ)
    {p : ℕ} [prime : Fact p.Prime] (K P : Subgroup D) [K.Normal] [Group.IsNilpotent K]
    [(K ⊔ P).Normal] (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P) :
    CoprimeWeight ⊤ π.ker (K.comap π) (P.comap π) χ p := by
  refine ⟨w, h, ?_, prime.out, nilpotent_preimage π central K, le_top, le_top,
    by rw [normalizer_eq_top], ?_, ?_, ?_, ?_⟩
  · simpa only [card_top] using order
  · rw [comap_sup_eq π K P sur, normalizer_eq_top]
  · rw [← comap_inf, complement_disjoint cop pp]
    rfl
  · rw [ker_relIndex_preimage π sur]
    exact IsPGroup.iff_card.mp pp
  · rw [ker_relIndex_preimage π sur]
    exact cop

end CatLib.ProjectiveRep