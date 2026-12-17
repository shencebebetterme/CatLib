/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:28:40 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight
public import CatLib.GroupTheory.RootableUnits
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Extending a weight across an abelian factor

A linear character of A ≤ B extends to B if it is trivial on the
intersection of A with the derived subgroup of B. Descend it to the
image of A in the abelianization, then use divisibility of the unit
group of an algebraically closed field.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup
open scoped commutatorElement

/-- A homomorphism to a divisible abelian group that kills the kernel
of a map to an abelian group factors through that map. -/
theorem extend_to_abelian {U V D : Type*} [Group U] [CommGroup V] [CommGroup D]
    [RootableBy D ℕ] (f : U →* V) (χ : U →* D) (h : f.ker ≤ χ.ker) :
    ∃ ψ : V →* D, ∀ a, ψ (f a) = χ a := by
  have h' : f.rangeRestrict.ker ≤ χ.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let g := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ,h'⟩
  let := Group.rootableByIntOfRootableByNat D
  let : DivisibleBy (Additive D) ℤ := divisibleByOfSMulRightSurj _ _ fun {_} hn x => by
    obtain ⟨y, hy⟩ := RootableBy.surjective_pow D ℤ hn x.toMul
    exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  obtain ⟨s,hs⟩ := (Module.Baer.of_divisible (Additive D)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f.range.subtype)
    (fun _ _ e => Additive.toMul.injective (f.range.subtype_injective (congrArg Additive.toMul e)))
    (MonoidHom.toAdditive g)
  refine ⟨MonoidHom.toAdditive.symm s, fun a => ?_⟩
  have agree : MonoidHom.toAdditive.symm s (f a) = g (f.rangeRestrict a) :=
    congrArg Additive.toMul (DFunLike.congr_fun hs (Additive.ofMul (f.rangeRestrict a)))
  exact agree.trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _)

variable {E k : Type*} [Group E] [Field k] {G A B : Subgroup E} {χ : E → kˣ}

/-- The abelianization gives the exact obstruction to extending a
linear character. The character is defined on E but only used on B. -/
theorem InvariantWeight.exists_extension_of_commutator [IsAlgClosed k]
    (w : InvariantWeight G A χ) (sub : A ≤ B) (le : B ≤ G)
    (triv : ∀ a ∈ A, a ∈ ⁅B,B⁆ → χ a = 1) :
    ∃ φ : E → kˣ, (∀ {a b : E}, a ∈ B → b ∈ B → φ (a*b) = φ a * φ b) ∧
      ∀ a ∈ A, φ a = χ a := by
  classical
  let v := w.restrict sub le
  let ψ : A →* kˣ := {
    toFun a := χ a
    map_one' := v.one
    map_mul' a b := v.mul a.property b.property }
  let f := Abelianization.of.comp (inclusion sub)
  have h : f.ker ≤ ψ.ker := by
    intro a ha
    apply triv a a.property
    rw [← B.map_subtype_commutator]
    refine ⟨inclusion sub a, ?_, rfl⟩
    rw [← Abelianization.ker_of]
    exact ha
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨s,hs⟩ := extend_to_abelian f ψ h
  let φ (x : E) := if hx : x ∈ B then s (Abelianization.of (⟨x,hx⟩ : B)) else 1
  refine ⟨φ, ?_, ?_⟩
  · intro a b ha hb
    dsimp only [φ]
    rw [dite_eq_left (B.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
    exact map_mul (s.comp Abelianization.of) (⟨a,ha⟩ : B) ⟨b,hb⟩
  · intro a ha
    dsimp only [φ]
    rw [dite_eq_left (sub ha)]
    exact hs ⟨a,ha⟩

/-- If B/A is abelian and the commutator pairing is trivial, every
invariant weight on A extends to a linear character of B. -/
theorem InvariantWeight.exists_extension (w : InvariantWeight G A χ) (sub : A ≤ B)
    (le : B ≤ G) (ab : ⁅B,B⁆ ≤ A) (sym : ∀ x ∈ B, ∀ y ∈ B, χ ⁅x,y⁆ = 1)
    [IsAlgClosed k] :
    ∃ φ : E → kˣ, (∀ {a b : E}, a ∈ B → b ∈ B → φ (a*b) = φ a * φ b) ∧
      ∀ a ∈ A, φ a = χ a := by
  let K : Subgroup E := {
    carrier := {a | a ∈ A ∧ χ a = 1}
    one_mem' := ⟨A.one_mem,w.one⟩
    mul_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      exact ⟨A.mul_mem ha hb, by rw [w.mul ha hb, ea, eb, one_mul]⟩
    inv_mem' := by
      rintro a ⟨ha,ea⟩
      exact ⟨A.inv_mem ha, by rw [w.inv ha, ea, inv_one]⟩ }
  have kill : ⁅B,B⁆ ≤ K := commutator_le.mpr fun x hx y hy =>
    ⟨ab (commutator_mem_commutator hx hy), sym x hx y hy⟩
  exact w.exists_extension_of_commutator sub le fun _ _ h => (kill h).2

end CatLib.ProjectiveRep
