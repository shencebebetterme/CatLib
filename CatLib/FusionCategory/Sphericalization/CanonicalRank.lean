/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:32:17 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SimpleSigns
public import CatLib.FusionCategory.Sphericalization.CanonicalFusion
public import CatLib.TensorCategory.Equivariantization.Dimension

/-! # Simple lifts and rank of canonical sphericalization

For the canonical fourth dual, the two lifts over every simple are the
two signs of a balanced comparison. The signs classify actual normalized
isomorphisms as well as the simple classes of the cover (ENO 5.14).
-/

@[expose] public section
noncomputable section
universe u
namespace CatLib.FusionCenter.CanonicalCover
open CategoryTheory SphericalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] fusion CategoricalGroupAction.trivial tensorAction

variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [FusionCategory k C] [NeZero (2 : k)]

omit [IsAlgClosed k] in
theorem coverGroup_card_neZero : NeZero (Fintype.card CoverGroup.{u} : k) :=
  ⟨by rw [show Fintype.card CoverGroup.{u} = 2 by decide, Nat.cast_ofNat]; exact NeZero.ne _⟩

attribute [local instance] coverGroup_card_neZero
local notation "j" => Exists.choose (exists_balanced_comparison (C := C) k)

local instance : Abelian (SphericalCover (fourthSquare j)) := (fusion k C).abelian
local instance : (forget (fourthSquare j)).Additive := forgetAdditive k C
local instance : (forget (fourthSquare j)).PreservesMonomorphisms :=
  forgetPreservesMonomorphisms k C

/-- Every simple has exactly two normalized comparisons with its double dual.
They are negatives of one another. -/
theorem exists_two_lifts (X : C) [Simple X] :
    ∃ f g : X ≅ (doubleDual C).obj X, g.hom = -f.hom ∧ f ≠ g ∧
      ∀ t : X ≅ (doubleDual C).obj X,
        t.hom ≫ (doubleDual C).map t.hom = (canonicalFourthDual k).hom.app X ↔
          t = f ∨ t = g := by
  let a (b : Bool) : NormalizedLift X ((canonicalFourthDual k).app X) :=
    (Signs.uniform k j b X).lift
  have component (b : Bool) : (a b).1.hom = Signs.signScalar k b • (j).hom.app X :=
    Signs.uniform_component k j b X
  have neg : (a true).1.hom = -(a false).1.hom := by simp [component, Signs.signScalar]
  refine ⟨(a false).1, (a true).1, neg, ?_, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · intro e
    have h : (2 : k) • (a false).1.hom = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero, ← neg, e]
    have z := (smul_eq_zero.mp h).resolve_left (NeZero.ne _)
    exact id_nonzero X (by simpa [z] using (a false).1.hom_inv_id.symm)
  · let A : Cover k C := ⟨X, t, ht⟩
    let F := SphericalCover.forget (canonicalFourthDual (C := C) k)
    let : Simple (F.obj A) := inferInstanceAs (Simple X)
    have : Simple A := F.simple_of_simple_obj A
    obtain ⟨b, ⟨e⟩⟩ := Signs.exists_uniform_iso k j A
    let z : X ≅ X := F.mapIso e
    have c : z.hom ≫ (a b).1.hom = t.hom ≫ (doubleDual C).map z.hom := e.hom.2
    have eq : t = (a b).1 := by
      apply Iso.ext
      apply (cancel_mono ((doubleDual C).map z.hom)).mp
      rw [← c, component, Linear.comp_smul, show z.hom ≫ (j).hom.app X = _ from (j).hom.naturality z.hom,
        ← Linear.smul_comp]
    cases b
    · exact Or.inl eq
    · exact Or.inr eq
  · rintro (rfl | rfl)
    · exact (a false).2
    · exact (a true).2

/-- Signed simple classes give all the simple objects of the canonical cover. -/
def simpleClasses : Bool × SimpleClass C ≃ SimpleClass (Cover k C) :=
  Signs.signedSimpleEquiv k j

/-- Sphericalization doubles the rank, including in positive characteristic away from two. -/
theorem rank_twice :
    Nat.card (SimpleClass (Cover k C)) = 2 * Nat.card (SimpleClass C) := by
  rw [← Nat.card_congr (simpleClasses k C), Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Sphericalization doubles the global FP dimension. -/
theorem globalFPDim_twice :
    fusionGlobalFPDim (C := Cover k C) k = 2 * fusionGlobalFPDim (C := C) k := by
  let e := equivariantizationEquivalence k C
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let : e.functor.Monoidal := equivariantizationMonoidal k C
  let : e.functor.Linear k := equivariantizationLinear k C
  rw [fusionGlobalFPDim_equivalence k e, EquivariantObject.globalFPDim,
    show Fintype.card CoverGroup.{u} = 2 by decide, Nat.cast_ofNat]

end CatLib.FusionCenter.CanonicalCover
