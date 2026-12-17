/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:28:31 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtProjector
public import CatLib.RepresentationTheory.SymmetricCharacterBound

/-! # Classification of simple representations of the symmetric group

Each Young projector acts nontrivially on its own Specht module and
vanishes on every other one. The upper bound from character orthogonality
makes the resulting injection exhaustive.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open CategoryTheory Equiv FiniteGroupRepresentations
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type) [Field k] [CharZero k] {n : ℕ} {p q : Nat.Partition n}
local notation "G" => Perm (Fin n)

def generator (p : Nat.Partition n) : space k p := ⟨_,projector_mem k p⟩

@[simp] theorem generator_fixed (p : Nat.Partition n) :
    projector k p • generator k p = generator k p := Subtype.ext (projector_idem k p)

theorem generator_ne_zero (p : Nat.Partition n) : generator k p ≠ 0 :=
  fun h => projector_ne_zero k p (congrArg Subtype.val h)

theorem shape_eq (f : space k p ≃ₗ[k[G]] space k q) : p = q := by
  by_contra ne
  have h := projector_kills k ne (f (generator k p))
  rw [← f.map_smul,generator_fixed] at h
  exact generator_ne_zero k p (f.map_eq_zero_iff.mp h)

instance finite_space (p : Nat.Partition n) : Module.Finite k (space k p) :=
  inferInstanceAs (Module.Finite k ((space k p).restrictScalars k))

/-- The representation carried by the left ideal of the Young projector. -/
def representation (p : Nat.Partition n) : FDRep k (G) :=
  ofModule k (G) (space k p)

def moduleIso (p : Nat.Partition n) :
    (modules k (G)).obj (representation k p) ≅ ModuleCat.of k[G] (space k p) :=
  ofModuleIso k (G) (space k p)

instance simple_representation (p : Nat.Partition n) : Simple (representation k p) := by
  have : Simple (ModuleCat.of k[G] (space k p)) := simple_iff_isSimpleModule.mpr (simple_space k p)
  have : Simple ((modules k (G)).obj (representation k p)) := Simple.of_iso (moduleIso k p)
  exact (modules k (G)).simple_of_simple_obj _

def label (p : Nat.Partition n) : SimpleClass (FDRep k (G)) := SimpleClass.of (representation k p)

theorem label_injective : Function.Injective (label k (n := n)) := by
  intro p q h
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (show SimpleClass.of (representation k p) =
    SimpleClass.of (representation k q) from h)
  let i := (moduleIso k p).symm ≪≫ (modules k (G)).mapIso e ≪≫ moduleIso k q
  exact shape_eq k i.toLinearEquiv

variable [IsAlgClosed k]
variable (n) in
/-- The Specht classification, with the trivial representation indexed by one row. -/
def classification : Nat.Partition n ≃ SimpleClass (FDRep k (G)) := by
  let : NeZero (Nat.card (G) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let f := label k (n := n)
  have hi := label_injective k (n := n)
  exact Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm (Nat.card_le_card_of_injective f hi) (card_simple_le k n)⟩)

theorem classification_apply (p : Nat.Partition n) :
    classification k n p = SimpleClass.of (representation k p) := rfl

theorem exists_shape (V : FDRep k (G)) [Simple V] :
    ∃ p : Nat.Partition n, Nonempty (representation k p ≅ V) := by
  obtain ⟨p,h⟩ := (classification k n).surjective (SimpleClass.of V)
  exact ⟨p,SimpleClass.of_eq_iff.mp (by rw [classification_apply] at h; exact h)⟩

end CatLib.Specht
