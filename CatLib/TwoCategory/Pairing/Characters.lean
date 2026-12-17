/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:50:55 +08:00
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Duality between surface sectors and particle sectors

A bicharacter here has two different domains. Its left radical consists
of undetected components, and its right radical of transparent particles.
Centralizers are annihilators across the two sorts of labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing

/-- Each surface determines a character of the particle group. -/
abbrev Table (A P : Type*) [AddCommGroup A] [AddCommGroup P] := A →+ AddChar P ℂ

variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)

/-- Reindex the columns as characters of the surface group. -/
def transpose : Table P A where
  toFun p := {
    toFun := fun a => χ a p
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intros; simp }
  map_zero' := by ext; exact AddChar.map_zero_eq_one _
  map_add' _ _ := by ext; exact AddChar.map_add_eq_mul _ _ _

@[simp] theorem transpose_apply (p : P) (a : A) : transpose χ p a = χ a p := rfl

@[simp] theorem transpose_transpose : transpose (transpose χ) = χ := rfl

/-- Surfaces which cannot be detected by any of the particles in `H`. -/
def centralizer (H : AddSubgroup P) : AddSubgroup A where
  carrier := {a | ∀ p ∈ H, χ a p = 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb p hp
    rw [map_add, AddChar.add_apply, ha p hp, hb p hp, one_mul]
  neg_mem' := by
    intro a ha p hp
    rw [map_neg, AddChar.neg_apply', ha p hp, inv_one]

theorem mem_centralizer (a : A) (H : AddSubgroup P) :
    a ∈ centralizer χ H ↔ ∀ p ∈ H, χ a p = 1 := Iff.rfl

/-- The two centralizers form an order-reversing Galois connection. -/
theorem centralizes_iff (K : AddSubgroup A) (H : AddSubgroup P) :
    K ≤ centralizer χ H ↔ H ≤ centralizer (transpose χ) K :=
  ⟨fun h _ hp _ ha => h ha _ hp, fun h _ ha _ hp => h hp _ ha⟩

theorem centralizer_antitone : Antitone (centralizer χ) :=
  fun _ _ h _ ha p hp => ha p (h hp)

theorem le_doubleCentralizer (K : AddSubgroup A) :
    K ≤ centralizer χ (centralizer (transpose χ) K) :=
  (centralizes_iff χ _ _).mpr le_rfl

/-- Centralizers are closed under the double-centralizer operation. -/
theorem tripleCentralizer (H : AddSubgroup P) :
    centralizer χ (centralizer (transpose χ) (centralizer χ H)) = centralizer χ H :=
  le_antisymm (centralizer_antitone χ (le_doubleCentralizer (transpose χ) H))
    (le_doubleCentralizer χ _)

/-- The kernel consists of surfaces giving the value one on every loop. -/
theorem mem_kernel (a : A) : a ∈ χ.ker ↔ ∀ p, χ a p = 1 := by
  change χ a = 0 ↔ _
  exact ⟨fun h p => by rw [h]; rfl, fun h => AddChar.ext _ _ h⟩

@[simp] theorem centralizer_top : centralizer χ ⊤ = χ.ker := by
  ext a
  simp only [mem_centralizer, AddSubgroup.mem_top, forall_const, mem_kernel]

/-- Both kinds of labels are detected by the pairing. -/
def Nondegenerate : Prop := Function.Injective χ ∧ Function.Injective (transpose χ)

theorem nondegenerate_iff :
    Nondegenerate χ ↔ χ.ker = ⊥ ∧ (transpose χ).ker = ⊥ := by
  rw [AddMonoidHom.ker_eq_bot_iff, AddMonoidHom.ker_eq_bot_iff]
  rfl

/-- Two components have identical framed S rows exactly when their
difference is undetected by every loop. -/
theorem sameRow_iff (a b : A) : (∀ p, χ a p = χ b p) ↔ a - b ∈ χ.ker := by
  change _ ↔ χ (a - b) = 0
  rw [map_sub, sub_eq_zero]
  exact ⟨fun h => AddChar.ext _ _ h, fun h p => by rw [h]⟩

/-- For a finite nondegenerate pairing the two sorts have equal cardinality. -/
theorem card_eq [Fintype A] [Fintype P] (h : Nondegenerate χ) :
    Fintype.card A = Fintype.card P := by
  exact le_antisymm
    (by simpa using Fintype.card_le_of_injective χ h.1)
    (by simpa using Fintype.card_le_of_injective (transpose χ) h.2)

/-- A finite nondegenerate pairing identifies the surface group with
the entire group of complex characters of the particles. -/
def characterEquiv [Fintype A] [Fintype P] (h : Nondegenerate χ) :
    A ≃+ AddChar P ℂ :=
  AddEquiv.ofBijective χ ((Fintype.bijective_iff_injective_and_card χ).mpr
    ⟨h.1, by rw [AddChar.card_eq, card_eq χ h]⟩)

/-- The canonical example has surfaces labelled by a finite abelian
group and particles by its Pontryagin dual. -/
theorem evaluation_nondegenerate (A : Type*) [AddCommGroup A] [Finite A] :
    Nondegenerate (AddChar.doubleDualEmb : Table A (AddChar A ℂ)) :=
  ⟨AddChar.doubleDualEmb_injective, fun _ _ h => h⟩

end CatLib.TwoCategory.Pairing
