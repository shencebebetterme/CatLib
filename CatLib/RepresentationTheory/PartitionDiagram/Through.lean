/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:08:12 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Isolated

/-! # Factoring through the propagating blocks

A propagating block meets both rows. Keeping one middle vertex for
each such block factors any diagram without creating a closed loop.
For an endomorphism the only diagrams of full rank are permutations.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical

variable {A B : Type} (P : Setoid (A ⊕ B))

def inputBlock (a : A) : Quotient P := Quotient.mk P (.inl a)
def outputBlock (b : B) : Quotient P := Quotient.mk P (.inr b)

/-- Blocks meeting both the input and the output. -/
abbrev Through := {x : Quotient P // x ∈ Set.range (inputBlock P) ∩ Set.range (outputBlock P)}

def upper : Setoid (A ⊕ Through P) := Setoid.ker (Sum.elim (inputBlock P) Subtype.val)
def lower : Setoid (Through P ⊕ B) := Setoid.ker (Sum.elim Subtype.val (outputBlock P))

theorem through_loops : loops (upper P) (lower P) = 0 := by
  have surj : Function.Surjective (boundary (upper P) (lower P)) := by
    intro a
    induction a using Quot.inductionOn with
    | _ v =>
      cases v with
      | inl i => exact ⟨i,rfl⟩
      | inr i =>
        obtain ⟨x,hx⟩ := i.property.1
        exact ⟨.inl x, Quot.sound (.left (.inl x) (.inr i) hx)⟩
  let : IsEmpty (Interior (boundary (upper P) (lower P))) := ⟨fun x => x.2 (surj x.1)⟩
  simp [loops]

theorem through_comp : compose (upper P) (lower P) = P := by
  have eq := respects_comp (upper P) (lower P) (inputBlock P) Subtype.val (outputBlock P)
    (fun _ _ h => h) (fun _ _ h => h)
  have cross (a : A) (b : B) (h : P.r (.inl a) (.inr b)) :
      (compose (upper P) (lower P)).r (.inl a) (.inr b) := by
    have e : inputBlock P a = outputBlock P b := Quotient.sound h
    let i : Through P := ⟨inputBlock P a, ⟨a,rfl⟩, ⟨b,e.symm⟩⟩
    exact (Quot.sound (.left (.inl a) (.inr i) rfl)).trans
      (Quot.sound (.right (.inl i) (.inr b) e))
  apply le_antisymm
  · intro i j h
    apply Quotient.exact
    cases i <;> cases j <;> exact eq _ _ h
  · rintro (a|a) (b|b) h
    · exact Quot.sound (.left (.inl a) (.inl b) (Quotient.sound h))
    · exact cross a b h
    · exact (compose (upper P) (lower P)).symm (cross b a (P.symm h))
    · exact Quot.sound (.right (.inr a) (.inr b) (Quotient.sound h))

private theorem blockEquiv {Q R : Type} [Fintype A] [Fintype R] (f : A → Q) (g : R → Q)
    (inj : Function.Injective g) (inside : ∀ r, g r ∈ Set.range f)
    (large : Fintype.card A ≤ Fintype.card R) :
    ∃ e : R ≃ A, ∀ r, f (e r) = g r := by
  choose e he using inside
  have ie : Function.Injective e := by
    intro i j h
    apply inj
    rw [← he, ← he, h]
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ie, le_antisymm (Fintype.card_le_of_injective _ ie) large⟩),he⟩

theorem graph_of_full_rank [Fintype A] (Q : Setoid (A ⊕ A))
    (h : Fintype.card A ≤ Fintype.card (Through Q)) :
    ∃ e : Equiv.Perm A, Q = graph e := by
  obtain ⟨a,ha⟩ := blockEquiv (inputBlock Q) (Subtype.val : Through Q → Quotient Q)
    Subtype.val_injective (fun i => i.property.1) h
  obtain ⟨b,hb⟩ := blockEquiv (outputBlock Q) (Subtype.val : Through Q → Quotient Q)
    Subtype.val_injective (fun i => i.property.2) h
  let e := a.symm.trans b
  have inj : Function.Injective (outputBlock Q) := by
    intro i j
    obtain ⟨x,rfl⟩ := b.surjective i
    obtain ⟨y,rfl⟩ := b.surjective j
    rw [hb, hb]
    exact fun r => congrArg b (Subtype.ext r)
  have eq (u : A ⊕ A) : Quotient.mk Q u = outputBlock Q (Sum.elim e id u) := by
    cases u with
    | inl i =>
      obtain ⟨x,rfl⟩ := a.surjective i
      change inputBlock Q (a x) = outputBlock Q (b (a.symm (a x)))
      rw [a.symm_apply_apply, ha, hb]
    | inr j => rfl
  refine ⟨e,Setoid.ext fun i j => ?_⟩
  rw [← Quotient.eq, eq, eq, inj.eq_iff]
  rfl

variable {k : Type*} [Field k] {t : k}

/-- Every non-permutation diagram factors through a strictly shorter row. -/
theorem factor_diagram {X : Row t} (Q : Setoid (X ⊕ X)) :
    (∃ σ : Equiv.Perm X, Q = graph σ) ∨
    ∃ (Y : Row t) (a : X ⟶ Y) (b : Y ⟶ X),
      Fintype.card Y < Fintype.card X ∧ diagram Q = a ≫ b := by
  rcases le_or_gt (Fintype.card X) (Fintype.card (Through Q)) with h | h
  · exact Or.inl (graph_of_full_rank Q h)
  · right
    refine ⟨⟨Through Q⟩,diagram (upper Q),diagram (lower Q),h,?_⟩
    rw [diagram_comp, through_loops, through_comp, pow_zero, one_smul]

end CatLib.PartitionDiagram
