/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:53:52 +08:00
-/
module

public import CatLib.Classification.RankFour.Automorphism
public import CatLib.Classification.RankFour.Braiding.Obstructions
public import CatLib.FusionCategory.Witt.Galois

/-! # Braided autoequivalences moving a simple class in rank four

The level-six adjoint table has a symmetry exchanging the two
noninvertible labels. In a positive conjugate their twists are
opposite, so this symmetry cannot come from a braided equivalence.
The two other excluded braided rows already have distinct label data.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (F : C ⥤ C) [F.IsEquivalence] [F.Braided] [F.Linear ℂ] [F.Additive]

private theorem level_six_positive {e : Fin 4 ≃ SimpleClass C}
    (h : categoryTable ℂ e = adjointSU2Level6.table) (pu : IsPseudoUnitary C)
    (x : SimpleClass C) : Nonempty (F.obj x.rep ≅ x.rep) := by
  by_contra moved
  obtain ⟨i,j,ne,same,⟨iso⟩⟩ := moved_pair F h moved
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  have eq := twistScalar_of_iso r _ iso
    (pos.map_twist pos F (Functor.FullyFaithful.ofFullyFaithful F) _)
  have opp := Exchange.levelSix.opposite_twists e h r pos
  have choice : ∀ a b : Fin 4, a ≠ b →
      adjointSU2Level6.labelData a = adjointSU2Level6.labelData b →
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by decide +kernel
  apply (Vafa.twistUnit ℂ r (e 2)).ne_zero
  change twistScalar ℂ r (e 2) = 0
  rcases choice i j ne same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linear_combination (opp - eq) / 2
  · linear_combination (opp + eq) / 2

/-- For every realization and every braiding of the level-six adjoint rule,
all braided autoequivalences fix every simple object up to isomorphism. -/
theorem levelSix_fixes (h : adjointSU2Level6.Represents C) (x : SimpleClass C) :
    Nonempty (F.obj x.rep ≅ x.rep) := by
  by_contra moved
  obtain ⟨e,he⟩ := h.numbering
  have rank : Nat.card (SimpleClass C) = 4 := (Nat.card_congr e.symm).trans (Nat.card_fin _)
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨σ,hσ⟩ := conjugate_dimension_of_moved F rank moved s
  have pu := pseudoUnitary_conjugate_of_dimension σ s hσ
  have lin := Witt.conjugate_linear σ.toRingEquiv F
  have mult (i j k : Fin 4) := conjugate_fusionMultiplicity σ.toRingEquiv
    (e i).rep (e j).rep (e k).rep
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ C
  let : F.Linear ℂ := lin
  have eq : categoryTable ℂ e = adjointSU2Level6.table := by
    rw [← he]
    funext i j k
    exact mult i j k
  exact moved (level_six_positive F eq pu x)

/-- Necessary list of fusion rings when a braided autoequivalence acts
nontrivially on isomorphism classes of simples. -/
theorem of_moved_braided {m : Model} (h : m.Represents C) {x : SimpleClass C}
    (moved : ¬ Nonempty (F.obj x.rep ≅ x.rep)) :
    m = .kleinFour ∨ m = .cyclicFour ∨ m = .repD10 ∨ m = .repA4 ∨ m = .fibonacciSquared := by
  have ok := braidAllowed_of_represents h
  have bad : m ≠ .adjointSU2Level6 := by
    rintro rfl
    exact moved (levelSix_fixes F h x)
  obtain ⟨e,he⟩ := h.numbering
  obtain ⟨i,j,ne,same,_⟩ := moved_pair F he moved
  exact (by decide +kernel : ∀ m : Model, m.braidAllowed = true → m ≠ .adjointSU2Level6 →
    ∀ i j, i ≠ j → m.labelData i = m.labelData j →
    m = .kleinFour ∨ m = .cyclicFour ∨ m = .repD10 ∨ m = .repA4 ∨ m = .fibonacciSquared)
    m ok bad i j ne same

end CatLib.RankFour.Model
