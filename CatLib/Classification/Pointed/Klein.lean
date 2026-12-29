/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:53:30 +08:00
-/
module

public import CatLib.Classification.Pointed.KleinGauge

/-! # The eight Klein associator classes in fixed coordinates

A trilinear sign gives a normalized representative of every triple of
restrictions. The mixed term is needed for a triple having odd parity.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Klein

abbrev Third := ZMod 2 × ZMod 2 × ZMod 2

def restriction (a : Third) : Klein → ZMod 2 := triple a.1 a.2.1 a.2.2

/-- The exponent for the representative with specified diagonal restrictions. -/
def exponent (a : Third) (g h t : Klein) : ZMod 2 :=
  a.1 * g.toAdd.1 * h.toAdd.1 * t.toAdd.1 +
  a.2.1 * g.toAdd.2 * h.toAdd.2 * t.toAdd.2 +
  (a.2.2 - a.1 - a.2.1) * g.toAdd.1 * h.toAdd.2 * t.toAdd.2

def associator (a : Third) (g h t : Klein) : ℂˣ := root (exponent a g h t)

theorem law (a : Third) : IsAssociatorCocycle (associator a) := by
  intro g h t u
  simp only [associator, ← root_add, exponent, toAdd_mul, Prod.fst_add,
    Prod.snd_add]
  congr 1
  ring

theorem normalized (a : Third) : IsNormalizedAssociator (associator a) :=
  (law a).normalized_of_middle (by simp [associator,exponent])

private theorem exponent_diag : ∀ a g, exponent a g g g = restriction a g := by
  decide +kernel

theorem diag (a : Third) (g : Klein) :
    associator a g g g = root (restriction a g) := congrArg root (exponent_diag a g)

theorem roots (a : ℂˣ) : ∃ t, t ^ 2 = a :=
  let := rootableByUnitsOfIsAlgClosed ℂ
  RootableBy.surjective_pow ℂˣ ℕ (by decide : 2 ≠ (0:ℕ)) a

variable {ω : Klein → Klein → Klein → ℂˣ} (h : IsAssociatorCocycle ω)
  (n : IsNormalizedAssociator ω)

include h n in
theorem diagonal_sq (g : Klein) : ω g g g ^ 2 = 1 := by
  have gg : g*g = 1 := (sq g).symm.trans (square g)
  simpa [sq,gg,n.left,n.right,n.middle] using (h g g g g).symm

include h n in
/-- All three signs occur independently. The associated cocycle is unique
up to a gauge preserving the grading. -/
theorem existsUnique : ∃! a : Third, AssociatorCohomologous ω (associator a) := by
  obtain ⟨a,ha⟩ := exists_root _ (diagonal_sq h n x)
  obtain ⟨b,hb⟩ := exists_root _ (diagonal_sq h n y)
  obtain ⟨c,hc⟩ := exists_root _ (diagonal_sq h n z)
  refine ⟨(a,b,c), (cohomologous_iff h n roots (law _) (normalized _)).mpr ?_, ?_⟩
  · intro g
    rw [diag]
    rcases cases g with rfl|rfl|rfl|rfl
    · exact (n.left _ _).trans (root_zero (n := 2)).symm
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  · intro d hd
    have p (g : Klein) : ω g g g = root (restriction d g) :=
      ((cohomologous_iff h n roots (law d) (normalized d)).mp hd g).trans (diag d g)
    exact Prod.ext (root_injective ((p x).symm.trans ha.symm))
      (Prod.ext (root_injective ((p y).symm.trans hb.symm)) (root_injective ((p z).symm.trans hc.symm)))

theorem pull_iff (a b : Third) (e : Klein ≃* Klein) :
    AssociatorCohomologous (associator a) (fun g h t => associator b (e g) (e h) (e t)) ↔
    ∀ g, restriction a g = restriction b (e g) := by
  refine (cohomologous_iff (law a) (normalized a) roots
    ((law b).comap e.toMonoidHom) ((normalized b).comap e.toMonoidHom)).trans ?_
  exact forall_congr' fun g => by
    change associator a g g g = associator b (e g) (e g) (e g) ↔ _
    rw [diag, diag, root_injective.eq_iff]

end CatLib.LowRankPointed.Klein
