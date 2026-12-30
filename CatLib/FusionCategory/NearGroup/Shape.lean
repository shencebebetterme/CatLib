/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:53:47 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.SlotSum
public import CatLib.FusionCategory.FusionMultiplicity.ForwardSymbols
public import CatLib.FusionCategory.FusionMultiplicity.VertexScale

/-!
# Near-group recoupling with labelled multiplicity slots

The invertibles are indexed by a finite abelian group. A single vertex
can have several slots, namely the noninvertible summand of the square
of the exceptional object. The other allowed vertices all use the
vacuum slot.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity
open scoped Classical

/-- A near-group shape on existing fusion channels. The auxiliary type
of slots is exactly the multiplicity space of the repeated channel. -/
structure NearGroup {I M : Type} [DecidableEq I] [DecidableEq M]
    (N : Rules I M) (G : Type) [AddCommGroup G] where
  line : G → I
  star : I
  zero : line 0 = N.unit
  inj : Function.Injective line
  ne (g) : line g ≠ star
  cover (a : I) : a = star ∨ ∃ g, a = line g
  gg (g h : G) (a : I) (i : M) : N.allows (line g) (line h) a i ↔ a = line (g+h) ∧ i = N.unitSlot
  gx (g : G) (a : I) (i : M) : N.allows (line g) star a i ↔ a = star ∧ i = N.unitSlot
  xg (g : G) (a : I) (i : M) : N.allows star (line g) a i ↔ a = star ∧ i = N.unitSlot
  xxg (g : G) (i : M) : N.allows star star (line g) i ↔ i = N.unitSlot
  xxx (i : M) : N.allows star star star i

namespace NearGroup
variable {I M G : Type} [DecidableEq I] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

theorem star_ne (g : G) : X ≠ ℓ g := Ne.symm (S.ne g)
theorem star_ne_unit : X ≠ N.unit := S.zero ▸ S.star_ne 0
theorem line_eq {g h : G} : ℓ g = ℓ h ↔ g = h := S.inj.eq_iff

theorem left_line (g h : G) (y : I) (i : M) (h₀ : N.allows (ℓ g) y (ℓ h) i) :
    y = ℓ (h-g) ∧ i = u := by
  rcases S.cover y with rfl|⟨a,rfl⟩
  · exact (S.ne h ((S.gx ..).mp h₀).1).elim
  obtain ⟨e,rfl⟩ := (S.gg ..).mp h₀
  rw [S.inj e,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem right_line (g h : G) (y : I) (i : M) (h₀ : N.allows y (ℓ g) (ℓ h) i) :
    y = ℓ (h-g) ∧ i = u := by
  rcases S.cover y with rfl|⟨a,rfl⟩
  · exact (S.ne h ((S.xg ..).mp h₀).1).elim
  obtain ⟨e,rfl⟩ := (S.gg ..).mp h₀
  rw [S.inj e,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

theorem left_star (g : G) (y : I) (i : M) (h : N.allows (ℓ g) y X i) :
    y = X ∧ i = u := by
  rcases S.cover y with rfl|⟨a,rfl⟩
  · exact (S.gx ..).mp h
  exact (S.star_ne _ ((S.gg ..).mp h).1).elim

theorem right_star (g : G) (y : I) (i : M) (h : N.allows y (ℓ g) X i) :
    y = X ∧ i = u := by
  rcases S.cover y with rfl|⟨a,rfl⟩
  · exact (S.xg ..).mp h
  exact (S.star_ne _ ((S.gg ..).mp h).1).elim

variable [Fintype M] {k : Type} [CommRing k]

theorem sum_gg (a b : G) (f : M → k) :
    N.slotSum (ℓ a) (ℓ b) (ℓ (a+b)) f = f u :=
  N.slotSum_single (fun j => by simp [S.gg]) f

theorem sum_gx (a : G) (f : M → k) : N.slotSum (ℓ a) X X f = f u :=
  N.slotSum_single (fun j => by simp [S.gx]) f

theorem sum_xg (a : G) (f : M → k) : N.slotSum X (ℓ a) X f = f u :=
  N.slotSum_single (fun j => by simp [S.xg]) f

theorem sum_xxg (a : G) (f : M → k) : N.slotSum X X (ℓ a) f = f u :=
  N.slotSum_single (S.xxg _) f

theorem sum_xxx (f : M → k) : N.slotSum X X X f = ∑ i, f i := N.slotSum_all S.xxx f

end NearGroup
end CatLib.FusionMultiplicity
