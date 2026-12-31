/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:25:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecialFiberLifts

/-! # Removing the deck transformation by its action at the marked point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable {q : ℕ} {α : RingAut N} {s : V →+* V}

variable {L : Type} [Field L] {β : RingAut L} {ι : ResidueField W →+* L}
    {P : ValuationSubring L} {D : Subring N}

variable {a : Cusp V U D} {v : D ≤ W.toSubring} {i : ResidueField V →+* L}

namespace CenterAt
variable (z : CenterAt a v ι i P)
include z

theorem mem (c : D) : ι (reduce v c) ∈ P := by
  have t := (P.valuation_le_one_iff _).mp (z.point c).le
  simpa using P.toSubring.add_mem t (z.coeff (a.special c))

def base : ResidueField V →+* ResidueField P :=
  (residue P).comp (i.codRestrict P.toSubring z.coeff)

theorem at_point (c : D) : residue P ⟨_,z.mem c⟩ = z.base (a.special c) := by
  rw [base,RingHom.comp_apply,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
    P.valuation_lt_one_iff]
  exact z.point c

theorem relative_frob
    (f : ∀ x ∈ P, P.valuation (β x - x ^ q) < 1) {c d : D}
    (r : ι (reduce v d) = β (ι (reduce v c))) : a.special d = a.special c ^ q := by
  apply z.base.injective
  rw [map_pow,← z.at_point,← z.at_point,← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
    P.valuation_lt_one_iff]
  change P.valuation (ι (reduce v d) - ι (reduce v c) ^ q) < 1
  rw [r]
  exact f _ (z.mem c)

/-- An action on the special field at a chosen point determines the
action upstairs once the coordinate and the action on constants agree. -/
theorem remove (inj : Injective (fun x : ResidueField V => x^q)) (h : constants k U) (u : Acts t α s q)
    (pres : ∀ b, U.valuation b < 1 → U.valuation (α b) < 1)
    (st : ∀ b ∈ D, α b ∈ D)
    (f : ∀ x ∈ P, P.valuation (β x - x ^ q) < 1)
    (free : UnramifiedAt ρ D) {g} (e : Matches ι (α * ρ g) β) : g = 1 := by
  apply free _ a.special
  intro x y r
  let d : D := ⟨_,st _ y.property⟩
  have eq : ι (reduce v d) = β (ι (reduce v x)) :=
    e ⟨_,v x.property⟩ ⟨_,v d.property⟩ (congrArg α r)
  have k : a.special d = a.special y ^ q := a.action h u pres rfl
  have v' := (z.relative_frob f eq).symm.trans k
  exact inj v'

end CenterAt

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
