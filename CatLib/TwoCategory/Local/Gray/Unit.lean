/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:34 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Identity

/-! # The tensor unit is a braided algebra

In a normalized braided Gray monoid all the structural 2-isomorphisms
for the unit algebra are identity transports. The proof also checks
the pseudonaturality squares crossing the multiplication past a wire.
No thinness assumption is made.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

variable {b : Braiding G}

namespace IsIdentity
variable {A C D E : B}

omit [Strict B] in
/-- Equality transport does not change an identity 2-cell. -/
theorem rebase {f g : A ⟶ C} {u v : D ⟶ E} {i : f ≅ g}
    {s : A = D} {t : C = E} {p : HEq f u} {q : HEq g v} (h : IsIdentity i) :
    IsIdentity (Crossing.rebase i s t p q) := by
  subst D E
  cases p
  cases q
  exact h

/-- Sliding two equality transports is trivial. -/
theorem slide (c : Crossing G) (p : A = C) (q : D = E) :
    IsIdentity (c.slide (eqToHom p) (eqToHom q)) := by
  subst C E
  exact c.slide_id _ _

/-- Strictness makes any associator an identity transport. -/
theorem assoc (f : A ⟶ C) (g : C ⟶ D) (h : D ⟶ E) :
    IsIdentity (α_ f g h) := by
  rw [Strict.associator_eqToIso]
  exact .transport _

end IsIdentity

namespace Algebra
open IsIdentity
local notation "I" => G.unit
variable (n : b.UnitNormalized)

/-- The commutor on the unit algebra is induced by normalization. -/
def unitCommutor (n : b.UnitNormalized) : (unit G).Commutor b :=
  eqToIso (by rw [n.left]; simp only [eqToHom_refl, Category.id_comp])

theorem unitCommutor_id (n : b.UnitNormalized) : IsIdentity (unitCommutor n) := .transport _

theorem unitAssoc_id (G : MonoidStructure B) : IsIdentity (unit G).assoc := .transport _
theorem unitRight_id (G : MonoidStructure B) : IsIdentity (unit G).right := .transport _
theorem unitLeft_id (G : MonoidStructure B) : IsIdentity (unit G).left := .transport _

theorem unitFirst (n : b.UnitNormalized) :
    IsIdentity (Commutor.first (unit G) b (unitCommutor n)) :=
  (((unitCommutor_id n).map (G.tensoringRight I).toPseudofunctor).right _).rebase

theorem unitLast (n : b.UnitNormalized) :
    IsIdentity (Commutor.last (unit G) b (unitCommutor n)) :=
  (((unitCommutor_id n).map (G.tensoringLeft I).toPseudofunctor).right _).rebase

theorem unitOver (n : b.UnitNormalized) :
    Commutor.expandR (unit G) b (unitCommutor n) =
      Commutor.contractR (unit G) b (unitCommutor n) := by
  apply IsIdentity.unique
  · exact ((n.R₁ _ _).right _).trans (((unitLast n).left _).rebase.trans
      ((((unitAssoc_id G).symm.left _).trans (unitFirst n)).left _))
  · have h := slide b.braid (rfl : I = I) (G.left_obj I)
    exact ((unitAssoc_id G).symm.left _).trans ((h.symm.right _).rebase.trans
      (((unitCommutor_id n).left _).trans (unitAssoc_id G).symm.rebase))

theorem unitUnder (n : b.UnitNormalized) :
    Commutor.expandS (unit G) b (unitCommutor n) =
      Commutor.contractS (unit G) b (unitCommutor n) := by
  apply IsIdentity.unique
  · unfold Commutor.expandS
    apply IsIdentity.trans
    · apply IsIdentity.rebase
      apply IsIdentity.left
      exact ((unitAssoc_id G).symm.left _).trans ((unitFirst n).trans (unitAssoc_id G))
    · exact (unitLast n).precompose
  · have h := slide b.braid (G.left_obj I) (rfl : I = I)
    exact ((n.S₁ _ _).symm.right _).trans ((h.symm.right _).rebase.trans
      (((unitCommutor_id n).left _).trans (unitAssoc_id G)))

/-- The canonical braided structure on the tensor unit. -/
def unitBraided (n : b.UnitNormalized) : (unit G).Braided b where
  norm := n
  commute := unitCommutor n
  over := unitOver n
  under := unitUnder n
  unit := by
    have h : IsIdentity (Commutor.slideUnit (unit G) b n) := (b.braid.slide_id I I).precompose
    exact IsIdentity.unique (((unitCommutor_id n).left _).trans (unitRight_id G))
      ((IsIdentity.assoc _ _ _).symm.trans ((h.right _).trans (unitLeft_id G)))

end Algebra
end CatLib.TwoCategory.Gray
