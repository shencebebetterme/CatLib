/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:48:34 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Crossing

/-! # Transport in strict tensor words

Reassociation of objects in a Gray monoid is propositional in Lean.
These lemmas implement only these equality transports and strict
functor laws. No interchange of parallel nontrivial operations is
built into transport.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Crossing

/-- Move an isomorphism across object equalities and equal 1-cell boundaries. -/
def rebase {A C D E : B} {f g : A ⟶ C} {u v : D ⟶ E}
    (i : f ≅ g) (s : A = D) (t : C = E) (p : HEq f u) (q : HEq g v) : u ≅ v := by
  subst D E
  cases p
  cases q
  exact i

section
omit [Strict B] in

/-- Composable wires may be identified separately. -/
theorem wire_comp {A C D A' C' D' : B} {f : A ⟶ C} {g : C ⟶ D}
    {f' : A' ⟶ C'} {g' : C' ⟶ D'} (p : A = A') (q : C = C') (r : D = D')
    (s : HEq f f') (t : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst A' C' D'
  cases s
  cases t
  rfl

theorem start {A C D : B} (h : A = C) (f : C ⟶ D) : HEq (eqToHom h ≫ f) f := by
  subst C
  exact heq_of_eq (Category.id_comp f)

theorem finish {A C D : B} (h : C = D) (f : A ⟶ C) : HEq (f ≫ eqToHom h) f := by
  subst D
  exact heq_of_eq (Category.comp_id f)

theorem start_drop {A C D : B} {h : A = C} {f : C ⟶ D} {W Z : B} {t : W ⟶ Z}
    (k : HEq f t) : HEq (eqToHom h ≫ f) t := (start h f).trans k

theorem start_add {A C D : B} {h : A = C} {f : C ⟶ D} {W Z : B} {t : W ⟶ Z}
    (k : HEq t f) : HEq t (eqToHom h ≫ f) := k.trans (start h f).symm

theorem finish_drop {A C D : B} {h : C = D} {f : A ⟶ C} {W Z : B} {t : W ⟶ Z}
    (k : HEq f t) : HEq (f ≫ eqToHom h) t := (finish h f).trans k

theorem finish_add {A C D : B} {h : C = D} {f : A ⟶ C} {W Z : B} {t : W ⟶ Z}
    (k : HEq t f) : HEq t (f ≫ eqToHom h) := k.trans (finish h f).symm

theorem slide_transport {A C D E : B} {f : A ⟶ C} {g : D ⟶ E}
    {s : A = D} {t : C = E} (k : f ≫ eqToHom t = eqToHom s ≫ g) : HEq f g :=
  (finish t f).symm.trans ((heq_of_eq k).trans (start s g))

end

theorem wire_assoc {A A' C C' D D' : B} (f : A ⟶ A') (g : C ⟶ C') (h : D ⟶ D') :
    HEq (G.map (G.map f g) h) (G.map f (G.map g h)) :=
  slide_transport (G.map_assoc f g h)

theorem wire_RR {A C : B} (f : A ⟶ C) (D E : B) :
    HEq (G.R (G.R f D) E) (G.R f (G.obj D E)) := slide_transport (G.RR f D E)

theorem wire_LL {A C : B} (f : A ⟶ C) (D E : B) :
    HEq (G.L (G.obj D E) f) (G.L D (G.L E f)) := slide_transport (G.LL D E f)

theorem wire_RL {A C : B} (f : A ⟶ C) (D E : B) :
    HEq (G.R (G.L D f) E) (G.L D (G.R f E)) := slide_transport (G.RL D f E)

theorem wire_cross {c : Crossing G} {A C D E : B} (p : A = C) (q : D = E) :
    HEq (c.atPair A D) (c.atPair C E) := by subst C E; rfl

/-- Normalize a boundary of a braiding diagram. It removes identity
transports and reassociates wires, never inserting a crossing. -/
scoped macro "align_wires" : tactic => `(tactic|
  (try simp only [MonoidStructure.α, MonoidStructure.L_comp, MonoidStructure.R_comp,
    MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc]
   repeat' first
     | rfl
     | apply start_drop
     | apply start_add
     | apply finish_drop
     | apply finish_add
     | apply wire_comp
     | apply wire_cross
     | exact wire_assoc _ _ _
     | exact (wire_assoc _ _ _).symm
     | exact wire_RR _ _ _
     | exact (wire_RR _ _ _).symm
     | exact wire_LL _ _ _
     | exact (wire_LL _ _ _).symm
     | exact wire_RL _ _ _
     | exact (wire_RL _ _ _).symm
     | solve | simp only [MonoidStructure.obj, MonoidStructure.assoc_obj]))

end Crossing
end CatLib.TwoCategory.Gray
