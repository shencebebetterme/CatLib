/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:45:01 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.LocalMap

/-! # Identity maps and uniqueness of holonomy

A module may carry different choices of holonomy. The identity
right module map respects two of them exactly when the choices agree.
The proof uses the pseudonaturality unit axiom on the two crossings,
without imposing any condition on the ambient hom categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

variable {A X Y : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}

/-- Sliding two identity arrows uses the identity transport. -/
theorem Crossing.slide_id (c : Crossing G) (X Y : B) :
    IsIdentity (c.slide (𝟙 X) (𝟙 Y)) := by
  change IsIdentity (c.naturality (𝟙 (X,Y)))
  rw [Pseudofunctor.StrongTrans.naturality_id_iso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  have h : IsIdentity ((((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor).mapId (X,Y))) :=
    ((show IsIdentity (Iso.refl (𝟙 (Y,X))) from ⟨rfl, rfl⟩).map G.tensor).trans
      (G.cubical.normal (Y,X))
  exact ((G.cubical.normal _).right _).trans ((IsIdentity.transport _).trans
    ((IsIdentity.transport _).symm.trans (h.symm.left _)))

/-- Pasting identity transports gives an identity transport. -/
theorem IsIdentity.square {U U' V V' W W' : B}
    {f : U ⟶ U'} {g : V ⟶ V'} {j : W ⟶ W'}
    {p : U ⟶ V} {p' : U' ⟶ V'} {q : V ⟶ W} {q' : V' ⟶ W'}
    {u : f ≫ p' ≅ p ≫ g} {v : g ≫ q' ≅ q ≫ j}
    (hu : IsIdentity u) (hv : IsIdentity v) : IsIdentity (Crossing.paste u v) := by
  unfold Crossing.paste
  simp only [Strict.associator_eqToIso]
  exact (IsIdentity.transport _).symm.trans ((hu.right _).trans
    ((IsIdentity.transport _).trans ((hv.left _).trans (IsIdentity.transport _).symm)))

namespace Algebra.RightModule.Holonomy
variable {M : S.RightModule X} {N : S.RightModule Y}

/-- Move a module map through the double crossing and then through
the action. This is the left part of the upper route in (24). -/
def around (b : Braiding G) (F : M.Map N) :
    G.R F.hom A ≫ b.braid.atPair Y A ≫ b.braid.atPair A Y ≫ N.act ≅
      (b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act) ≫ F.hom :=
  Crossing.paste (b.braid.slide F.hom (𝟙 A))
    (Crossing.paste (b.braid.slide (𝟙 A) F.hom) F.act.symm)

/-- Equation (24) as an equality of pastings in a single hom category. -/
theorem compatible_iff (h : M.Holonomy k) (t : N.Holonomy k) (F : M.Map N) :
    h.Compatible t F ↔
      around b F ≪≫ whiskerRightIso h.hol F.hom =
        whiskerLeftIso (G.R F.hom A) t.hol ≪≫ F.act.symm :=
  ⟨fun e => Iso.ext e, fun e => congrArg Iso.hom e⟩

/-- With an identity map the two slides and the action comparison cancel. -/
theorem around_id (b : Braiding G) (M : S.RightModule X) :
    IsIdentity (around b M.id) :=
  (b.braid.slide_id X A).square
    ((b.braid.slide_id A X).square (show IsIdentity M.idAct from .transport _).symm)

/-- Holonomy can be recovered from the locality square on the identity map. -/
theorem compatible_id_iff (h t : M.Holonomy k) : h.Compatible t M.id ↔ h = t := by
  rw [compatible_iff]
  have l := ((around_id b M).dropFirst (whiskerRightIso h.hol (𝟙 X))).trans
    (IsIdentity.right_id h.hol)
  have u : IsIdentity M.id.act := .transport _
  have r := (u.symm.dropLast (whiskerLeftIso (G.R (𝟙 X) A) t.hol)).trans
    (IsIdentity.left_id t.hol _ (G.map_id_id _ _))
  constructor
  · intro e
    have a : h.hol = t.hol := eq_of_heq (l.symm.trans ((heq_of_eq e).trans r))
    cases h
    cases t
    cases a
    rfl
  · rintro rfl
    exact eq_of_heq (l.trans r.symm)

/-- The identity right module map is local for any holonomy. -/
def id (h : M.Holonomy k) : h.Map h :=
  ⟨M.id, (h.compatible_id_iff h).mpr rfl⟩

end Algebra.RightModule.Holonomy
end CatLib.TwoCategory.Gray
