/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:10:13 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ActionComparison

/-! # Naturality of comparison squares in the common input -/

@[expose] public section
noncomputable section
namespace CatLib.ActionComparison
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X Y Z T : C} {X' Y' Z' T' : D} {U V : C ⥤ C} {U' V' : D ⥤ D}


def one (F : C ⥤ D) : F ⋙ 𝟭 D ≅ 𝟭 C ⋙ F := Iso.refl F

def mul (p : F ⋙ U' ≅ U ⋙ F) (q : F ⋙ V' ≅ V ⋙ F) :
    F ⋙ U' ⋙ V' ≅ (U ⋙ V) ⋙ F :=
  Functor.isoWhiskerRight p V' ≪≫ Functor.isoWhiskerLeft U q

local infixl:77 " ⊙ " => step

variable (a : X' ≅ F.obj X) (p : F ⋙ U' ≅ U ⋙ F) (q : F ⋙ V' ≅ V ⋙ F)

theorem step_one : a ⊙ one F = a := by
  apply Iso.ext
  exact comp_id _

theorem step_mul : a ⊙ mul p q = a ⊙ p ⊙ q := by
  apply Iso.ext
  change V'.map (U'.map a.hom) ≫ V'.map (p.hom.app X) ≫ q.hom.app (U.obj X) =
    V'.map (U'.map a.hom ≫ p.hom.app X) ≫ q.hom.app (U.obj X)
  rw [V'.map_comp,assoc]

variable (f : U ⟶ V) (g : U' ⟶ V')

/-- The two composites in the naturality square agree at X. -/
def At (X : C) : Prop :=
  g.app (F.obj X) ≫ q.hom.app X = p.hom.app X ≫ F.map (f.app X)

theorem at_iff : At p q f g X ↔ TransportSquare.Commutes (a ⊙ p) (a ⊙ q) (f.app X) (g.app X') := by
  unfold At TransportSquare.Commutes
  change _ ↔ g.app X' ≫ V'.map a.hom ≫ q.hom.app X =
    (U'.map a.hom ≫ p.hom.app X) ≫ F.map (f.app X)
  rw [← g.naturality_assoc,assoc,cancel_epi]

variable {p q f g}

theorem At.pre {i : X ⟶ Y} (h : At p q f g X) :
    U'.map (F.map i) ≫ g.app (F.obj Y) ≫ q.hom.app Y =
      U'.map (F.map i) ≫ p.hom.app Y ≫ F.map (f.app Y) := by
  let l : F ⋙ U' ⟶ V ⋙ F := Functor.whiskerLeft F g ≫ q.hom
  let r : F ⋙ U' ⟶ V ⋙ F := p.hom ≫ Functor.whiskerRight f F
  have e : l.app X = r.app X := h
  change (F ⋙ U').map i ≫ l.app Y = (F ⋙ U').map i ≫ r.app Y
  rw [l.naturality,r.naturality,e]

theorem At.iso (h : At p q f g X) (e : X ≅ Y) :
    At p q f g Y := (cancel_epi (U'.map (F.map e.hom))).mp (h.pre (i := e.hom))

theorem At.two [Preadditive C] [Preadditive D] [F.Additive] [U'.Additive]
    {i : X ⟶ Z} {j : Y ⟶ Z} {r : Z ⟶ X} {s : Z ⟶ Y}
    (total : r ≫ i + s ≫ j = 𝟙 Z) (h : At p q f g X) (k : At p q f g Y) : At p q f g Z := by
  have w := congrArg (F ⋙ U').map total
  rw [Functor.map_add,Functor.map_comp,Functor.map_comp,CategoryTheory.Functor.map_id] at w
  exact testTwo w (h.pre (i := i)) (k.pre (i := j))

end CatLib.ActionComparison
