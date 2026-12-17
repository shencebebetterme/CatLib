/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:38 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Right
public import CatLib.TwoCategory.Gray.Algebra.Identity

/-! # Right module morphisms and their hom categories

Décoppet–Xu, §§1.3.3–4 (https://arxiv.org/abs/2307.02843). We orient
the comparison isomorphism from acting in the source to acting in the
target, i.e. the inverse of their ψ. The multiplication and unit slide
past a map by the Gray tensor compositors, even for a fixed algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

variable {A X Y : B} {S : Algebra G A}

namespace RightPasting
variable {f : X ⟶ Y} {r : G.obj X A ⟶ X} {s : G.obj Y A ⟶ Y}
    (v : r ≫ f ≅ G.R f A ≫ s)

/-- Move a map through the multiplication in the final two slots. -/
def acrossLast (S : Algebra G A) (f : X ⟶ Y) :
    last G S.mul X ≫ G.R f A ≅ G.R (G.R f A) A ≫ last G S.mul Y :=
  pre (G.α X A A) (Pasting.slot₂ G f S.id.mul) (Category.assoc ..) (by
    unfold last MonoidStructure.R
    rw [← Category.assoc, G.map_assoc, Category.assoc]
    rfl)

/-- Reassociate first and then apply the structure comparison. -/
def sourceAssoc (a : Assoc G S.mul r) :
    first G r ≫ r ≫ f ≅ G.R (G.R f A) A ≫ last G S.mul Y ≫ s :=
  post a f (Category.assoc ..).symm (Category.assoc ..).symm ≪≫ whiskerLeftIso _ v ≪≫
    post (acrossLast S f) s (Category.assoc ..).symm (Category.assoc ..).symm

/-- Apply the comparison twice and reassociate in the target. -/
def targetAssoc (a : Assoc G S.mul s) :
    first G r ≫ r ≫ f ≅ G.R (G.R f A) A ≫ last G S.mul Y ≫ s :=
  whiskerLeftIso _ v ≪≫ post (Pasting.slot₁ G v (𝟙 A)) s
    (Category.assoc ..).symm (Category.assoc ..).symm ≪≫ whiskerLeftIso _ a

/-- Transport the inserted unit and apply the target unitor. -/
def targetUnit (l : Right G S.one s) :
    Pasting.insertR G S.one X ≫ r ≫ f ≅ f :=
  whiskerLeftIso _ v ≪≫ post (Pasting.acrossRight G S.id.one f) s (Category.assoc ..).symm
    (Category.assoc ..).symm ≪≫ pre f l rfl (Category.comp_id f).symm

end RightPasting

namespace Algebra.RightModule
open RightPasting

/-- A right module map with its invertible action square. -/
structure Map (M : S.RightModule X) (N : S.RightModule Y) where
  /-- The underlying 1-cell. -/
  hom : X ⟶ Y
  /-- Act before or after applying the map. -/
  act : M.act ≫ hom ≅ G.R hom A ≫ N.act
  /-- Multiplication compatibility, equation (9). -/
  assoc : sourceAssoc (S := S) act M.assoc = targetAssoc (S := S) act N.assoc
  /-- Unit compatibility, equation (10). -/
  unit : Pasting.sourceUnit M.right hom = targetUnit (S := S) act N.right

/-- The action comparison for the identity 1-cell. -/
def idAct (M : S.RightModule X) : M.act ≫ 𝟙 X ≅ G.R (𝟙 X) A ≫ M.act :=
  eqToIso (by rw [MonoidStructure.R, G.map_id_id, Category.id_comp, Category.comp_id])

/-- The identity map of a right module respects both coherence laws. -/
def id (M : S.RightModule X) : M.Map M where
  hom := 𝟙 X
  act := M.idAct
  assoc := by
    have hv : IsIdentity M.idAct := .transport _
    have last : IsIdentity (acrossLast S (𝟙 X)) :=
      (IsIdentity.slot₂_id G (show IsIdentity S.id.mul from .transport _) X).precompose
    have lhs : HEq (sourceAssoc (S := S) M.idAct M.assoc) M.assoc :=
      (((hv.left _).trans last.postcompose).dropLast _).trans (IsIdentity.post_id _)
    have rhs : HEq (targetAssoc (S := S) M.idAct M.assoc) M.assoc :=
      ((hv.left _).dropFirst _).trans (((IsIdentity.slot₁_id G hv A).postcompose.dropFirst _).trans
        (IsIdentity.left_id _ _ (by unfold MonoidStructure.R; rw [G.map_id_id, G.map_id_id])))
    exact eq_of_heq (lhs.trans rhs.symm)
  unit := by
    have hv : IsIdentity M.idAct := .transport _
    have e : IsIdentity S.id.one := .transport _
    have h : IsIdentity (Pasting.acrossRight G S.id.one (𝟙 X)) :=
      (IsIdentity.slot₂_id G (e.trans (.transport (Category.id_comp S.one).symm)) X).precompose
    have rhs : HEq (targetUnit (S := S) M.idAct M.right) M.right :=
      ((hv.left _).dropFirst _).trans ((h.postcompose.dropFirst _).trans (IsIdentity.pre_id _))
    exact eq_of_heq ((IsIdentity.post_id M.right).trans rhs.symm)

variable {M : S.RightModule X} {N : S.RightModule Y}

/-- Module 2-cells intertwine the two action comparisons. -/
@[ext] structure Cell (F H : M.Map N) where
  /-- The underlying 2-cell. -/
  cell : F.hom ⟶ H.hom
  /-- Compatibility with the action. -/
  comm : M.act ◁ cell ≫ H.act.hom =
    F.act.hom ≫ (G.tensoringRight A).map₂ cell ▷ N.act

/-- The identity module 2-cell. -/
def Cell.id (F : M.Map N) : Cell F F where
  cell := 𝟙 F.hom
  comm := by
    rw [whiskerLeft_id, (G.tensoringRight A).map₂_id, id_whiskerRight, Category.id_comp]
    exact (Category.comp_id F.act.hom).symm

/-- Vertical composition of module 2-cells. -/
def Cell.comp {F H K : M.Map N} (u : Cell F H) (v : Cell H K) : Cell F K where
  cell := u.cell ≫ v.cell
  comm := by
    rw [whiskerLeft_comp, (G.tensoringRight A).map₂_comp, comp_whiskerRight, Category.assoc, v.comm,
      ← Category.assoc, u.comm, Category.assoc]

/-- The hom category of right modules. -/
instance mapCategory : Category (M.Map N) where
  Hom := Cell
  id := Cell.id
  comp := Cell.comp
  id_comp u := Cell.ext (Category.id_comp u.cell)
  comp_id u := Cell.ext (Category.comp_id u.cell)
  assoc u v w := Cell.ext (Category.assoc u.cell v.cell w.cell)

/-- Forget action-compatibility, retaining the underlying 1- and 2-cells. -/
def forget (M : S.RightModule X) (N : S.RightModule Y) : M.Map N ⥤ (X ⟶ Y) where
  obj F := F.hom
  map u := u.cell

instance : (forget M N).Faithful where
  map_injective h := Cell.ext h

end Algebra.RightModule
end CatLib.TwoCategory.Gray
