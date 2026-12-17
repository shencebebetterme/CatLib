/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:48 +08:00
-/
module

public import CatLib.TwoCategory.Gray.External.Calculus

/-! # Equivariant pseudofunctors for strict actions

A strictly equivariant pseudofunctor preserves the action on all cells
and on the comparison isomorphisms. For every bimodule 2-category,
right multiplication by an object is equivariant for the left action.
The same restriction of associativity gives the orbit functor `a ↦ ax`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.External
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false
variable {A B M N : Type*} [Bicategory A] [Bicategory B] [Bicategory M] [Bicategory N]
    [Strict A] [Strict B] [Strict M] [Strict N] {G : MonoidStructure A} {H : MonoidStructure B}

/-- A module pseudofunctor with strict comparison `F(ax) = aF(x)`. -/
structure Linear (L : LeftAction G M) (K : LeftAction G N) where
  /-- Underlying pseudofunctor. -/
  functor : M ⥤ᵖ N
  /-- Intertwining as an equality of pseudofunctors. -/
  comm : L.act.comp functor = (second A functor).comp K.act

variable {L : LeftAction G M} {K : LeftAction G N}

/-- On objects an equivariant pseudofunctor commutes with acting by `a`. -/
theorem Linear.comm_obj (F : Linear L K) (a : A) (x : M) :
    F.functor.obj (L.act.obj (a,x)) = K.act.obj (a,F.functor.obj x) :=
  congrArg (fun T : A × M ⥤ᵖ N => T.obj (a,x)) F.comm

/-- The identity pseudofunctor is equivariant. -/
def Linear.id (L : LeftAction G M) : Linear L L where
  functor := Pseudofunctor.id M
  comm := by
    unfold second
    rw [comp_id, comp_id]
    exact (id_comp L.act).symm

omit [Strict A] [Strict B] [Strict M] [Strict N] in
/-- Restrict a mixed associativity equation at a fixed final input. -/
theorem fixed_comm {X : Type*} [Bicategory X] (T : A × M ⥤ᵖ M) (R : M × X ⥤ᵖ N)
    (S : A × N ⥤ᵖ N) (p : first T R = last S R) (x : X) :
    T.comp ((sectL M x).toPseudofunctor.comp R) =
      (second A ((sectL M x).toPseudofunctor.comp R)).comp S := by
  have h := congrArg (fun F => (sectL (A × M) x).toPseudofunctor.comp F) p
  unfold first last at h
  dsimp only at h
  rw [← comp_assoc, first_fixed, comp_assoc, ← comp_assoc (sectL (A × M) x).toPseudofunctor,
    last_fixed] at h
  exact h

/-- In a bimodule, right multiplication `x ↦ xb` commutes with the
left action, with the original comparison 2-cells. -/
def Bimodule.multiply (P : Bimodule G H M) (b : B) : Linear P.left P.left where
  functor := (P.right.cubical.fixRight b).toPseudofunctor
  comm := fixed_comm P.left.act P.right.act P.left.act P.commute b

/-- Acting on `x` defines an equivariant pseudofunctor `a ↦ ax` from
the regular left action into `L`. -/
def LeftAction.orbit (L : LeftAction G M) (x : M) : Linear (regularLeft G) L where
  functor := (L.cubical.fixRight x).toPseudofunctor
  comm := fixed_comm G.tensor L.act L.act L.assoc x

/-- Evaluation at the unit recovers the chosen object. -/
@[simp] theorem LeftAction.orbit_unit (L : LeftAction G M) (x : M) :
    (L.orbit x).functor.obj G.unit = x :=
  congrArg (fun F : M ⥤ᵖ M => F.obj x) L.unit

/-- Evaluation at the unit determines the entire object map of an
equivariant pseudofunctor from the regular module. -/
theorem Linear.obj_eq_orbit (F : Linear (regularLeft G) L) (a : A) :
    F.functor.obj a = (L.orbit (F.functor.obj G.unit)).functor.obj a :=
  (congrArg F.functor.obj (G.right_obj a).symm).trans (F.comm_obj a G.unit)

end CatLib.TwoCategory.Gray.External
