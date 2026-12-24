/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:49:23 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.TensorCategory.Equivariantization.StrictComparison
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Shifts and idempotents in equivariant categories

An action commuting coherently with shifts induces the pointwise
shift on equivariant objects. Its comparison with the forgetful
functor is the identity. Idempotents split on equivariant objects
whenever they do in the underlying category.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory Category Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

/-- An equivariant idempotent `p` with underlying splitting `p.hom = r ≫ i`
induces the action `T g i ≫ u g ≫ r` on its image. -/
instance idempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (EquivariantObject G C) where
  idempotents_split X p hp := by
    obtain ⟨Y, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg Hom.hom hp)
    have e : 𝟙 X.obj ≫ r = p.hom ≫ r := by rw [← hr, assoc, hi, comp_id, id_comp]
    let Z := descObject (𝟙 X) p r i (𝟙 X.obj) e hi (id_comp _) ((id_comp _).trans hr.symm)
    let I : Z ⟶ X := ⟨i, fun g => by
      change ((act C g).map i ≫ (X.u g).hom ≫ r) ≫ i = _
      rw [assoc, assoc, hr, p.comm, ← assoc, ← Functor.map_comp, ← hr,
        ← assoc, hi, id_comp]⟩
    let R : X ⟶ Z := ⟨r, fun g => by
      change _ = (act C g).map r ≫ (act C g).map i ≫ (X.u g).hom ≫ r
      rw [← Functor.map_comp_assoc, hr, ← p.comm_assoc, ← hr, assoc, hi, comp_id]⟩
    exact ⟨Z, I, R, Hom.ext hi, Hom.ext hr⟩

variable {A : Type*} [AddMonoid A] [HasShift C A]
  [∀ g : G, (act C g).CommShift A]
  [∀ g h : G, NatTrans.CommShift (mulIso C g h).hom A]

/-- The shifted object has structure maps `T g (X⟦n⟧) ≅ (T g X)⟦n⟧ ≅ X⟦n⟧`. -/
def shifted (X : EquivariantObject G C) (n : A) : EquivariantObject G C where
  obj := X.obj⟦n⟧
  u g := ((act C g).commShiftIso n).app X.obj ≪≫ (shiftFunctor C n).mapIso (X.u g)
  mul g h := by
    dsimp
    rw [Functor.map_comp, assoc, CategoryTheory.Functor.commShiftIso_hom_naturality_assoc,
      ← Functor.map_comp, X.mul, Functor.map_comp, ← assoc _ _ ((shiftFunctor C n).map _),
      ← assoc, ← assoc]
    have e := (mulIso C g h).hom.shift_app_comm n X.obj
    rw [CategoryTheory.Functor.commShiftIso_comp_hom_app] at e
    rw [e, assoc]

variable (G C)

/-- The pointwise shift by `n` on equivariant objects. -/
def shift (n : A) : EquivariantObject G C ⥤ EquivariantObject G C where
  obj X := shifted X n
  map f := ⟨f.hom⟦n⟧', fun g => by
    dsimp [shifted]
    rw [assoc, ← Functor.map_comp, f.comm, Functor.map_comp,
      CategoryTheory.Functor.commShiftIso_hom_naturality_assoc]⟩
  map_id X := Hom.ext ((shiftFunctor C n).map_id _)
  map_comp f g := Hom.ext ((shiftFunctor C n).map_comp _ _)

variable (A)

/-- The shift by zero on equivariant objects. -/
def shiftZero : shift G C (0 : A) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => isoMk ((shiftFunctorZero C A).app X.obj) (fun g => by
    dsimp [shift, shifted]
    rw [assoc, (shiftFunctorZero C A).hom.naturality, (act C g).commShiftIso_zero]
    simp [CategoryTheory.Functor.CommShift.isoZero])) (fun f => Hom.ext
      ((shiftFunctorZero C A).hom.naturality f.hom))

/-- The canonical comparison of successive shifts lifts to the
equivariant category. -/
def shiftAdd (n m : A) : shift G C (n + m) ≅ shift G C n ⋙ shift G C m :=
  NatIso.ofComponents (fun X => isoMk ((shiftFunctorAdd C n m).app X.obj) (fun g => by
    dsimp [shift, shifted]
    rw [assoc, (shiftFunctorAdd C n m).hom.naturality, (act C g).commShiftIso_add]
    simp [CategoryTheory.Functor.CommShift.isoAdd_hom_app])) (fun f =>
      Hom.ext ((shiftFunctorAdd C n m).hom.naturality f.hom))

private theorem eqToHom_hom {X Y : EquivariantObject G C} (e : X = Y) :
    (eqToHom e).hom = eqToHom (congrArg EquivariantObject.obj e) := by
  subst e
  rfl

/-- The shift constraints in `Cᴳ` satisfy all laws because the
forgetful functor is faithful. -/
def shiftCore : ShiftMkCore (EquivariantObject G C) A where
  F := shift G C
  zero := shiftZero G C A
  add := shiftAdd G C A
  assoc_hom_app a b c X := by
    apply Hom.ext
    rw [comp_hom, comp_hom, eqToHom_hom]
    simpa only [shiftFunctorAdd', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
      eqToHom_app, assoc] using! shiftFunctorAdd_assoc_hom_app a b c X.obj
  zero_add_hom_app a X := by
    apply Hom.ext
    rw [comp_hom, eqToHom_hom]
    exact shiftFunctorAdd_zero_add_hom_app a X.obj
  add_zero_hom_app a X := by
    apply Hom.ext
    rw [comp_hom, eqToHom_hom]
    exact shiftFunctorAdd_add_zero_hom_app a X.obj

/-- The shift on `Cᴳ` induced by the equivariance of shift in `C`. -/
@[instance_reducible]
def hasShift : HasShift (EquivariantObject G C) A :=
  hasShiftMk _ _ (shiftCore G C A)

attribute [local instance] hasShift

/-- Forgetting equivariance commutes with shifts by the identity. -/
@[instance_reducible]
def forgetCommShift : (forget G C).CommShift A where
  commShiftIso n := Iso.refl _
  commShiftIso_zero := by
    ext X
    rw [CategoryTheory.Functor.CommShift.isoZero_hom_app]
    change 𝟙 _ = (shiftFunctorZero C A).hom.app X.obj ≫ (shiftFunctorZero C A).inv.app X.obj
    rw [Iso.hom_inv_id_app]
  commShiftIso_add a b := by
    ext X
    rw [CategoryTheory.Functor.CommShift.isoAdd_hom_app]
    change 𝟙 _ = (shiftFunctorAdd C a b).hom.app X.obj ≫ 𝟙 _ ≫
      (shiftFunctor C b).map (𝟙 _) ≫ (shiftFunctorAdd C a b).inv.app X.obj
    simp

instance shift_additive [Preadditive C] [HasBinaryProducts C]
    [∀ n : A, (shiftFunctor C n).Additive] (n : A) :
    (shiftFunctor (EquivariantObject G C) n).Additive where
  map_add := by
    intro X Y f g
    exact Hom.ext ((shiftFunctor C n).map_add (f := f.hom) (g := g.hom))

end CatLib.EquivariantObject
