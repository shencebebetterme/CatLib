/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:13:11 +08:00
-/
module

public import CatLib.FusionCategory.DominantCondensation
public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.TensorCategory.Dominance.Separability

/-! # Algebra extensions under a dominant braided tensor functor

For a dominant braided tensor functor with right adjoint `R`, the
canonical assignment `B ↦ (R(𝟙) ⟶ R(B))` is an equivalence of
commutative algebra categories. It restricts to connected étale
algebras as soon as the induced unit is separable. The same
conclusion holds for extensions under any commutative algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

namespace IsDominant

section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)

local notation "A₀" => R.mapMon.obj (Mon.trivial D)

/-- The comparison under the induced unit on connected étale algebras,
over an arbitrary field. -/
def connectedEtale_under_of_separable (base : IsSeparableAlgebraObject (A₀).X) :
    letI : IsCommMonObj (A₀).X := rightAdjoint_comm a (CommMon.trivial D).X
    (connectedEtale k D).FullSubcategory ≌
      ((connectedEtale k C).inverseImage (Under.forget (CommMon.mk (A₀).X))).FullSubcategory := by
  let : IsCommMonObj (A₀).X := rightAdjoint_comm a (CommMon.trivial D).X
  let := laxBraidedRightAdjoint a
  let H := underInitial R.mapCommMon (IsInitial.ofUnique (CommMon.trivial D))
  letI : H.IsEquivalence := dom.commMon_under (k := k) a
  exact H.asEquivalence.congrFullSubcategory (funext fun B =>
    propext (dom.connectedEtale_rightAdjoint_iff_of_separable (k := k) a base B))

/-- The same restriction on both sides for extensions of a fixed
commutative algebra. Only the target of each extension has to be connected étale. -/
def connectedEtale_extensions (base : IsSeparableAlgebraObject (A₀).X) (B : CommMon D) :
    letI := laxBraidedRightAdjoint a
    ((connectedEtale k D).inverseImage (Under.forget B)).FullSubcategory ≌
      ((connectedEtale k C).inverseImage
        (Under.forget (R.mapCommMon.obj B))).FullSubcategory := by
  let := laxBraidedRightAdjoint a
  let H := Under.post (X := B) R.mapCommMon
  letI : H.IsEquivalence := dom.commMon_extensions (k := k) a B
  exact H.asEquivalence.congrFullSubcategory (funext fun T =>
    propext (dom.connectedEtale_rightAdjoint_iff_of_separable (k := k) a base T.right))

include dom a in
/-- A single extension with connected étale target lifts even if the
induced unit is not known to be separable. -/
theorem lift_algebraMap {B : D} [MonObj B] [IsCommMonObj B] {Y : C} [MonObj Y]
    (hy : IsConnectedEtaleAlgebraObject k Y) (g : R.mapMon.obj (Mon.mk B) ⟶ Mon.mk Y) :
    ∃ (Z : D) (_ : MonObj Z) (_ : IsConnectedEtaleAlgebraObject k Z)
      (f : Mon.mk B ⟶ Mon.mk Z) (i : R.mapMon.obj (Mon.mk Z) ≅ Mon.mk Y),
      R.mapMon.map f ≫ i.hom = g := by
  let := hy.1.1
  let := laxBraidedRightAdjoint a
  let p : R.mapCommMon.obj (CommMon.mk B) ⟶ CommMon.mk Y := CommMon.homMk g
  let H := Under.post (X := CommMon.mk B) R.mapCommMon
  let : H.IsEquivalence := dom.commMon_extensions (k := k) a (CommMon.mk B)
  let Z := H.objPreimage (Under.mk p)
  let e : H.obj Z ≅ Under.mk p := H.objObjPreimageIso _
  let i : R.mapCommMon.obj Z.right ≅ CommMon.mk Y := (Under.forget _).mapIso e
  have hz := dom.connectedEtale_of_rightAdjoint (k := k) a Z.right
    ((connectedEtale k C).prop_of_iso i.symm (show connectedEtale k C (CommMon.mk Y) from hy))
  exact ⟨Z.right.X, Z.right.mon, hz, Z.hom.hom, (CommMon.forget₂Mon C).mapIso i,
    congrArg (·.hom) (Under.w e.hom)⟩

end

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F)

local notation "A₀" => R.mapMon.obj (Mon.trivial D)
local notation "ha" => induced_condensable (k := k) a

include dom a in
/-- Over an algebraically closed field of characteristic zero the
separability hypothesis is automatic for fusion categories. -/
theorem connectedEtale_rightAdjoint_iff (B : CommMon D) :
    letI := laxBraidedRightAdjoint a
    connectedEtale k C (R.mapCommMon.obj B) ↔ connectedEtale k D B :=
  dom.connectedEtale_rightAdjoint_iff_of_separable (k := k) a (ha).1.2 B

/-- The full equivalence on connected étale algebra objects. Its functor
sends `B` to the arrow obtained by applying `R` to `𝟙 ⟶ B`. -/
def connectedEtale_under :
    letI := (ha).1.1
    (connectedEtale k D).FullSubcategory ≌
      ((connectedEtale k C).inverseImage (Under.forget (CommMon.mk (A₀).X))).FullSubcategory :=
  dom.connectedEtale_under_of_separable (k := k) a (ha).1.2

@[simp] theorem connectedEtale_under_obj (B : (connectedEtale k D).FullSubcategory) :
    letI := (ha).1.1
    ((dom.connectedEtale_under (k := k) a).functor.obj B).obj.right.toMon =
      R.mapMon.obj B.obj.toMon := rfl

@[simp] theorem connectedEtale_under_map {B B' : (connectedEtale k D).FullSubcategory} (f : B ⟶ B') :
    letI := (ha).1.1
    ((dom.connectedEtale_under (k := k) a).functor.map f).hom.right.hom =
      R.mapMon.map f.hom.hom := rfl

end IsDominant
end CatLib
