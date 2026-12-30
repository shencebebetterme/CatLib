/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:13:11 +08:00
-/
module

public import CatLib.CategoryTheory.UnderInitial
public import CatLib.FusionCategory.DominantComparison
public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.EtaleImage

/-! # Algebra extensions under a dominant braided tensor functor

For a dominant braided tensor functor with right adjoint `R`, the
canonical assignment `B ↦ (R(𝟙) ⟶ R(B))` is an equivalence of
commutative algebra categories. It restricts to an equivalence on
connected étale algebras, including all algebra maps over the base.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F)

namespace IsDominant
local notation "A₀" => R.mapMon.obj (Mon.trivial D)
local notation "ha" => induced_condensable (k := k) a

include dom a in
/-- Commutative algebras in the target are canonically equivalent to
commutative algebras under the induced unit. -/
theorem commMon_under :
    letI := laxBraidedRightAdjoint a
    (underInitial R.mapCommMon (IsInitial.ofUnique (CommMon.trivial D))).IsEquivalence := by
  let := laxBraidedRightAdjoint a
  let := (ha).1.1
  obtain ⟨E, f, hf⟩ := dom.exists_forgetIso (k := k) a
  let := inverseBraided E.equiv
  let p := E.equiv.mapCommMon.trans (LocalModules.extensionEquivalence (A₀).X)
  exact underInitial_isEquivalence _ p
    (Functor.mapCommMonNatIso f ≪≫ Functor.mapCommMonCompIso)

include dom a in
/-- Detect connected étaleness of an algebra in the target on its
underlying algebra in the source. -/
theorem connectedEtale_rightAdjoint_iff (B : CommMon D) :
    letI := laxBraidedRightAdjoint a
    connectedEtale k C (R.mapCommMon.obj B) ↔ connectedEtale k D B := by
  let := laxBraidedRightAdjoint a
  let := (ha).1.1
  obtain ⟨E, f, hf⟩ := dom.exists_forgetIso (k := k) a
  let T := E.equiv.functor.mapCommMon.obj B
  let g : R.mapCommMon.obj B ≅ (LocalModules.ambientAlgebra (A₀).X).obj T :=
    (Functor.mapCommMonNatIso f ≪≫ Functor.mapCommMonCompIso).app B
  constructor
  · intro h
    have e := (connectedEtale k C).prop_of_iso g h
    have t := (LocalModules.ambientAlgebra_connectedEtale_iff k (A₀).X (ha).1.2 T).mp e
    exact IsConnectedEtaleAlgebraObject.of_map E.equiv.functor E.equiv.fullyFaithfulFunctor
      (A := B.X) t
  · exact fun h => IsConnectedEtaleAlgebraObject.rightAdjoint a (A := B.X) h

/-- The full equivalence on connected étale algebra objects. Its functor
sends `B` to the arrow obtained by applying `R` to `𝟙 ⟶ B`. -/
def connectedEtale_under :
    letI := (ha).1.1
    (connectedEtale k D).FullSubcategory ≌
      ((connectedEtale k C).inverseImage (Under.forget (CommMon.mk (A₀).X))).FullSubcategory := by
  let := (ha).1.1
  let := laxBraidedRightAdjoint a
  let H := underInitial R.mapCommMon (IsInitial.ofUnique (CommMon.trivial D))
  letI : H.IsEquivalence := dom.commMon_under (k := k) a
  exact H.asEquivalence.congrFullSubcategory (funext fun B =>
    propext (dom.connectedEtale_rightAdjoint_iff (k := k) a B))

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
