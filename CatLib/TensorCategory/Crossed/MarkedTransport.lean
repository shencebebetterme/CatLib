/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:23:12 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.MarkedReduction
public import CatLib.TensorCategory.Crossed.Gauging.Crossed
public import CatLib.TensorCategory.Crossed.CrossedBaseChange

/-! # De-equivariantization descends to equivalence classes

Evaluate the marked comparison at the function algebra. Its naturality
for right translations gives the compatibility of the actions required
for braided crossed base change. This identifies any two choices of the
twisted-local presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging

open CategoryTheory MonoidalCategory BraidedCategory RightModules FiniteGroupRepresentations
open GaloisAlgebra Deequivariantization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {X Y : Marked.{v,w} k G}

local notation "U" => X.inclusion
local notation "V" => Y.inclusion
local notation "A" => algebra U
local notation "B" => algebra V
local notation "R" => functionAlgebra k G
local notation "ρ" => mapAction U R (rightTranslation k G)
local notation "σ" => mapAction V R (rightTranslation k G)

namespace Marked.Hom
variable (F : X ⟶ Y)

/-- The algebra comparison obtained by evaluating the marking. -/
def functionIso : B ≅ F.toFunctor.mapMon.obj A :=
  (Functor.mapMonNatIso F.square).app R ≪≫
    (Functor.mapMonCompIso (F := U) (G := F.toFunctor)).app R

omit [IsAlgClosed k] in
theorem functionIso_hom : F.functionIso.hom.hom = F.square.hom.app (R).X :=
  Category.comp_id _

omit [IsAlgClosed k] in
/-- Naturality at right translation gives the compatibility for base change. -/
theorem translation (g : G) :
    actHom B σ g ≫ F.functionIso.hom.hom =
      F.functionIso.hom.hom ≫ F.toFunctor.map (actHom A ρ g) := by
  rw [functionIso_hom]
  exact F.square.hom.naturality (actHom R (rightTranslation k G) g)

/-- Descend any marked braided tensor functor between the chosen fibers. -/
def descend (P : X.Reduction) (Q : Y.Reduction) : P.crossed ⟶ Q.crossed :=
  crossedBaseChange k F.toFunctor A B
    (functionAlgebra_connectedEtale U) (functionAlgebra_connectedEtale V)
    ρ σ F.functionIso F.translation P.crossing Q.crossing
    P.component Q.component P.quotient Q.quotient

end Marked.Hom

/-- Equivalent marked categories have equal de-equivariantizations as
classes of braided crossed categories. -/
theorem Marked.IsReduction.congr {x y : CrossedClasses.{v,w} k G}
    (hx : X.IsReduction x) (hy : Y.IsReduction y) (h : X.Equivalent Y) : x = y := by
  obtain ⟨F,eq⟩ := Marked.equivalent_iff.mp h
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  exact Quot.sound (r := Crossed.Equivalent) (crossed_equivalence_of_baseChange k F.toFunctor A B
    (functionAlgebra_connectedEtale U) (functionAlgebra_connectedEtale V)
    ρ σ F.functionIso F.translation P.crossing Q.crossing
    P.component Q.component P.quotient Q.quotient)

/-- A choice of the descended braiding and grading has no effect on
the crossed equivalence class. -/
theorem Marked.IsReduction.unique {x y : CrossedClasses.{v,w} k G}
    (hx : X.IsReduction x) (hy : X.IsReduction y) : x = y := by
  exact hx.congr hy ⟨𝟭 X.carrier, inferInstance, inferInstance, inferInstance,
    (U).rightUnitor.symm, inferInstanceAs (U).rightUnitor.inv.IsMonoidal⟩

/-- De-equivariantization by the function algebra, as a map on classes. -/
def deequivariantize : MarkedClasses.{v,w} k G → CrossedClasses.{v,w} k G :=
  Quot.lift (fun Y => Quot.mk _ Y.reduction.crossed) fun X Y h =>
    Marked.IsReduction.congr ⟨X.reduction,rfl⟩ ⟨Y.reduction,rfl⟩ h

/-- On representatives, de-equivariantization uses precisely the
twisted-local grading and quotient crossing. -/
theorem isReduction_deequivariantize (Y : Marked.{v,w} k G) :
    Y.IsReduction (deequivariantize (Quot.mk _ Y)) :=
  ⟨Y.reduction,rfl⟩

variable [NeZero (Fintype.card G : k)]

/-- Regauging the reduction recovers the marked category. -/
theorem equivariantize_deequivariantize (y : MarkedClasses.{v,w} k G) :
    equivariantize (deequivariantize y) = y :=
  Quot.inductionOn y (fun Y => Eq.symm (Quot.sound (r := Marked.Equivalent)
    (Marked.equivalent_iff.mpr ⟨Y.reduction.regauge, inferInstance⟩)))

end CatLib.Gauging
