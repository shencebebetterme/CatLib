/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:23:12 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.MarkedReduction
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

/-- Equivalent marked categories have equal de-equivariantizations as
classes of braided crossed categories. -/
theorem Marked.IsReduction.congr {x y : CrossedClasses.{v,w} k G}
    (hx : X.IsReduction x) (hy : Y.IsReduction y) (h : X.Equivalent Y) : x = y := by
  obtain ⟨F,eq,br,lin,i,mono⟩ := h
  let := eq
  let := br
  let := lin
  let := mono
  let j : B ≅ F.mapMon.obj A :=
    (Functor.mapMonNatIso i).app R ≪≫ (Functor.mapMonCompIso (F := U) (G := F)).app R
  have ij : j.hom.hom = i.hom.app (R).X := Category.comp_id _
  have compat (g : G) : actHom B σ g ≫ j.hom.hom = j.hom.hom ≫ F.map (actHom A ρ g) := by
    rw [ij]
    exact i.hom.naturality (actHom R (rightTranslation k G) g)
  obtain ⟨γ,b,c₁,q₁,rfl⟩ := hx
  obtain ⟨τ,d,c₂,q₂,rfl⟩ := hy
  exact Quot.sound (r := Crossed.Equivalent) (crossed_equivalence_of_baseChange k F A B
    (functionAlgebra_connectedEtale U) (functionAlgebra_connectedEtale V)
    ρ σ j compat b d c₁ c₂ q₁ q₂)

/-- A choice of the descended braiding and grading has no effect on
the crossed equivalence class. -/
theorem Marked.IsReduction.unique {x y : CrossedClasses.{v,w} k G}
    (hx : X.IsReduction x) (hy : X.IsReduction y) : x = y := by
  exact hx.congr hy ⟨𝟭 X.carrier, inferInstance, inferInstance, inferInstance,
    (U).rightUnitor.symm, inferInstanceAs (U).rightUnitor.inv.IsMonoidal⟩

variable [NeZero (Fintype.card G : k)]

/-- De-equivariantization by the function algebra, as a map on classes. -/
def deequivariantize : MarkedClasses.{v,w} k G → CrossedClasses.{v,w} k G :=
  Quot.lift (fun Y => Y.exists_reduction.choose) fun X Y h =>
    X.exists_reduction.choose_spec.1.congr Y.exists_reduction.choose_spec.1 h

/-- On representatives, de-equivariantization uses precisely the
twisted-local grading and quotient crossing. -/
theorem isReduction_deequivariantize (Y : Marked.{v,w} k G) :
    Y.IsReduction (deequivariantize (Quot.mk _ Y)) :=
  Y.exists_reduction.choose_spec.1

/-- Regauging the reduction recovers the marked category. -/
theorem equivariantize_deequivariantize (y : MarkedClasses.{v,w} k G) :
    equivariantize (deequivariantize y) = y :=
  Quot.inductionOn y (fun Y => Y.exists_reduction.choose_spec.2)

end CatLib.Gauging
