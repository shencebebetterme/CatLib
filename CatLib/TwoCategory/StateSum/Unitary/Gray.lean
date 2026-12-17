/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:01:23 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Functors
public import CatLib.TwoCategory.StateSum.Unitary.Deloop
public import CatLib.TwoCategory.Gray.Braided.Loops
public import CatLib.TwoCategory.Fusion

/-! # Unitary interchange and the unitary braiding on loops

Unitary coherence for the tensor pseudofunctor forces unitarity of
the induced Eckmann–Hilton crossing. The proof factors the construction
into the two axes, the compositor, change of base and the two unit laws.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Bicategory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

theorem IsUnitaryIso.tensor {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
    [UnitaryMonoidalCategory C] {X Y P Q : C} {a : X ≅ Y} {b : P ≅ Q}
    (h : IsUnitaryIso a) (k : IsUnitaryIso b) : IsUnitaryIso (a ⊗ᵢ b) := by
  change dagger (a.hom ⊗ₘ b.hom) = a.inv ⊗ₘ b.inv
  rw [UnitaryMonoidalCategory.tensor_dagger,h,k]

namespace TwoCategory.Gray
open RelativeHalfBraiding

variable {B : Type*} [Bicategory B] [∀ X Y : B, DaggerCategory (X ⟶ Y)]
  [DaggerBicategory B]

/-- Both axes change order by unitary left and right unitors. -/
theorem axes_unitary {X : B} (f g : EndMonoidal X) :
    letI : DaggerCategory (EndMonoidal X × EndMonoidal X) := productDagger (X,X) (X,X)
    IsUnitaryIso (axes f g) :=
  Prod.ext ((DaggerBicategory.unitLeft g).trans (DaggerBicategory.unitRight g).symm)
    ((DaggerBicategory.unitRight f).trans (DaggerBicategory.unitLeft f).symm)

/-- Before identifying the two copies of the unit, the crossed pair of
tensorators already gives a unitary map. -/
theorem interchange_unitary {T : B × B ⥤ᵖ B} (h : DaggerPseudofunctor T) {I : B}
    (f g : EndMonoidal I) : IsUnitaryIso (interchange (tensorEnd T I) f g) := by
  let a : (I,I) ⟶ (I,I) := (𝟙 I,f)
  let b : (I,I) ⟶ (I,I) := (g,𝟙 I)
  let e : a ≫ b ≅ b ≫ a := axes f g
  have he : IsUnitaryIso e := axes_unitary f g
  exact ((h.compIso a b).symm).trans ((h.preserves he).trans (h.compIso b a))

omit [DaggerBicategory B] in
theorem base_unitary {X Y : B} (p : X = Y) {f g : EndMonoidal X}
    {a : f ⊗ g ≅ g ⊗ f} (h : IsUnitaryIso a) :
    IsUnitaryIso (mapCrossing (changeBase p) a) := by
  subst Y
  unfold IsUnitaryIso at *
  simpa [changeBase,mapCrossing] using h

omit [DaggerBicategory B] in
theorem endUnit_unitary {F : B ⥤ᵖ B} (h : F = Pseudofunctor.id B) (X : B)
    (p : F.obj X = X) (f : EndMonoidal X) : IsUnitaryIso ((endUnit h X p).app f) := by
  subst F
  exact IsUnitaryIso.refl _

namespace MonoidStructure
variable [Bicategory.Strict B] (G : MonoidStructure B)

omit [DaggerBicategory B] in
/-- The Gray interchange square is unitary on arbitrary 1-cells. -/
theorem interchanger_unitary (h : DaggerPseudofunctor G.tensor)
    {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') : IsUnitaryIso (G.interchanger f g) := by
  unfold interchanger
  exact (h.compIso _ _).symm.trans ((IsUnitaryIso.transport _).trans (h.compIso _ _))

omit [DaggerBicategory B] in
theorem unitors_left_unitary (f : EndMonoidal G.unit) :
    IsUnitaryIso (G.unitTensor.unitors.left.app f) := by
  change dagger (𝟙 _ ≫ (G.leftEnd.app f).hom) = (G.leftEnd.app f).inv ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  exact endUnit_unitary G.left G.unit (G.left_obj G.unit) f

omit [DaggerBicategory B] in
theorem unitors_right_unitary (f : EndMonoidal G.unit) :
    IsUnitaryIso (G.unitTensor.unitors.right.app f) := by
  change dagger (𝟙 _ ≫ (G.rightEnd.app f).hom) = (G.rightEnd.app f).inv ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  exact endUnit_unitary G.right G.unit (G.left_obj G.unit) f

/-- The actual braiding extracted from the tensor pseudofunctor on loops
is unitary, without postulating a dagger equation on the crossing. -/
theorem braiding_unitary (h : DaggerPseudofunctor G.tensor) (f g : EndMonoidal G.unit) :
    letI := G.braided
    IsUnitaryIso (BraidedCategory.braiding f g) := by
  have e := base_unitary (G.left_obj G.unit) (interchange_unitary h f g)
  rw [interchange_map] at e
  have l := G.unitors_left_unitary f
  have r := G.unitors_right_unitary g
  exact (l.tensor r).symm.trans (e.trans (r.tensor l))

end MonoidStructure
end TwoCategory.Gray

namespace TwoCategory.Gray.IsFusion
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear ℂ (X ⟶ Y)] [∀ X Y : B, CStarCategory (X ⟶ Y)]
  [CStarBicategory B] {G : MonoidStructure B}

/-- Combining the fusion and dagger hypotheses produces an intrinsic unitary
fusion category of loops at the tensor unit. -/
@[instance_reducible] def unitaryOmega (h : IsFusion ℂ G) :
    UnitaryFusionCategory (EndMonoidal G.unit) := by
  let := h.finite
  let := h.simple
  exact endUnitaryFusion G.unit

end TwoCategory.Gray.IsFusion
end CatLib
