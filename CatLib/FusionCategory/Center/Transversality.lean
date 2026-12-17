/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:46:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidingSection
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Grading.TensorSupport
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Transversality to the induced unit in the Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section
variable {C : Type*} [Category* C] [MonoidalCategory C]
local notation "ZC" => Center C

/-- Every underlying arrow between objects of P is central. -/
def FullOn (P : ObjectProperty ZC) : Prop :=
  ∀ X Y : ZC, P X → P Y → ∀ f : X.1 ⟶ Y.1, ∀ V : C,
    f ▷ V ≫ (Y.2.β V).hom = (X.2.β V).hom ≫ V ◁ f

variable {P : ObjectProperty (Center C)}

theorem fullOn_iff : FullOn P ↔ (P.ι ⋙ Center.forget C).Full := by
  constructor
  · intro h
    constructor
    intro X Y f
    exact ⟨ObjectProperty.homMk ⟨f,h _ _ X.property Y.property f⟩,rfl⟩
  intro h X Y x y f V
  obtain ⟨g,rfl⟩ := h.map_surjective (X := ⟨X,x⟩) (Y := ⟨Y,y⟩) f
  exact g.hom.comm V

theorem fullOn_braidingImage (b : BraidedCategory C) : FullOn (braidingImage b) := by
  intro X Y x y f V
  rw [(braidingImage_iff b X).mp x,(braidingImage_iff b Y).mp y]
  exact b.braiding_naturality_left f V

end

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "ZC" => Center C
local notation "A" => centralInductionObj k (𝟙_ C)

/-- Nikshych, Definition 3.1, in terms of Hom multiplicities. -/
def Transversal (P : ObjectProperty ZC) (L : ZC) : Prop :=
  ∀ X : ZC, P X → Module.finrank k (X ⟶ L) = Module.finrank k (X ⟶ 𝟙_ ZC)

variable {P : ObjectProperty (Center C)}

omit [Fintype (SimpleClass C)] in
theorem fullOn_iff_finrank :
    FullOn P ↔ ∀ X Y : ZC, P X → P Y →
      Module.finrank k (X ⟶ Y) = Module.finrank k (X.1 ⟶ Y.1) := by
  let := FusionCategory.center k C
  constructor
  · intro h X Y x y
    exact (LinearEquiv.ofBijective ((Center.forget C).mapLinearMap k (X := X) (Y := Y))
      ⟨(Center.forget C).map_injective, fun f => ⟨⟨f,h X Y x y f⟩,rfl⟩⟩).finrank_eq
  intro h X Y x y f V
  let M := (Center.forget C).mapLinearMap k (X := X) (Y := Y)
  have surj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h _ _ x y)).mp
      (Center.forget C).map_injective
  obtain ⟨g,rfl⟩ := surj f
  exact g.comm V

omit [IsAlgClosed k] [CharZero k] in
private theorem bend {B : Type*} [Category* B] [FusionCategory k B] (X Y : B) :
    Module.finrank k ((Yᘁ : B) ⊗ X ⟶ 𝟙_ B) = Module.finrank k (X ⟶ Y) :=
  ((tensorLeftHomLinearEquiv k X Y (Yᘁ) (𝟙_ B)).trans
    (Linear.homCongr k (Iso.refl X) (ρ_ Y))).finrank_eq

/-- The right adjunction tests transversality on maps to the unit.
Bending one leg tests all maps in the subcategory. -/
theorem transversal_iff_fullOn (hp : IsTensorSubcategory P) :
    Transversal k P (A) ↔ FullOn P := by
  let := FusionCategory.center k C
  have adj (X : ZC) : Module.finrank k (X ⟶ A) = Module.finrank k (X.1 ⟶ 𝟙_ C) :=
    (adjointHomLinearEquiv k (inductionAdjunction (C := C) k).2 X (𝟙_ C)).finrank_eq
  rw [fullOn_iff_finrank k]
  constructor
  · intro h X Y x y
    have e := h ((Yᘁ : ZC) ⊗ X) (hp.tensor (hp.dual y).2 x)
    rw [adj] at e
    exact (bend k X Y).symm.trans (e.symm.trans (bend k X.1 Y.1))
  intro h X x
  exact (adj X).trans (h X _ x hp.unit).symm

end CatLib.FusionCenter
