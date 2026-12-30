/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:49:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterForget
public import CatLib.TensorCategory.Deequivariantization.CentralTransport
public import CatLib.TensorCategory.Deequivariantization.EquivariantBaseChange

/-! # Change of a central functor

A tensor functor `F : C ⥤ D` over a braided category `R` intertwines
the designated central functors `J : R ⥤ Z(C)` and `K : R ⥤ Z(D)`.
Evaluation at a commutative algebra `A` gives a central identification
`UK(A) ≅ F(UJ(A))`. Naturality intertwines every group action on `A`,
in particular the right translations of `kᴳ`.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GaloisAlgebra
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {R C D : Type*} [Category* R] [Category* C] [Category* D]
    [MonoidalCategory R] [BraidedCategory R] [MonoidalCategory C] [MonoidalCategory D]

/-- A tensor functor over `R`. Its monoidal comparison on underlying
objects intertwines the specified crossings against every `F(X)`. -/
structure CentralSquare (J : R ⥤ Center C) (K : R ⥤ Center D) (F : C ⥤ D)
    [J.Braided] [K.Braided] [F.Monoidal] where
  /-- The isomorphism `UK ≅ F ∘ UJ`. -/
  iso : K ⋙ Center.forget D ≅ (J ⋙ Center.forget C) ⋙ F
  /-- Compatibility with unit and tensor product. -/
  monoidal : iso.hom.IsMonoidal
  /-- Compatibility of `c_{K(V),F(X)}` with `F(c_{J(V),X})`. -/
  central (V : R) (X : C) :
    ((K.obj V).2.β (F.obj X)).hom ≫ F.obj X ◁ iso.hom.app V ≫ μ F X (J.obj V).1 =
      iso.hom.app V ▷ F.obj X ≫ μ F (J.obj V).1 X ≫ F.map ((J.obj V).2.β X).hom

namespace CentralSquare

variable {J : R ⥤ Center C} {K : R ⥤ Center D} {F : C ⥤ D}
    [J.Braided] [K.Braided] [F.Monoidal] (s : CentralSquare J K F)

local notation "U" => (J ⋙ Center.forget C)
local notation "V" => (K ⋙ Center.forget D)

attribute [instance] monoidal

variable (A : Mon R)

/-- Evaluation at `A` yields an isomorphism of the corresponding algebras. -/
def algebraIso : (V).mapMon.obj A ≅ F.mapMon.obj ((U).mapMon.obj A) :=
  (Functor.mapMonNatIso s.iso).app A ≪≫ (Functor.mapMonCompIso (F := U) (G := F)).app A

@[simp] theorem algebraIso_hom : (s.algebraIso A).hom.hom = s.iso.hom.app A.X := by
  change s.iso.hom.app A.X ≫ 𝟙 _ = _
  rw [Category.comp_id]

variable [IsCommMonObj A.X]

/-- Evaluation gives the data required for the tensor functor `C_{UJ(A)} ⥤ D_{UK(A)}`. -/
def baseChange :
    letI := mapCentralStructure J A
    letI := mapCentralStructure K A
    CentralMonObj.BaseChange F ((U).mapMon.obj A) ((V).mapMon.obj A) := by
  letI := mapCentralStructure J A
  letI := mapCentralStructure K A
  refine ⟨s.algebraIso A, fun X => ?_⟩
  rw [algebraIso_hom]
  exact s.central A.X X

/-- Naturality identifies both actions, without any additional compatibility
hypothesis on the automorphisms of `A`. -/
theorem intertwines {G : Type*} [Group G] (ρ : G →* End A) :
    letI := mapCentralStructure J A
    letI := mapCentralStructure K A
    (s.baseChange A).Intertwines (mapAction (U) A ρ) (mapAction (V) A ρ) := by
  intro g
  change (V).map (actHom A ρ g) ≫ (s.algebraIso A).hom.hom =
    (s.algebraIso A).hom.hom ≫ F.map ((U).map (actHom A ρ g))
  rw [algebraIso_hom]
  exact s.iso.hom.naturality (actHom A ρ g)

section Equivalence
variable [F.IsEquivalence] (e : K ≅ J ⋙ FusionCenter.mapEquivalence F)

/-- Forget a comparison in the centers, preserving its underlying components. -/
def underlyingIso : (V) ≅ (U) ⋙ F :=
  NatIso.ofComponents (fun X => (Center.forget D).mapIso (e.app X))
    (fun f => congrArg Center.Hom.f (e.hom.naturality f))

/-- Central monoidality can be checked after forgetting to the base.
The canonical comparison for transport identifies the two tensorators. -/
theorem underlyingIso_monoidal_iff :
    (underlyingIso e).hom.IsMonoidal ↔ e.hom.IsMonoidal := by
  let a := Functor.associator J (FusionCenter.mapEquivalence F) (Center.forget D)
  let b := Functor.isoWhiskerLeft J (FusionCenter.mapEquivalenceForgetIso F)
  let c := Functor.associator J (Center.forget C) F
  let t := a ≪≫ b ≪≫ c.symm
  let : t.hom.IsMonoidal := (inferInstance : NatTrans.IsMonoidal
    ((Functor.associator J (FusionCenter.mapEquivalence F) (Center.forget D)).hom ≫
      Functor.whiskerLeft J (FusionCenter.mapEquivalenceForgetIso F).hom ≫
      (Functor.associator J (Center.forget C) F).inv))
  have p : (underlyingIso e).hom = Functor.whiskerRight e.hom (Center.forget D) ≫ t.hom := by
    apply NatTrans.ext
    funext X
    change (e.hom.app X).f = (e.hom.app X).f ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
  rw [p]
  constructor
  · intro h
    let : (Functor.whiskerRight e.hom (Center.forget D)).IsMonoidal := by
      have d : ((Functor.whiskerRight e.hom (Center.forget D) ≫ t.hom) ≫ t.inv).IsMonoidal :=
        inferInstance
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using d
    exact isMonoidal_of_whiskerRight (Center.forget D) _
  · intro h
    infer_instance

variable [e.hom.IsMonoidal]

/-- A monoidal identification of the central functors after transporting
along a tensor equivalence exhibits it as a tensor functor over `R`. -/
def ofEquivalence : CentralSquare J K F where
  iso := underlyingIso e
  monoidal := (underlyingIso_monoidal_iff e).mpr inferInstance
  central W X := by
    have eq := (e.hom.app W).comm (F.obj X)
    change _ ≫ (RelativeCenter.extendedCrossing F
      (RelativeHalfBraiding.ofTensorFunctor F (J.obj W))).hom.app (F.obj X) = _ at eq
    rw [RelativeCenter.extendedCrossing_image] at eq
    change _ ≫ F.obj X ◁ (e.hom.app W).f ≫ _ = (e.hom.app W).f ▷ _ ≫ _ ≫ _
    rw [← Category.assoc, ← eq]
    change (_ ≫ μ F _ _ ≫ F.map _ ≫ δ F _ _) ≫ μ F _ _ = _
    simp only [Category.assoc, δ_μ, Category.comp_id]

end Equivalence
end CentralSquare
end CatLib
