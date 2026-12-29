/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:52:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwistMarking

public import CatLib.FusionCategory.Grading.LiftDescentReindex

/-! # Comparing two presentations after rescaling

A graded comparison identifies the degrees through a group isomorphism.
Rescaling the target associators and the source associators by the
pulled back scalars preserves the same binary comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G H : Type u} [Field k] [IsAlgClosed k] [Group G] [Group H]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k H C} {Q : PicardMultiplication k G C}

/-- Graded pieces of a coherent multiplication. -/
abbrev piecesSystem (a : P.CoherentReassociation) : HomogeneousSystem k H a.pieces :=
  a.property.1.system a.identityCorrection

variable {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (e : H ≃* G) (p : a.piecesSystem.Comparison (b.piecesSystem.reindex e))
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z)
local notation "F" => p.equiv.functor
local notation "A" => CoherentReassociation.twist a (hz.comap e.toMonoidHom)
local notation "B" => CoherentReassociation.twist b hz

omit [IsAlgClosed k] in
/-- The two rescalings introduce the same multiplier on both sides. -/
theorem scaled_associativity {A₀ B₀ : Type*} [Category* A₀] [Category* B₀]
    [Preadditive A₀] [Preadditive B₀] [Linear k A₀] [Linear k B₀]
    [MonoidalCategory A₀] [MonoidalCategory B₀]
    (T : A₀ ⥤ B₀) [T.Additive] [T.Linear k] [T.Monoidal] (X Y Z : A₀)
    {f : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)}
    {g : (T.obj X ⊗ T.obj Y) ⊗ T.obj Z ⟶ T.obj X ⊗ (T.obj Y ⊗ T.obj Z)}
    {s t : kˣ} (h : s = t)
    (hf : f = s • (α_ X Y Z).hom)
    (hg : g = t • (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom) :
    μ T X Y ▷ T.obj Z ≫ μ T (X ⊗ Y) Z ≫ T.map f =
      g ≫ T.obj X ◁ μ T Y Z ≫ μ T X (Y ⊗ Z) := by
  rw [hf,hg,h,Functor.map_units_smul,Linear.comp_units_smul,Linear.comp_units_smul,
    Linear.units_smul_comp,Functor.LaxMonoidal.associativity]

/-- Reconstruct the unit comparison while retaining all the tensorators. -/
def twistComparison :
    (A).piecesSystem.Comparison ((B).piecesSystem.reindex e) where
  equiv := p.equiv
  additive := p.additive
  linear := p.linear
  degree := p.degree
  monoidal := by
    let T : (A).pieces ⥤ (B).pieces := F
    let i : 𝟙_ (B).pieces ≅ T.obj (𝟙_ (A).pieces) :=
      (b.unitChange (B)).symm ≪≫ εIso F ≪≫ (F).mapIso (a.unitChange (A))
    let t (X Y : (A).pieces) : T.obj X ⊗ T.obj Y ≅ T.obj (X ⊗ Y) := μIso F X Y
    have d (x : a.pieces) : e x.degree = ((F).obj x).degree :=
      (e.symm_apply_eq.mp (p.degree x)).symm
    have q (X Y Z : a.pieces) : z (e X.degree) (e Y.degree) (e Z.degree) =
        z ((F).obj X).degree ((F).obj Y).degree ((F).obj Z).degree := by rw [d,d,d]
    exact (coreMonoidalOfAssociativity T i t (fun f g => μ_natural F f g)
      (fun X Y Z => scaled_associativity F X Y Z (q X Y Z)
        (a.twist_associator (hz.comap e.toMonoidHom) X Y Z)
        (b.twist_associator hz ((F).obj X) ((F).obj Y) ((F).obj Z)))).toMonoidal

end CatLib.PicardMultiplication.CoherentReassociation
