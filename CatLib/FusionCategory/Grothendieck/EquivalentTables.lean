/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:44:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.TensorCategory.Basic

/-! # Transport of fusion tables by tensor equivalences -/
@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]

/-- A fully faithful linear tensor functor preserves dim Hom(Z,X ⊗ Y)
by the tensor comparison and the linear isomorphism on Hom spaces. -/
theorem fusionMultiplicity_map (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Abelian D] [Linear k D] [MonoidalCategory D] (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] [F.Linear k] [F.Monoidal] (X Y Z : C) :
    fusionMultiplicity k (F.obj X) (F.obj Y) (F.obj Z) = fusionMultiplicity k X Y Z := by
  let H := LinearEquiv.ofBijective (F.mapLinearMap k (X := Z) (Y := X ⊗ Y))
    ⟨F.map_injective, F.map_surjective⟩
  exact ((Linear.homCongr k (Iso.refl (F.obj Z)) (Functor.Monoidal.μIso F X Y)).finrank_eq).trans
    H.finrank_eq.symm

variable [FusionCategory k C] [FusionCategory k D]

/-- A linear tensor equivalence preserves the integral tensor, keeping
the labels of the simple classes along the induced bijection. -/
theorem categoryTable_of_equivalence (F : C ≌ D) [F.functor.Additive] [F.functor.Linear k] [F.functor.Monoidal]
    {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    categoryTable k (e.trans (SimpleClass.equivOfEquivalence F))=categoryTable k e := by
  funext i j l
  let a := e i
  let b := e j
  let c := e l
  let q := SimpleClass.mapRepIso F.functor
  calc
    _ = fusionMultiplicity k (F.functor.obj a.rep) (F.functor.obj b.rep) (F.functor.obj c.rep) :=
      fusionMultiplicity_congr k (q a) (q b) (q c)
    _ = _ := fusionMultiplicity_map k F.functor _ _ _

end CatLib
