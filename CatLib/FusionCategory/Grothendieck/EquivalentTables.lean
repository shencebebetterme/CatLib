module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.TensorCategory.Basic

/-! # Transport of fusion tables by tensor equivalences -/
@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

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
  let H := LinearEquiv.ofBijective (F.functor.mapLinearMap k (X:=c.rep) (Y:=a.rep⊗b.rep)) ⟨F.functor.map_injective,F.functor.map_surjective⟩
  calc
    _ = fusionMultiplicity k (F.functor.obj a.rep) (F.functor.obj b.rep) (F.functor.obj c.rep) :=
      fusionMultiplicity_congr k (q a) (q b) (q c)
    _ = Module.finrank k (F.functor.obj c.rep ⟶ F.functor.obj (a.rep⊗b.rep)) :=
      (Linear.homCongr k (Iso.refl _) (Functor.Monoidal.μIso F.functor _ _)).finrank_eq
    _ = _ := H.finrank_eq.symm

end CatLib
