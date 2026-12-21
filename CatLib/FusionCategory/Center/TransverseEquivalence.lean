/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:16:46 +08:00
-/
module

public import CatLib.FusionCategory.Center.Transversality
public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.FusionCategory.EssentialImage

/-! # Testing the induced unit after a change of center presentation -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem ClosedSimpleClasses.fpDim_comapEquivalence (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]
    (S : ClosedSimpleClasses k D) :
    (comapEquivalence k E S).fpDim = S.fpDim := by
  let j := Functor.FullyFaithful.ofFullyFaithful E.functor
  symm
  exact fpDim_eq_of_embedding _ _ E.functor j (fun i => FusionImage.simple k E.functor j i.rep)
    (fun X => (comapEquivalence_property k E S X).symm)
    (fun Z _ => ⟨E.inverse.obj Z,⟨E.counitIso.app Z⟩⟩)

namespace FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts FusionCategory.center
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)]
    (E : Center C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- A test on the images of all objects of S. The two Hom spaces live in
different categories, so this applies directly to a Morita equivalence. -/
theorem transversal_comap_iff (S : ClosedSimpleClasses k D) :
    Transversal k (ClosedSimpleClasses.comapEquivalence k E S).property
      (centralInductionObj k (𝟙_ C)) ↔ ∀ X, S.property X →
        Module.finrank k ((E.inverse.obj X).1 ⟶ 𝟙_ C) = Module.finrank k (X ⟶ 𝟙_ D) := by
  have adj (Y : Center C) := (adjointHomLinearEquiv k
    (inductionAdjunction (C := C) k).2 Y (𝟙_ C)).finrank_eq
  have unit (Y : Center C) (X : D) (i : E.functor.obj Y ≅ X) :
      Module.finrank k (Y ⟶ 𝟙_ (Center C)) = Module.finrank k (X ⟶ 𝟙_ D) := by
    let j := Functor.FullyFaithful.ofFullyFaithful E.functor
    exact (LinearEquiv.ofBijective (E.functor.mapLinearMap k) (j.map_bijective Y (𝟙_ _))).finrank_eq.trans
      (Linear.homCongr k i (Functor.Monoidal.εIso E.functor).symm).finrank_eq
  constructor
  · intro tr X hx
    have p := (ClosedSimpleClasses.comapEquivalence_property k E S (E.inverse.obj X)).mpr
      (S.property.prop_of_iso (E.counitIso.app X).symm hx)
    exact (adj _).symm.trans ((tr _ p).trans (unit _ X (E.counitIso.app X)))
  · intro t Y hy
    have d := t _ ((ClosedSimpleClasses.comapEquivalence_property k E S Y).mp hy)
    let i := (Center.forget C).mapIso (E.unitIso.app Y)
    exact (adj _).trans ((Linear.homCongr k i (Iso.refl _)).finrank_eq.trans
      (d.trans (unit Y _ (Iso.refl _)).symm))

end FusionCenter
end CatLib
