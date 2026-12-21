/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:13:53 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Forget
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Both bicategories of equivalences are 2-groupoids -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b d : Bool}


theorem quasiInverse {X Y : Obj.{v,u} b false} (F : Arrow X Y) :
    ∃ G : Arrow Y X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
  let e := F.obj.asEquivalence
  let : e.functor.Monoidal := F.mon
  let : e.functor.Additive := F.add
  let : e.functor.Linear ℂ := F.linear
  let := e.inverseMonoidal
  let G : Arrow Y X := {
    obj := e.inverse
    braided p := by
      let := X.braid p
      let := Y.braid p
      let : e.functor.Braided := F.asBraided p
      let := inverseBraided e
      exact Functor.LaxBraided.braided (F := e.inverse)
    unitary h := Bool.noConfusion h }
  let : e.unitIso.hom.IsMonoidal := inferInstanceAs e.unit.IsMonoidal
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  exact ⟨G,⟨cellIso e.unitIso⟩,⟨cellIso e.counitIso⟩⟩

theorem all_equivalences {X Y : Obj.{v,u} b d} (F : Arrow X Y) :
    ∃ e : Bicategory.Equivalence X Y, e.hom = F := by
  cases d
  · obtain ⟨G,⟨u⟩,⟨c⟩⟩ := quasiInverse F
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c,rfl⟩
  · obtain ⟨G,⟨u⟩,⟨c⟩⟩ := quasiInverse F.forget
    obtain ⟨H,⟨i⟩⟩ := replace G
    let P := (forget b).toPseudofunctor
    have := local_equivalence X X
    have := local_equivalence Y Y
    let s : 𝟙 X ≅ F ≫ H := (P.mapFunctor X X).preimageIso
      (u ≪≫ (show Arrow.comp F.forget G ≅ Arrow.comp F.forget H.forget from
        Bicategory.whiskerLeftIso (a := X.forget) (b := Y.forget) (c := X.forget) F.forget i.symm))
    let t : H ≫ F ≅ 𝟙 Y := (P.mapFunctor Y Y).preimageIso
      ((show Arrow.comp H.forget F.forget ≅ Arrow.comp G F.forget from
        Bicategory.whiskerRightIso (a := Y.forget) (b := X.forget) (c := Y.forget) i F.forget) ≪≫ c)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit s t,rfl⟩

end CatLib.Unitary.EquivalenceGroupoid
