/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:57:24 +08:00
-/
module

public import CatLib.TensorCategory.Center.MarkedDual
public import CatLib.TensorCategory.Center.PrescribedMorita
public import CatLib.FusionCategory.Center.Unreverse

/-! # Realization on a module dual in the simple-unit case

The prescribed Morita theorem supplies the realization with both tensor
products reversed. We undo these reversals on the comparison as well as
on the categories.

See Davydov–Nikshych, Theorem 4.1, and Kong–Zheng,
*The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory FusionCenter MonoidallyIsomorphic CenterOpposite
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v

namespace CenterOpposite
variable {X Y : Type*} [Category* X] [Category* Y] [MonoidalCategory X] [MonoidalCategory Y]

theorem functor_unreverse :
    MonoidallyIsomorphic (functor X ⋙ unreverse X) (𝟭 (Center X)) := by
  apply cancel (functor X)
  exact (assoc _ _ _).trans <| (unreverse_functor.whiskerLeft _).trans <|
    (MonoidallyIsomorphic.rightUnitor _).trans (MonoidallyIsomorphic.symm
      ⟨(functor X).leftUnitor, inferInstanceAs (functor X).leftUnitor.hom.IsMonoidal⟩)

/-- Simultaneous unreversal commutes with transport of central objects. -/
theorem unreversed_transport (F : Xᴹᵒᵖ ⥤ Yᴹᵒᵖ) [F.Monoidal] [F.IsEquivalence] :
    MonoidallyIsomorphic (mapEquivalence (unreversedFunctor F) ⋙ functor Y)
      (functor X ⋙ mapEquivalence F) := by
  let U := unreversedFunctor F
  let : U.asEquivalence.functor.Monoidal := inferInstanceAs U.Monoidal
  have w : MonoidallyIsomorphic
      ((unreverse X ⋙ mapEquivalence U) ⋙ functor Y) (mapEquivalence F) :=
    unreverse_transport U.asEquivalence
  have t : MonoidallyIsomorphic (𝟭 _ ⋙ mapEquivalence U) (mapEquivalence U) :=
    ⟨(mapEquivalence U).leftUnitor, inferInstanceAs (mapEquivalence U).leftUnitor.hom.IsMonoidal⟩
  exact (((t.symm.trans (functor_unreverse.symm.whiskerRight _)).trans
    (assoc _ _ _)).whiskerRight _).trans <| (assoc _ _ _).trans (w.whiskerLeft _)

end CenterOpposite

namespace RealizesCenterAction
variable {k : Type*} [Field k] [IsAlgClosed k] {C X : Type v} [Category.{v} C] [Category.{v} X]
    [FiniteTensorCategory k C] [FiniteTensorCategory k X]
    (P : Center C ⥤ Center X) [pmon : P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]

/-- The realization theorem for finite tensor categories, in the order
of functional composition. -/
theorem of_tensor (hb : ∀ Y Z, Functor.LaxMonoidal.μ P Y Z ≫ P.map (β_ Y Z).hom =
    (β_ (P.obj Z) (P.obj Y)).inv ≫ Functor.LaxMonoidal.μ P Z Y) :
    RealizesCenterAction k P := by
  let := FiniteTensorCategory.reverseTensor k X
  let O := CenterOpposite.functor X
  let : O.Additive := ⟨fun {_ _ _ _} => rfl⟩
  let : O.Linear k := ⟨fun _ _ => rfl⟩
  let E : LinearBraidedEquivalence k (Center C) (Center Xᴹᵒᵖ) := by
    letI := reverseBraiding (Center X)
    letI : P.Braided := { pmon with braided := hb }
    letI : O.Braided := CenterOpposite.braided
    exact { equiv := (P ⋙ O).asEquivalence
            braided := inferInstanceAs (P ⋙ O).Braided
            additive := inferInstanceAs (P ⋙ O).Additive
            linear := inferInstanceAs ((P ⋙ O).Linear k) }
  obtain ⟨M, _, _, _, _, _, _, ex, _, hf, F, mon, _, add, lin, w⟩ := CentralEnd.realize E.symm
  let : F.asEquivalence.functor.Monoidal := mon
  let : F.asEquivalence.functor.Linear k := lin
  let d := MoritaDualEquivalence.ofReverse (C := C) (M := M) k F.asEquivalence
  let B := DualModuleCategory C M k
  let U := unreversedFunctor F
  let : U.Additive := ⟨fun {_ _ _ _} => congrArg Quiver.Hom.unmop (F.map_add)⟩
  let : U.Linear k := ⟨fun f r => congrArg Quiver.Hom.unmop (F.map_smul r f.mop)⟩
  let (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
  let J := centerAction C M k
  let T := CenterOpposite.functor B
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ex,d.exists_nonzero,U,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  let : E.equiv.functor.Monoidal := E.braided.toMonoidal
  let := E.equiv.inverseMonoidal
  have a : MonoidallyIsomorphic (E.equiv.inverse ⋙ J ⋙ T) (mapEquivalence F) := w
  have l : MonoidallyIsomorphic (𝟭 _ ⋙ J ⋙ T) (J ⋙ T) :=
    ⟨(J ⋙ T).leftUnitor, inferInstanceAs (J ⋙ T).leftUnitor.hom.IsMonoidal⟩
  have b : MonoidallyIsomorphic (J ⋙ T) ((P ⋙ O) ⋙ mapEquivalence F) :=
    l.symm.trans <| ((unit E.equiv).whiskerRight _).trans <| (assoc _ _ _).trans <|
      a.whiskerLeft E.equiv.functor
  exact cancel T <| b.trans <| (assoc _ _ _).trans <|
    ((unreversed_transport F).symm.whiskerLeft P).trans (assoc _ _ _).symm

end RealizesCenterAction
end CatLib
