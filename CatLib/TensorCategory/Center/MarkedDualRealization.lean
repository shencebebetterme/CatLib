/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:04:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.MarkedDualDescent
public import CatLib.TensorCategory.Center.MarkedDualTensor
public import CatLib.TensorCategory.Center.TensorIdeals
public import CatLib.TensorCategory.Center.PositiveAction

/-! # Realization of a specified equivalence of centers

For nonzero indecomposable finite multitensor categories over an
algebraically closed field, an equivalence of centers which reverses the
braiding is realized by the central action on a finite exact module.
A faithful column reduces one side to a finite tensor category. Symmetry
of the marked comparison then allows the same reduction on the other side.

See EGNO, *Tensor Categories*, §§7.12–7.16, and Kong–Zheng,
*The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib.RealizesCenterAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory FusionCenter MonoidallyIsomorphic BlockMorita
open Functor.LaxMonoidal
open scoped CatLib.SerreSubcategory
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v

section
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory A] [BraidedCategory B]

/-- The braiding equation with the reverse braiding on the target.
This uses the given tensorator of the functor. -/
def ReversesBraiding (P : A ⥤ B) [P.Monoidal] : Prop :=
  ∀ Y Z, μ P Y Z ≫ P.map (β_ Y Z).hom = (β_ (P.obj Z) (P.obj Y)).inv ≫ μ P Z Y

private theorem inverse {P : A ⥤ B} [p : P.Monoidal] [P.IsEquivalence]
    (hb : ReversesBraiding P) :
    letI : P.asEquivalence.functor.Monoidal := p
    letI := P.asEquivalence.inverseMonoidal
    ReversesBraiding P.asEquivalence.inverse := by
  let := reverseBraiding B
  let : P.asEquivalence.functor.Braided := { p with braided := hb }
  let := P.asEquivalence.inverseMonoidal
  let := inverseBraided P.asEquivalence
  let t := PositiveAction.reverseBoth P.asEquivalence.inverse
  let := reverseBraiding A
  let := reverseBraiding B
  let : P.asEquivalence.inverse.Braided := t
  exact fun Y Z => Functor.LaxBraided.braided (F := P.asEquivalence.inverse) Y Z

end

variable {k : Type*} [Field k] [IsAlgClosed k] {C X : Type v} [Category.{v} C] [Category.{v} X]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k X]
    (P : Center C ⥤ Center X) [p : P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]

private theorem reduce_source (hc : IsIndecomposableMultitensorCategory C) (nc : ¬ IsZero (𝟙_ C))
    (hb : ReversesBraiding P)
    (h : ∀ (D : Type v) [Category.{v} D] [FiniteTensorCategory k D]
      (Q : Center D ⥤ Center X) [Q.Monoidal] [Q.IsEquivalence] [Q.Additive] [Q.Linear k],
      ReversesBraiding Q → RealizesCenterAction k Q) : RealizesCenterAction k P := by
  obtain ⟨U,_,⟨i⟩⟩ := exists_simple_unit_retract k nc
  let M := Column i
  let := columnLinear k i
  let := columnFinite k i
  let D := (DualModuleCategory C M k)ᴹᵒᵖ
  let := diagonalTensor k i
  let hf := column_faithful k i hc
  let E := CentralEnd.moduleCenterEquivalence k hf
  let := E.equiv.inverseMonoidal
  let Q := E.equiv.inverse ⋙ P
  have q : MonoidallyIsomorphic (E.equiv.functor ⋙ Q) P :=
    (assoc _ _ _).symm.trans <| ((unit E.equiv).symm.whiskerRight P).trans
      ⟨P.leftUnitor, inferInstanceAs P.leftUnitor.hom.IsMonoidal⟩
  refine descend (columnExact k i) hf P Q q <| h D Q ?_
  let := reverseBraiding (Center X)
  let : P.Braided := { p with braided := hb }
  let := inverseBraided E.equiv
  exact fun Y Z => Functor.LaxBraided.braided (F := E.equiv.inverse ⋙ P) Y Z

/-- A specified anti-braided tensor equivalence of the centers of two
nonzero indecomposable finite multitensor categories is induced by a
finite exact module with an identification of its dual. -/
theorem of_multitensor (hc : IsIndecomposableMultitensorCategory C) (nc : ¬ IsZero (𝟙_ C))
    (hx : IsIndecomposableMultitensorCategory X) (nx : ¬ IsZero (𝟙_ X))
    (hb : ReversesBraiding P) : RealizesCenterAction k P := by
  apply reduce_source P hc nc hb
  intro D _ _ Q mon eq add lin br
  let : Q.asEquivalence.functor.Monoidal := mon
  let : Q.asEquivalence.functor.Additive := add
  let : Q.asEquivalence.functor.Linear k := lin
  let := Q.asEquivalence.inverseMonoidal
  let := Q.asEquivalence.inverse_additive
  let := Q.asEquivalence.inverseLinear k
  refine symm (P := Q.asEquivalence.inverse) Q ?_ hx (unit Q.asEquivalence).symm
  apply reduce_source Q.asEquivalence.inverse hx nx (inverse br)
  intro B _ _ F _ _ _ _ h
  exact of_tensor F h

attribute [local instance] FusionCenter.centerRigid

/-- Only the source needs to be known nonzero and indecomposable:
a center equivalence transports simplicity of the central unit. -/
theorem of_indecomposable (hc : IsIndecomposableMultitensorCategory C) (nc : ¬ IsZero (𝟙_ C))
    (hb : ReversesBraiding P) : RealizesCenterAction k P := by
  let := CentralEnd.finiteAbelian k C
  let := CentralEnd.finiteAbelian k X
  let := CentralEnd.isTensorOfIndecomposable k hc ⟨_,nc⟩
  let : Simple (𝟙_ (Center C)) := RingCategory.simpleUnit k
  let : Simple (P.obj (𝟙_ (Center C))) := simple_obj P _
  let : Simple (𝟙_ (Center X)) := Simple.of_iso (Functor.Monoidal.εIso P)
  obtain ⟨hx,nx⟩ := indecomposable_of_simple_central_unit (C := X)
  exact of_multitensor P hc nc hx nx hb

end CatLib.RealizesCenterAction
