/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:45:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionConjugation
public import CatLib.TensorCategory.Module.InductionSymmetry
public import CatLib.TensorCategory.Center.FiniteBraidedLift
public import CatLib.TensorCategory.Module.ActionEnd.Operations

/-! # The normalized symmetry is invariant under equivalence of module categories -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter MonoidallyIsomorphic BraidedAutEquivClass
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]
    {M N : Type*} [Category.{v} M] [Category.{v} N] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
set_option backward.isDefEq.respectTransparency false

section
variable {B C D L : Type*} [Category* B] [Category* C] [Category* D] [Category* L]
    [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory L]
    (A : B ⥤ B) [A.Monoidal] (S : C ⥤ B) [S.Monoidal]
    {F : B ⥤ D} [F.Monoidal] {G : B ⥤ L} [G.Monoidal]
    (P : D ⥤ L) [P.Monoidal]
    {H Q : B ⥤ C} [H.Monoidal] [Q.Monoidal]

/-- A change of target does not affect the normalization by a section. -/
theorem normalized_congr [Functor.IsEquivalence (S ⋙ G)]
    (t : MonoidallyIsomorphic G (F ⋙ P))
    (x : MonoidallyIsomorphic (H ⋙ S ⋙ F) (A ⋙ F))
    (y : MonoidallyIsomorphic (Q ⋙ S ⋙ G) (A ⋙ G)) :
    MonoidallyIsomorphic H Q := by
  apply MonoidallyIsomorphic.cancel (S ⋙ G)
  exact ((t.whiskerLeft S).whiskerLeft H).trans <|
    ((assoc S F P).symm.whiskerLeft H).trans <|
    (assoc _ _ _).symm.trans <| (x.whiskerRight _).trans <|
    (assoc _ _ _).trans <| (t.symm.whiskerLeft A).trans y.symm

end

attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
local notation "J" => centerAction C M k
local notation "D" => DualModuleCategory C M k
local notation "K" => (reverseBraided (A := C) ⋙ J) ⋙ Center.forget (D)
local notation "U" => Center.forget C
variable (a : (reverseBraided (A := C) ⋙ centerAction C M k ⋙
    Center.forget (DualModuleCategory C M k)).IsEquivalence)
    (b : (reverseBraided (A := C) ⋙ centerAction C N k ⋙
    Center.forget (DualModuleCategory C N k)).IsEquivalence)

omit [IsAlgClosed k] [FiniteAbelianCategory k M] in
theorem forget_stabilizer (H : LinearBraidedEquivalence k (Center C) (Center C))
    (w : of H = (inductionStabilizer k a).val) :
    MonoidallyIsomorphic ((H.equiv.functor ⋙ U) ⋙ reverseBraided (A := C) ⋙
      (J) ⋙ Center.forget (D)) (exchange C ⋙ (J) ⋙ Center.forget (D)) := by
  let : Functor.IsEquivalence (K) := a
  have s := (inductionStabilizer_eq_iff k a H).mp w
  exact ((assoc _ _ _).symm.whiskerLeft _).trans <|
    (assoc _ _ _).trans <| ((induction_forget (K)).symm.whiskerLeft _).trans <|
    (assoc _ _ _).symm.trans <| (s.whiskerRight _).trans (assoc _ _ _)

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
/-- The center symmetry of an invertible module is independent of the
module presentation, even without a balancing twist. -/
theorem stabilizer_of_moduleEquivalence (T : ModuleEquivalence C M N) :
    inductionStabilizer k a = inductionStabilizer k b := by
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let H := Quotient.out (inductionStabilizer k a).val
  let Q := Quotient.out (inductionStabilizer k b).val
  have x : of H = (inductionStabilizer k a).val := Quotient.out_eq _
  have y : of Q = (inductionStabilizer k b).val := Quotient.out_eq _
  apply Subtype.ext
  rw [← x,← y]
  apply of_eq_iff.mpr
  apply finite_lift_unique H Q
  exact normalized_congr (exchange C) (reverseBraided (A := C)) (T.dualEquivalence k).functor
    (ModuleFunctor.conjugate_action T k) (forget_stabilizer a H x) (forget_stabilizer b Q y)

end CatLib.DualModuleCategory
