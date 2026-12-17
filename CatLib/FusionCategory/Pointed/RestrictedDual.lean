/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:30:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.DiagonalCenterEquivalence
public import CatLib.TensorCategory.Module.ExactPairDominant
public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor
public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.FusionCategory.Pointed.DiagonalQuotient
public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.FusionCategory.MoritaWitness

/-! # Restricting a Morita witness to a fusion subcategory

The proof of EGNO 9.7.9(i) starts with a Morita partner P of the ambient
category. Restricting the module action produces a multifusion quotient
of P. Each diagonal block is Morita equivalent to the given subcategory.
This construction also applies to nilpotent and cyclically nilpotent P.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite Limits BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- Reversal of the tensor order and reparametrization of the source
by an equivalence preserve dominance. -/
theorem IsDominant.reversed_comp {C D P : Type*} [Category* C] [Category* D] [Category* P]
    {F : C ⥤ D} (h : IsDominant F) (E : P ⥤ Cᴹᵒᵖ) [E.IsEquivalence] :
    IsDominant (E ⋙ reversedFunctor F) := by
  let : (mopFunctor D).IsEquivalence := (unmopEquiv D).isEquivalence_inverse
  intro Y
  obtain ⟨X,W,i,p,hi,hp⟩ := h Y.unmop
  let e := (reversedFunctor F).mapIso (E.objObjPreimageIso (mop X))
  exact ⟨E.objPreimage (mop X), mop W, (mopFunctor D).map i ≫ e.inv,
    (mopFunctor D).map p, mono_comp ((mopFunctor D).map i) _, inferInstanceAs
      (Epi ((mopFunctor D).map p))⟩

/-- A nonzero unit in a multifusion category has a simple summand. -/
theorem exists_simple_unit_retract (k : Type*) [Field k] {B : Type*} [Category* B]
    [MultifusionCategory k B] (nonzero : ¬ IsZero (𝟙_ B)) :
    ∃ (U : B) (_ : Simple U), Nonempty (Retract U (𝟙_ B)) := by
  obtain ⟨U,s,i,mi⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nonzero
  have ss : IsFiniteSemisimple (𝟙_ B) := IsMultifusionCategory.semisimple k _
  obtain ⟨r,hr⟩ := ss.simple_map_retract
    (show i ≠ 0 from fun z => Simple.not_isZero U (IsZero.of_mono_eq_zero i z))
  exact ⟨U,s,⟨⟨i,r,hr⟩⟩⟩

universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]
    {P : Type*} [Category* P] [FusionCategory k P]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full]

include F in
/-- For any full tensor functor into D and any Morita partner P of D,
some multifusion quotient of P has a diagonal Morita equivalent to C. -/
theorem HaveEquivalentCenters.exists_restricted_diagonal (centers : HaveEquivalentCenters k D P) :
    ∃ (B : Type (max u v w)) (_ : Category.{max v w} B) (_ : MultifusionCategory k B)
      (L : P ⥤ B) (_ : L.Additive) (_ : L.Monoidal) (_ : L.Linear k),
      IsDominant L ∧ ∃ (U : B) (_ : Simple U) (p : Retract U (𝟙_ B)),
        letI := blockFusion k p
        HaveEquivalentCenters k C (Block p p) := by
  have mor := categoricallyMoritaEquivalent_iff_equivalentCenters.mpr centers
  obtain ⟨M,_,_,_,_,_,_,exactM,_,⟨e⟩⟩ := mor.exists_finite_faithful
  let : Projective (𝟙_ D) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  have ss := exactM.semisimple k
  have nz := e.exists_nonzero
  let := RestrictAction.action F M
  let := RestrictAction.linearOfTensorFunctor F M k
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  have dom := dualTensorFunctor_dominant_of_full k F M exactM ex
  let := DualModuleCategory.multifusion (C := C) k ss
  let B := (DualModuleCategory C M k)ᴹᵒᵖ
  let : MultifusionCategory k B := MultifusionCategory.reverseTensor k (DualModuleCategory C M k)
  let H := dualTensorFunctor k F M
  let E := e.reverseEquivalence.functor
  let L := E ⋙ reversedFunctor H
  let : L.Monoidal := inferInstanceAs (e.reverseEquivalence.functor ⋙
    reversedFunctor (dualTensorFunctor k F M)).Monoidal
  let : L.Additive := inferInstanceAs (e.reverseEquivalence.functor ⋙
    unmopFunctor _ ⋙ dualTensorFunctor k F M ⋙ mopFunctor _).Additive
  let : L.Linear k := inferInstanceAs ((e.reverseEquivalence.functor ⋙
    unmopFunctor _ ⋙ dualTensorFunctor k F M ⋙ mopFunctor _).Linear k)
  refine ⟨B, inferInstance, inferInstance, L, inferInstance, inferInstance, inferInstance,
    dom.reversed_comp e.reverseEquivalence.functor, ?_⟩
  have nonzero : ¬ IsZero (𝟙_ B) := DualModuleCategory.reverse_unit_nonzero k ex nz
  obtain ⟨U,s,⟨p⟩⟩ := exists_simple_unit_retract (B := B) k nonzero
  exact ⟨U,s,p,DualModuleCategory.diagonal_equivalentCenters k ex nz p⟩

end CatLib
