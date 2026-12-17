/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Two
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Twist

/-! # Order-two equivariance of a semisimple module category

A tensor involution is presented by the coherent comparison from the
identity to the composite. Applying a twisted module equivalence twice
then gives an ordinary module autoequivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Diagram

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (F : C ⥤ C) [F.Monoidal]

/-- The comparison for the square of a tensor involution. The equations
are its tensor, unit and triple-product conditions. -/
structure Involution where
  sq : 𝟭 C ≅ F ⋙ F
  tensor (X Y : C) : sq.hom.app (X ⊗ Y) ≫ F.map (δ F X Y) ≫ δ F (F.obj X) (F.obj Y) =
    sq.hom.app X ⊗ₘ sq.hom.app Y
  unit : sq.hom.app (𝟙_ C) ≫ F.map (η F) ≫ η F = 𝟙 _
  triple (X : C) : F.map (sq.hom.app X) = sq.hom.app (F.obj X)

variable {F} [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (s : Involution F) (M : SemisimpleModuleModel.{u} ℂ C)

namespace Involution

/-- The twice-restricted category is equivalent to the original module
category by the identity functor with lineator supplied by the square. -/
def untwist (s : Involution F) : ModuleEquivalence C ((M.restrict F).restrict F).carrier M.carrier := by
  let T : ((M.restrict F).restrict F).carrier ⥤ M.carrier := 𝟭 M.carrier
  letI : T.LaxLeftLinear C := {
    μₗ X m := s.sq.hom.app X ⊵ₗ (show M.carrier from m)
    μₗ_naturality_left := by
      intro X Y f m
      change f ⊵ₗ (show M.carrier from m) ≫ s.sq.hom.app Y ⊵ₗ (show M.carrier from m) =
        s.sq.hom.app X ⊵ₗ (show M.carrier from m) ≫ F.map (F.map f) ⊵ₗ (show M.carrier from m)
      rw [← comp_actionHomLeft, ← comp_actionHomLeft]
      exact congrArg (fun t => t ⊵ₗ (show M.carrier from m)) (s.sq.hom.naturality f)
    μₗ_naturality_right := by
      intro X m n f
      exact action_exchange (s.sq.hom.app X) (show (show M.carrier from m) ⟶
        (show M.carrier from n) from f)
    μₗ_associativity := by
      intro X Y m
      let n : M.carrier := m
      change s.sq.hom.app (X ⊗ Y) ⊵ₗ n ≫ F.map (δ F X Y) ⊵ₗ n ≫
          δ F (F.obj X) (F.obj Y) ⊵ₗ n ≫ (αₗ (F.obj (F.obj X)) (F.obj (F.obj Y)) n).hom =
        (αₗ X Y n).hom ≫ X ⊴ₗ (s.sq.hom.app Y ⊵ₗ n) ≫ s.sq.hom.app X ⊵ₗ (F.obj (F.obj Y) ⊙ₗ n)
      rw [← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, Category.assoc, s.tensor]
      have nat := actionAssocIso_hom_naturality (s.sq.hom.app X) (s.sq.hom.app Y) (𝟙 n)
      simp only [actionHom_def', actionHomRight_id, Category.id_comp] at nat
      exact nat
    μₗ_unitality := by
      intro m
      let n : M.carrier := m
      change (λₗ[C] n).hom = s.sq.hom.app (𝟙_ C) ⊵ₗ n ≫ F.map (η F) ⊵ₗ n ≫ η F ⊵ₗ n ≫ (λₗ[C] n).hom
      rw [← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, Category.assoc, s.unit]
      simp }
  letI (X : C) (m : ((M.restrict F).restrict F).carrier) : IsIso (μₗ T X m) :=
    inferInstanceAs (IsIso (s.sq.hom.app X ⊵ₗ (show M.carrier from m)))
  exact { toFunctor := T
          linear := ModuleInternalHom.leftLinearOfIsIso (C := C) T
          isEquivalence := inferInstanceAs (𝟭 M.carrier).IsEquivalence }

variable {M} (U : ModuleEquivalence C M.carrier (M.restrict F).carrier)

/-- The square of U, viewed as a genuine module autoequivalence. -/
def square (s : Involution F) (U : ModuleEquivalence C M.carrier (M.restrict F).carrier) :
    ModuleEquivalence C M.carrier M.carrier := by
  let V : ModuleEquivalence C (M.restrict F).carrier ((M.restrict F).restrict F).carrier := {
    toModuleFunctor := RestrictAction.restrict (M := M.carrier) (N := (M.restrict F).carrier)
      F U.toModuleFunctor
    isEquivalence := U.isEquivalence }
  exact (U.trans V).trans (untwist M s)

open HeckeRules Actions
attribute [local instance] mixedAbelian mixedLinear mixedFinite mixedFusion
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local instance involutionRigid : RigidCategory D := (mixedFusion M).rigid

/-- No nontrivial invertible object survives the exceptional dimension row. -/
theorem trivial (H : HeckeRules C) (h : HeckeCenter C) (hm : H.Lifts M .r2)
    (P : D) (inv : IsTensorInvertible P) : Nonempty (P ≅ 𝟙_ D) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  let : Simple P := inv.simple
  obtain ⟨e,R,_,_⟩ := h.mixed_exceptional H hm
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of P)
  let p : (e i).rep ≅ P := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso P
  have d := fusionFPDim_rep_of_invertible ℂ (e i) (inv.of_iso p.symm)
  have dim := (R.dim i).symm.trans d
  have hi0 : i = 0 := by
    fin_cases i <;> norm_num [Row.dim, Row.a, Row.b] at dim ⊢ <;> linarith [Real.sqrt_nonneg 5, Real.goldenRatio_pos]
  subst i
  exact ⟨p.symm ≪≫ R.unitIso⟩

theorem identity (H : HeckeRules C) (h : HeckeCenter C) (hm : H.Lifts M .r2)
    (W : ModuleEquivalence C M.carrier M.carrier) :
    Nonempty (W.toModuleFunctor ≅ ModuleFunctor.id C M.carrier) := by
  let : W.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ W.toModuleFunctor
  let f : K := ⟨W.toModuleFunctor, ModuleFunctor.equiv_rightExactLinear ℂ W⟩
  let g : K := ⟨W.inverse.toModuleFunctor, ModuleFunctor.inverse_rightExactLinear ℂ W⟩
  let a : f ⊗ g ≅ 𝟙_ K := ObjectProperty.isoMk _ W.unitIso.symm
  let b : g ⊗ f ≅ 𝟙_ K := ObjectProperty.isoMk _ W.counitIso
  have inv : IsTensorInvertible (mop (mop f) : D) :=
    ⟨mop (mop g), ⟨a.mop.mop⟩, ⟨b.mop.mop⟩⟩
  obtain ⟨r⟩ := trivial H h hm _ inv
  exact ⟨(rightExactModuleFunctor C M.carrier M.carrier ℂ).ι.mapIso r.unmop.unmop⟩

/-- A twisted equivalence fixes the unlooped vertex of the rank-two
action. Only its compatibility with a single generator is used. -/
theorem fixed (H : HeckeRules C) (swap : H.Reverses F) (hm : H.Lifts M .r2)
    (U : ModuleEquivalence C M.carrier (M.restrict F).carrier) :
    ∃ i : SimpleClass M.carrier, Nonempty ((show M.carrier from U.toFunctor.obj i.rep) ≅ i.rep) := by
  let : U.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : U.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ U.toModuleFunctor
  obtain ⟨f, hf⟩ := hm
  change Fin 2 ≃ SimpleClass M.carrier at f
  change ∀ c (i j : Fin 2), moduleActionMatrix ℂ (H.e (generator c)).rep (f i) (f j) =
    (rank2.N c i j : ℤ) at hf
  let t : SimpleClass M.carrier := SimpleClass.mapEquivalence U.toFunctor (f 0)
  have he : moduleActionMatrix ℂ (F.obj (H.e (generator 0)).rep) t t = (0 : ℤ) :=
    (ModuleEquivalence.moduleActionMatrix_map ℂ U (H.e (generator 0)).rep (f 0) (f 0)).trans
      ((hf 0 0 0).trans (by decide))
  obtain ⟨v⟩ := swap 0
  have hx : moduleActionMatrix ℂ (H.e (generator (rev 0))).rep t t = (0 : ℤ) :=
    (congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl t.rep)
      ((actionRight C t.rep).mapIso v.symm)).finrank_eq).trans he
  obtain ⟨i, hi⟩ := f.surjective t
  rw [← hi, hf] at hx
  have e : i = 0 := by
    fin_cases i
    · rfl
    · exact False.elim ((by decide : (rank2.N (rev 0) 1 1 : ℤ) ≠ 0) hx)
  subst i
  let v : (show M.carrier from U.toFunctor.obj (f 0).rep) ≅ t.rep :=
    (SimpleClass.mapRepIso U.toFunctor (f 0)).symm
  exact ⟨f 0, ⟨v ≪≫ eqToIso (congrArg (fun j : SimpleClass M.carrier => j.rep) hi.symm)⟩⟩

end Involution
end CatLib.MoritaClassification.Diagram
