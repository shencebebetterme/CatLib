/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Restriction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.DiagramSymmetry
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwistedBlock
public import CatLib.FusionCategory.Morita.TwistedTranslations

/-! # The Hecke trace of the reversed action

On the category of right equivariant functors, a left translation
is an object of the double dual. The comparison is fully faithful.
Consequently tensor multiplication and the permutation of labels
determine the pairing of the translated rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory SemisimpleModuleModel Actions
open scoped MonoidalLeftAction BimoduleFlip
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)
    (M : SemisimpleModuleModel.{0} ℂ C)
    (F : C ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
local notation "D" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
local notation "J" => doubleDualAction ℂ C M.carrier
local notation "b" => evaluationBimodule ℂ C M.carrier
local notation "s" => Twisted.bimodule F M
attribute [local instance] Twisted.right Twisted.bimodule
attribute [local instance high] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

local instance addRight (Y : Dᴹᵒᵖ) : (actionLeft M.carrier Y).Additive :=
  evaluationRight_additive ℂ C M.carrier Y.unmop
local instance linRight (Y : Dᴹᵒᵖ) : (actionLeft M.carrier Y).Linear ℂ :=
  evaluationRight_linear ℂ C M.carrier Y.unmop
local instance addTwisted (Y : Dᴹᵒᵖ) : (actionLeft N Y).Additive :=
  evaluationRight_additive ℂ C M.carrier Y.unmop
local instance linTwisted (Y : Dᴹᵒᵖ) : (actionLeft N Y).Linear ℂ :=
  evaluationRight_linear ℂ C M.carrier Y.unmop

abbrev leftRow (X : C) := (b).flip.rightTranslations.obj (mop X)

private def rowEquiv (X Y A B : C) :
    ((leftRow M Y).comp (leftRow M X) ⟶ (leftRow M B).comp (leftRow M A)) ≃ₗ[ℂ]
      ((J).obj X ⊗ (J).obj Y ⟶ (J).obj A ⊗ (J).obj B) where
  toFun f := by
    let a := f.hom
    have r := f.comm
    letI : MonoidalLeftAction Dᴹᵒᵖ M.carrier := evaluationAction ℂ C M.carrier
    exact (ObjectProperty.homMk
      (show ((J).obj X ⊗ (J).obj Y).unmop.obj ⟶ ((J).obj A ⊗ (J).obj B).unmop.obj from
        ⟨a,fun y m => r y m⟩)).mop
  invFun g := by
    refine ⟨?_, ?_⟩
    · letI : MonoidalLeftAction Dᴹᵒᵖ M.carrier := evaluationAction ℂ C M.carrier
      exact g.unmop.hom.hom
    · let : MonoidalLeftAction Dᴹᵒᵖ M.carrier := evaluationAction ℂ C M.carrier
      exact fun y m => g.unmop.hom.comm y m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem row_dim (X Y A B : C) :
    Module.finrank ℂ ((leftRow M Y).comp (leftRow M X) ⟶
      (leftRow M B).comp (leftRow M A)) = Module.finrank ℂ (X ⊗ Y ⟶ A ⊗ B) := by
  obtain ⟨m⟩ := M.nonzero
  have hf : IsFaithfulModuleCategory C M.carrier :=
    faithful_of_nonzero ℂ ⟨m.rep, Simple.not_isZero m.rep⟩
  let := doubleDualIsEquivalenceOfFaithful ℂ hf
  let (m : M.carrier) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let K := doubleDualAction ℂ C M.carrier
  let v := LinearEquiv.ofBijective (K.mapLinearMap ℂ (X := X ⊗ Y) (Y := A ⊗ B))
    (K.asEquivalence.fullyFaithfulFunctor.map_bijective _ _)
  exact ((rowEquiv M X Y A B) ≪≫ₗ Linear.homCongr ℂ (Functor.Monoidal.μIso K X Y)
    (Functor.Monoidal.μIso K A B) ≪≫ₗ v.symm).finrank_eq

private theorem tensor_product_dim (i j k l : Fin 24) :
    Module.finrank ℂ ((H.e i).rep ⊗ (H.e j).rep ⟶ (H.e k).rep ⊗ (H.e l).rep) =
    ∑ a, rank24.paths (word j) i a * rank24.paths (word l) k a := by
  let := Fintype.ofEquiv (Fin 24) H.e
  have laws := categoryTable_laws ℂ H.e
  rw [← H.unit, Equiv.symm_apply_apply] at laws
  have ss := IsMultifusionCategory.semisimple (C := C) (k := ℂ)
  have q := (ss ((H.e k).rep ⊗ (H.e l).rep)).finrank_map_sum ℂ (𝟭 C) ((H.e i).rep ⊗ (H.e j).rep)
  rw [← H.e.sum_comp] at q
  refine q.trans (Finset.sum_congr rfl fun a _ => ?_)
  change Module.finrank ℂ ((H.e a).rep ⟶ (H.e k).rep ⊗ (H.e l).rep) *
    Module.finrank ℂ ((H.e i).rep ⊗ (H.e j).rep ⟶ (H.e a).rep) = _
  rw [← (ss _).finrank_simple_swap ℂ (H.e a),mul_comm,
    ← table_eq_paths laws H.fusion, ← table_eq_paths laws H.fusion]
  rfl

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

private def restrictedRow (X : C) :
    (s).flip.rightTranslations.obj (mop X) ≅ leftRow M (F.obj X) := by
  let T := (s).flip.rightTranslations.obj (mop X)
  let U := leftRow M (F.obj X)
  let v : T.toFunctor ≅ U.toFunctor := Iso.refl _
  have eq : IsModuleNatTrans Dᴹᵒᵖ v.hom := by
    intro Y m
    change inv (μₗ Y.unmop.obj.toFunctor (F.obj X) m) ≫ 𝟙 _ =
      Y.unmop.obj.toFunctor.map (𝟙 _) ≫ δₗ Y.unmop.obj.toFunctor (F.obj X) m
    rw [Category.comp_id, Y.unmop.obj.toFunctor.map_id, Category.id_comp]
    exact IsIso.inv_eq_of_hom_inv_id (μₗ_comp_δₗ ..)
  exact ModuleFunctor.isoMk v eq (eq.inv v)

theorem joint_C_trace (swap : H.Reverses F) (i j : Fin 24) :
    let X (u : Fin 24) := leftRow M (H.e u).rep
    ∑ k : Fin 24, Module.finrank ℂ
      ((X i).comp ((s).flip.rightTranslations.obj (mop (H.e k).rep)) ⟶
      ((b).flip.rightTranslations.obj (mop (H.e k).rep)).comp (X j)) =
        TwistedGram.heckeCount i j := by
  have gens (c : Color) : Nonempty (F.obj (H.gen c).rep ≅ (H.reversed.gen c).rep) := by
    change Nonempty (F.obj (H.gen c).rep ≅ (H.e (sigma (generator c))).rep)
    rw [sigma_generator]
    exact swap c
  refine Finset.sum_congr rfl fun k _ => ?_
  have p : F.obj (H.e k).rep ≅ (H.e (sigma k)).rep :=
    (H.preserves_labels H.reversed F gens k).some
  have q := (ModuleFunctor.precompose (leftRow M (H.e i).rep) M.carrier).mapIso
    (restrictedRow M F (H.e k).rep)
  refine (Linear.homCongr ℂ q (Iso.refl _)).finrank_eq.trans ?_
  refine (row_dim M (F.obj (H.e k).rep) (H.e i).rep (H.e j).rep (H.e k).rep).trans ?_
  exact (Linear.homCongr ℂ (p ▷ᵢ (H.e i).rep) (Iso.refl _)).finrank_eq.trans
    (H.tensor_product_dim (sigma k) i j k)

end CatLib.MoritaClassification.HeckeRules
