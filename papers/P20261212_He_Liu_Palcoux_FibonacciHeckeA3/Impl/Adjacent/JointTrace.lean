/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Mixed
public import CatLib.FusionCategory.Finiteness.ModuleRestriction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Based
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.TensorCategory.Module.ExactCenterBimodule
public import CatLib.TensorCategory.Module.RestrictedBimodule
public import CatLib.TensorCategory.Module.Conjugation

/-! # The evaluation trace on the reverse dual

A module equivalence and restriction give two tensor equivalences of
endomorphism categories. Comparing them gives a based automorphism of the
exceptional table. Transporting the mixed row along the module equivalence
then reduces the whole trace to the multiplication in that table.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleFunctor DualModuleCategory
open HeckeCenter.Exceptional
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

private def weight (i : Fin 7) := based i 6 6

private theorem possibilities (τ : Equiv.Perm (Fin 7))
    (p : ∀ i j k, based (τ i) (τ j) (τ k) = based i j k) :
    τ = 1 ∨ ∀ i, τ i = ![0,2,1,4,3,5,6] i := by
  have h6 : τ 6 = 6 :=
    (show ∀ k, based k k k = based 6 6 6 → k = 6 by decide +kernel) _ (p 6 6 6)
  have same (i : Fin 7) : weight (τ i) = weight i := by
    simpa only [weight,h6] using p i 6 6
  have h0 : τ 0 = 0 := (show ∀ k, weight k = weight 0 → k = 0 by decide +kernel) _ (same 0)
  have h1 : τ 1 = 1 ∨ τ 1 = 2 :=
    (show ∀ k, weight k = weight 1 → k = 1 ∨ k = 2 by decide +kernel) _ (same 1)
  have h2 : τ 2 = 1 ∨ τ 2 = 2 :=
    (show ∀ k, weight k = weight 2 → k = 1 ∨ k = 2 by decide +kernel) _ (same 2)
  have h3 : τ 3 = 3 ∨ τ 3 = 4 :=
    (show ∀ k, weight k = weight 3 → k = 3 ∨ k = 4 by decide +kernel) _ (same 3)
  have h4 : τ 4 = 3 ∨ τ 4 = 4 :=
    (show ∀ k, weight k = weight 4 → k = 3 ∨ k = 4 by decide +kernel) _ (same 4)
  have h5 : τ 5 = 5 := (show ∀ k, weight k = weight 5 → k = 5 by decide +kernel) _ (same 5)
  have a := τ.injective.ne (show (1 : Fin 7) ≠ 2 by decide)
  have b := τ.injective.ne (show (3 : Fin 7) ≠ 4 by decide)
  have q := p 1 2 4
  have cases : (τ 1 = 1 ∧ τ 2 = 2 ∧ τ 3 = 3 ∧ τ 4 = 4) ∨
      (τ 1 = 2 ∧ τ 2 = 1 ∧ τ 3 = 4 ∧ τ 4 = 3) := by
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h4 with h4|h4 <;>
      rw [h1,h2,h4] at q <;> first | omega | contradiction
  have all (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with ⟨s,t,u,v⟩|⟨s,t,u,v⟩
  · left
    ext i
    rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0,s,t,u,v,h5,h6] <;> rfl
  right
  intro i
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0,s,t,u,v,h5,h6] <;> rfl

private theorem transpose_trace (τ : Equiv.Perm (Fin 7))
    (p : τ = 1 ∨ ∀ i, τ i = ![0,2,1,4,3,5,6] i) (i j : Fin 7) :
    ∑ k, ∑ l, based i (τ k) l * based k j l =
      ∑ k, ∑ l, based k i l * based j (τ k) l := by
  rcases p with rfl|p
  · revert i j
    decide +kernel
  simp only [p]
  revert i j
  decide +kernel

section
variable {A B : Type*} [Category* A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
    [Category* B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
    (S T : A ⥤ B) [S.IsEquivalence] [T.IsEquivalence]
    [S.Additive] [T.Additive] [S.Linear ℂ] [T.Linear ℂ] [S.Monoidal] [T.Monoidal]

private theorem compare_transports (e : Fin 7 ≃ SimpleClass A) (eq : categoryTable ℂ e = based) :
    ∃ τ : Equiv.Perm (Fin 7),
      (τ = 1 ∨ ∀ i, τ i = ![0,2,1,4,3,5,6] i) ∧
      ∀ k, Nonempty (S.obj (e k).rep ≅ T.obj (e (τ k)).rep) := by
  let s := e.trans (SimpleClass.equivOfEquivalence S.asEquivalence)
  let t := e.trans (SimpleClass.equivOfEquivalence T.asEquivalence)
  let τ := s.trans t.symm
  let a (i) : S.obj (e i).rep ≅ T.obj (e (τ i)).rep :=
    (SimpleClass.mapRepIso S (e i)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (t.apply_symm_apply (s i)).symm) ≪≫
      SimpleClass.mapRepIso T (e (τ i))
  refine ⟨τ,possibilities τ ?_,fun i => ⟨a i⟩⟩
  intro i j k
  rw [← eq]
  unfold categoryTable
  rw [← fusionMultiplicity_map ℂ T,← fusionMultiplicity_congr ℂ (a i) (a j) (a k),
    fusionMultiplicity_map]

end

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (M : SemisimpleModuleModel.{u} ℂ C)
    (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (U : ModuleEquivalence C M.carrier (M.restrict F).carrier)
local notation "D" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
local notation "D'" => RightExactModuleFunctor C N N ℂ
attribute [local instance] mixedAbelian mixedFinite

variable (e : Fin 7 ≃ SimpleClass (RightExactModuleFunctor C M.carrier M.carrier ℂ)) (eq : categoryTable ℂ e = based)
include eq in
private theorem product_hom (i j k l : Fin 7) :
    Module.finrank ℂ ((e i).rep ⊗ (e j).rep ⟶ (e k).rep ⊗ (e l).rep) =
      ∑ a, based i j a * based k l a := by
  let := Fintype.ofEquiv (Fin 7) e
  have ss := (mixedSemisimple M M).1
  have q := (ss ((e k).rep ⊗ (e l).rep)).finrank_map_sum ℂ (𝟭 D) ((e i).rep ⊗ (e j).rep)
  rw [← e.sum_comp] at q
  refine q.trans ?_
  rw [← eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  change Module.finrank ℂ ((e a).rep ⟶ (e k).rep ⊗ (e l).rep) *
    Module.finrank ℂ ((e i).rep ⊗ (e j).rep ⟶ (e a).rep) = _
  rw [← (ss _).finrank_simple_swap ℂ (e a),mul_comm]
  rfl


section
variable [U.toFunctor.Linear ℂ]

private theorem transport_hom (A B : D) :
    Module.finrank ℂ (A.obj.comp U.toModuleFunctor ⟶ B.obj.comp U.toModuleFunctor) =
      Module.finrank ℂ (A ⟶ B) := by
  let T := (ModuleFunctor.congrTarget (P := M.carrier) U).functor
  let L := (rightExactModuleFunctor C M.carrier M.carrier ℂ).ι ⋙ T
  let : U.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : T.Additive := by
    constructor
    intro X Y f g
    apply ModuleFunctor.Hom.ext
    ext x
    exact (show U.toFunctor.map (f.hom.app x + g.hom.app x) =
      U.toFunctor.map (f.hom.app x) + U.toFunctor.map (g.hom.app x) from U.toFunctor.map_add)
  let : L.Linear ℂ := by
    constructor
    intro A B f r
    apply ModuleFunctor.Hom.ext
    ext x
    exact U.toFunctor.map_smul r (f.hom.hom.app x)
  let q := LinearEquiv.ofBijective (L.mapLinearMap ℂ (X := A) (Y := B))
    ⟨L.map_injective,L.map_surjective⟩
  exact q.finrank_eq.symm

private def move_row (A B : D) (K : ModuleFunctor C N N)
    (q : K ≅ ((congrExact U U ℂ).functor.obj B).obj) :
    (A.obj.comp U.toModuleFunctor).comp K ≅ (A ⊗ B).obj.comp U.toModuleFunctor :=
  let T := U.toModuleFunctor
  let S := U.inverse.toModuleFunctor
  let v : T.comp K ≅ B.obj.comp T :=
    (precompose T N).mapIso q ≪≫ (compAssoc T (S.comp B.obj) T).symm ≪≫
      (postcompose T M.carrier).mapIso (cancelSource T S U.unitIso.symm B.obj)
  compAssoc A.obj T K ≪≫ (precompose A.obj N).mapIso v ≪≫ (compAssoc A.obj B.obj T).symm

include eq in
private theorem compare_rows :
    ∃ τ : Equiv.Perm (Fin 7),
      (τ = 1 ∨ ∀ i, τ i = ![0,2,1,4,3,5,6] i) ∧
      ∀ k, Nonempty (RestrictAction.restrict F (e k).rep.obj ≅
        ((congrExact U U ℂ).functor.obj (e (τ k)).rep).obj) := by
  let R : D ⥤ D' := RestrictAction.restrictionExact F M.carrier M.carrier ℂ
  let : R.IsEquivalence := RestrictAction.restrictionExact_isEquivalence F M.carrier M.carrier ℂ
  let : R.Additive := RestrictAction.restrictionExact_additive F M.carrier M.carrier ℂ
  let : R.Linear ℂ := RestrictAction.restrictionExact_linear F M.carrier M.carrier ℂ
  let : R.Monoidal := RestrictAction.restrictionExact_monoidal F M.carrier ℂ
  let T : D ⥤ D' := (congrExact U U ℂ).functor
  let : T.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨τ,p,q⟩ := compare_transports R T e eq
  exact ⟨τ,p,fun k => (q k).map ((rightExactModuleFunctor C N N ℂ).ι.mapIso)⟩

end

include eq in
/-- Trace in the joint Gram calculation, with both possibilities for the
permutation induced on the seven endofunctors. -/
theorem joint_D_trace :
    let b : BimoduleCategory C D M.carrier := evaluationBimodule ℂ C M.carrier
    letI : MonoidalRightAction D N := evaluationRight ℂ C M.carrier
    let b' : BimoduleCategory C D N := RestrictAction.bimodule F D M.carrier
    let Y (i : Fin 7) := (e i).rep.obj.comp U.toModuleFunctor
    ∃ τ : Equiv.Perm (Fin 7),
      (τ = 1 ∨ ∀ i, τ i = ![0,2,1,4,3,5,6] i) ∧
      ∀ i j : Fin 7, ∑ k : Fin 7,
        Module.finrank ℂ ((Y i).comp (b'.rightTranslations.obj (e k).rep) ⟶
          (b.rightTranslations.obj (e k).rep).comp (Y j)) =
        ∑ k, ∑ l, based k i l * based j (τ k) l := by
  let : U.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ U.toModuleFunctor
  obtain ⟨τ,p,q⟩ := compare_rows M F U e eq
  refine ⟨τ,p,fun i j => ?_⟩
  rw [← transpose_trace τ p]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨w⟩ := q k
  have a := move_row M F U (e i).rep (e (τ k)).rep _ w
  have b := (compAssoc (e k).rep.obj (e j).rep.obj U.toModuleFunctor).symm
  exact (Linear.homCongr ℂ a b).finrank_eq.trans
    ((transport_hom M F U ((e i).rep ⊗ (e (τ k)).rep) ((e k).rep ⊗ (e j).rep)).trans
      (product_hom M e eq i (τ k) k j))

end CatLib.MoritaClassification.HeckeRules
