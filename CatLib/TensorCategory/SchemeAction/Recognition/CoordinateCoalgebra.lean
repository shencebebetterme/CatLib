/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:55:57 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.CoordinateDual

/-! # Recovery of the coordinate bialgebra of a finite group scheme action -/

@[expose] public section
noncomputable section
namespace CatLib.SchemeAction.Recognition
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct Bimonad
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra Abelian.hasFiniteBiproducts
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)
set_option quotPrecheck false
namespace Tests
variable (d : Tests k H D) (r : Lift k H F) [r.comparison.IsEquivalence] (a : L ⊣ F)
    {B : Type (u+1)} [Category.{u} B] [FiniteTensorCategory k B]
    {i : B ⥤ C} [i.Monoidal] [i.Additive] [IsTensorFunctor k i] (s : TensorExactSequence i F)
local notation "U" => a.toMonad
local notation "I" => (s.induced k).val
local notation "e" => (r.free a).app (𝟙_ D)
open TensorExactSequence IsSumOfTensorUnits
local notation "E2" => (M).map (e) ≫ (r.free a).app ((U).obj (𝟙_ D))

omit [FiniteTensorCategory k C] [F.Monoidal] [F.Additive] [IsTensorFunctor k F] in
theorem free_comul (h : H) :
    inv (E2) ≫ d.two (Coalgebra.comul (R := k) h) =
      (U).μ.app (𝟙_ D) ≫ d.read r a h := by
  apply (cancel_epi (E2)).mp
  rw [IsIso.hom_inv_id_assoc,two_comul,← assoc,← r.free_mu a,assoc,free_read]

variable (w : d.Coherent)
include w

omit [FiniteTensorCategory k C] [F.Monoidal] [F.Additive] [IsTensorFunctor k F] in
theorem free_tmul (x y : H) :
    inv (E2) ≫ d.two (x ⊗ₜ[k] y) = (U).map (d.read r a y) ≫ d.read r a x := by
  apply (cancel_epi (E2)).mp
  rw [IsIso.hom_inv_id_assoc,d.two_tmul w,assoc,← (r.free a).naturality_assoc,
    free_read,← (M).map_comp_assoc,free_read]

theorem identify_counit (h : H) :
    Coalgebra.counit (R := k) (d.identify r a s h) = Coalgebra.counit (R := k) h := by
  rw [s.induced_counit k a,induced_identify,← r.free_eta a,assoc,free_read,
    d.eta_functions w,map_smul]
  change Coalgebra.counit (R := k) h • scalar k (𝟙 (𝟙_ D)) = _
  rw [scalar_id,smul_eq_mul,mul_one]

theorem identify_comul (h : H) :
    Coalgebra.comul (R := k) (d.identify r a s h) =
    TensorProduct.map (d.identify r a s).toLinearMap (d.identify r a s).toLinearMap
      (Coalgebra.comul (R := k) h) := by
  let := TensorFunctor.linearMonad a k
  obtain ⟨n,u,p,res,cop⟩ := s.induced_comul k a
  change (∑ j, p j ≫ u j) = 𝟙 ((U).obj (𝟙_ D)) at res
  rw [cop,induced_identify,← free_comul]
  generalize Coalgebra.comul (R := k) h = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,Preadditive.comp_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hx,hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    simp only [d.free_tmul r a w,← (U).map_comp_assoc]
    have t (j : Fin n) : (U).map (u j ≫ d.read r a y) =
        scalar k (u j ≫ d.read r a y) • 𝟙 _ := by
      conv_lhs => rw [← scalar_smul k (u j ≫ d.read r a y)]
      rw [Functor.map_smul,(U).map_id]
    simp only [t,Linear.smul_comp,id_comp,map_smul]
    have shift (r : k) (v z : (I)) : (r • v) ⊗ₜ[k] z = v ⊗ₜ[k] (r • z) :=
      TensorProduct.smul_tmul r v z
    simp only [shift]
    rw [← TensorProduct.tmul_sum]
    simp only [← map_smul,← map_sum]
    have q : ∑ j, scalar k (u j ≫ d.read r a y) • p j = d.read r a y := by
      conv_rhs => rw [← id_comp (d.read r a y),← res,Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [assoc]
      conv_rhs => rw [← scalar_smul k (u j ≫ d.read r a y),Linear.comp_smul,comp_id]
    rw [q]
    rfl

/-- Identify the original functions, including the coproduct determined by
the given group law, with the canonical coend of the kernel. -/
def coordinates (p : Preserves r d) (w : d.Coherent) :
    H ≃ₐc[k] (I) := by
  let f : H ≃ₐ[k] (I) := AlgEquiv.ofLinearEquiv (d.identify r a s)
    (d.identify_one r a s p) (d.identify_mul r a s p)
  refine BialgEquiv.ofAlgEquiv f (AlgHom.ext fun h => ?_) (AlgHom.ext fun h => ?_)
  · exact d.identify_counit r a s w h
  · exact (d.identify_comul r a s w h).symm

end Tests
end CatLib.SchemeAction.Recognition
