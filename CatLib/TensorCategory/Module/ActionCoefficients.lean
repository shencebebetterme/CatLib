/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:09:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Normalization
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.CategoryTheory.Abelian.DualSeparator
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # Coefficients for generating right exact functors by translations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TransitiveAction
universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {A M N : Type*}
    [Category.{v} A] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    {P S : M} [Projective P] [Simple S] {ι : Type} [Fintype ι]

/-- The dual regular action on End(P)* is realized by independent maps from a
translate of P to any fixed simple. -/
theorem coefficients (tr : TransitiveAction A M) (sep : IsSeparator P)
    (S : M) [Simple S] (b : Module.Basis ι k (P ⟶ P)) :
    ∃ (L : A) (g : ι → (L ⊙ₗ P ⟶ S)), LinearIndependent k g ∧
      ∀ (u : P ⟶ P) j, (L ⊴ₗ u) ≫ g j = ∑ i, b.repr (b i ≫ u) j • g i := by
  have nz : ¬ IsZero P := by
    intro h
    exact id_nonzero S (sep.def _ _ fun f => h.eq_of_src _ _)
  obtain ⟨I,inj,d,di,nat⟩ := dual_separator k P sep nz
  have ex := ModuleWeight.exact k tr
  let := (exactModule_projective_iff_injective k ex I).mpr inj
  obtain ⟨X,p,ep⟩ := (ModuleInternalHom.generator_iff_composition_factors k ex S).mpr
    (fun j => tr S (Simple.not_isZero _) j.rep) I
  let q := Projective.factorThru (𝟙 I) p
  let := mono_of_mono_fac (show q ≫ p = 𝟙 I from Projective.factorThru_comp _ _)
  let adj := actionDualAdjunction M X (Xᘁ)
  let e := LinearAdjunction.homEquiv k adj P S
  let a := e.toLinearMap.comp ((Linear.rightComp k P q).comp d)
  have ai : Function.Injective a := fun _ _ h =>
    di ((cancel_mono q).mp (e.injective h))
  refine ⟨Xᘁ,fun i => a (b.dualBasis i),b.dualBasis.linearIndependent.map'
    a (LinearMap.ker_eq_bot.mpr ai),?_⟩
  intro u j
  let v := (b.dualBasis j).comp (Linear.rightComp k P u)
  have eq := congrArg a (b.dualBasis.sum_repr v)
  simp only [map_sum,map_smul,Module.Basis.dualBasis_repr,LinearMap.comp_apply,
    Linear.rightComp_apply,Module.Basis.dualBasis_apply,v] at eq
  refine Eq.trans ?_ eq.symm
  change (actionLeft M (Xᘁ : A)).map u ≫ (adj.homEquiv P S).symm (d (b.dualBasis j) ≫ q) =
    (adj.homEquiv P S).symm (d v ≫ q)
  rw [← adj.homEquiv_naturality_left_symm,← Category.assoc,nat]

variable (F G : M ⥤ N) [F.Additive] [F.Linear k] [PreservesFiniteColimits F]
  [G.Additive] [G.Linear k]

omit [Projective P] [F.Linear k] in
theorem epi_sum (b : Module.Basis ι k (P ⟶ P)) (p : F.obj S ⟶ G.obj P) [Epi p]
    {X : M} (g : ι → (X ⟶ S)) (ind : LinearIndependent k g) :
    Epi (∑ j, F.map (g j) ≫ p ≫ G.map (b j)) := by
  let V := fun _ : ι => S
  let q := FiniteRightAdjoint.descMap F V (fun j => p ≫ G.map (b j))
  have e (j) : F.map (biproduct.ι V j) ≫ q = p ≫ G.map (b j) :=
    FiniteRightAdjoint.ι_descMap F V _ j
  have : Epi q := by
    apply Preadditive.epi_of_cancel_zero
    intro Y f hf
    have z (j) : G.map (b j) ≫ f = 0 := by
      apply (cancel_epi p).mp
      rw [comp_zero, ← Category.assoc, ← e, Category.assoc, hf, comp_zero]
    have h : G.map (𝟙 P) ≫ f = 0 := by
      rw [← b.sum_repr (𝟙 P), G.map_sum, Preadditive.sum_comp]
      simp [Functor.map_smul, Linear.smul_comp,z]
    simpa using h
  let := epi_lift_of_independent k g ind
  have eq : F.map (biproduct.lift g) ≫ q = ∑ j, F.map (g j) ≫ p ≫ G.map (b j) := by
    rw [← Category.comp_id (biproduct.lift g), ← biproduct.total (f := V),
      Preadditive.comp_sum,F.map_sum,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Category.assoc,biproduct.lift_π,F.map_comp,Category.assoc,e]
  rw [← eq]
  infer_instance

/-- To map a translate of F onto G, it suffices that F at one simple cover
the value of G on a projective separator. -/
theorem translate_quotient (tr : TransitiveAction A M) (sep : IsSeparator P)
    (p : F.obj S ⟶ G.obj P) [Epi p] :
    ∃ (L : A) (α : actionLeft M L ⋙ F ⟶ G), Epi (α.app P) := by
  let b := Module.finBasis k (P ⟶ P)
  obtain ⟨L,g,ind,nat⟩ := coefficients k tr sep S b
  let := (actionLeft_exact (M := M) L).2
  let a := ∑ j, F.map (g j) ≫ p ≫ G.map (b j)
  have eq (u : P ⟶ P) : (actionLeft M L ⋙ F).map u ≫ a = a ≫ G.map u := by
    change F.map (L ⊴ₗ u) ≫ a = _
    unfold a
    rw [Preadditive.comp_sum,Preadditive.sum_comp]
    simp only [← F.map_comp_assoc,nat,F.map_sum,Preadditive.sum_comp,
      F.map_smul,Linear.smul_comp,Category.assoc,← G.map_comp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun f => F.map (g j) ≫ p ≫ G.map f) (b.sum_repr (b j ≫ u))
    simpa only [G.map_sum,G.map_smul,Preadditive.comp_sum,Linear.comp_smul] using h
  have gp : GeneratesByFiniteSums P := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P X sep⟩
  obtain ⟨α,hα,_⟩ := TensorPresentation.existsUnique_natTrans P (F := actionLeft M L ⋙ F)
    (G := G) gp a eq
  exact ⟨L,α,by rw [hα]; exact epi_sum k F G b p g ind⟩

end TransitiveAction
end CatLib
