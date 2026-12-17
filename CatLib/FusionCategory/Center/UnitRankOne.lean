/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:10:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.HopfBimoduleCrossing
public import CatLib.TensorCategory.Module.RegularDeligneInduction
public import CatLib.CategoryTheory.LinearAdjunction

/-! # The rank-one functor corepresents evaluation at the unit

Keep the chosen representing objects from the two free Hopf bimodules.
Their evaluation maps are exactly the counit of the orbit adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open ModuleInternalHom DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

local notation "D" => DualModuleCategory E C k

/-- Bundle the precise internal Hom used to form the free modules. -/
def unitHomFunctor (ex : IsExactModuleAction E C) : RightExactModuleFunctor E C E k := by
  letI := regularLinearModuleCategory k (C := E)
  letI : (functor h).LeftLinear E := (moduleFunctor h).linear
  have a := (Functor.exact_tfae (functor h)).out 1 4 |>.mp
    (additive_moduleFunctor_exact k ex (functor h))
  exact ⟨moduleFunctor h, a.2, inferInstanceAs ((functor h).Linear k)⟩

/-- The mate identity for internal Hom is the defining evaluation square. -/
def unitHomAdjunction (ex : IsExactModuleAction E C) :
    AdjunctionData (orbitModuleFunctor (C := E) k (𝟙_ C)) (unitHomFunctor h ex) where
  adj := actionAdjunction h
  mate X V := by
    let U := (orbitModuleFunctor (C := E) k (𝟙_ C)).obj.toFunctor
    let : U.LeftLinear E := (orbitModuleFunctor (C := E) k (𝟙_ C)).obj.linear
    have a : δₗ U X (H V) = (αₗ X (H V) (𝟙_ C)).hom := by
      apply (cancel_epi (μₗ U X (H V))).mp
      rw [μₗ_comp_δₗ]
      exact (αₗ X (H V) (𝟙_ C)).inv_hom_id.symm
    erw [a]
    exact lineator_eval h X V

/-- The Hom equivalence of Remark 7.12.29 is linear. Its value at the
identity determines all values by postcomposition. -/
def unitRankOneHom (ex : IsExactModuleAction E C) (F : D) :
    (rankOne (unitHomFunctor h ex) (𝟙_ C) ⟶ F) ≃ₗ[k] (𝟙_ C ⟶ F ⊙ₗ (𝟙_ C)) := by
  let d := unitHomAdjunction h ex
  let P := rankOne (unitHomFunctor h ex) (𝟙_ C)
  let t := rankOneHomEquiv d (𝟙_ C) P (𝟙 P)
  have formula (f : P ⟶ F) :
      rankOneHomEquiv d (𝟙_ C) F f = t ≫ (actionRight D (𝟙_ C)).map f := by
    have q := rankOneHomEquiv_naturality d (𝟙_ C) (𝟙 P) f
    rw [Category.id_comp] at q
    exact q
  let a : (P ⟶ F) →ₗ[k] (𝟙_ C ⟶ F ⊙ₗ (𝟙_ C)) := {
    toFun f := t ≫ (actionRight D (𝟙_ C)).map f
    map_add' f g := Preadditive.comp_add _ _ _ _ _ _
    map_smul' r f := Linear.comp_smul _ _ _ t r ((actionRight D (𝟙_ C)).map f) }
  refine LinearEquiv.ofBijective a ?_
  change Function.Bijective (fun f : P ⟶ F => t ≫ (actionRight D (𝟙_ C)).map f)
  simp_rw [← formula]
  exact (rankOneHomEquiv d (𝟙_ C) F).bijective

end CatLib.HopfBimodule
