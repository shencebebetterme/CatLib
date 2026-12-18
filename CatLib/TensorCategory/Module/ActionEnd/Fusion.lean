/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:29:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ClassFunctions
public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # The dual Grothendieck algebra as endomorphisms in the center -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open FusionCenter
variable (k : Type*) [Field k] [IsAlgClosed k]

section
variable {B : Type*} [Category* B] [FusionCategory k B] {I : B ⥤ Center B}
    (a : Center.forget B ⊣ I) (p : PivotalStructure B)

/-- For a pivotal fusion category the ordinary character map is an
isomorphism in every characteristic. -/
def fusionCharacters :
    k ⊗[ℤ] GrothendieckRing B ≃ₐ[k] End (I.obj (𝟙_ B)) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  let b := (GrothendieckRing.compositionBasis (C := B) k).baseChange k
  let := Module.Finite.of_basis b
  let := RingCategory.simpleUnit (C := B) k
  let := FusionCategory.projective k (𝟙_ B)
  have eq (j : SimpleClass B) : Module.finrank k
      (𝟙_ B ⊗ j.rep ⟶ (FusionCategory.simpleCovers k).obj j ⊗ 𝟙_ B) = 1 :=
    (Linear.homCongr k (λ_ j.rep) (ρ_ j.rep)).finrank_eq.trans
      (finrank_endomorphism_simple_eq_one k j.rep)
  have dim : Module.finrank k (k ⊗[ℤ] GrothendieckRing B) =
      Module.finrank k (End (I.obj (𝟙_ B))) := by
    rw [Module.finrank_eq_card_basis b, (classFunctionEquiv k a).finrank_eq,
      ← simple_hom_finrank_swap k, CentralEnd.finrank_hom_induction k
        (FusionCategory.simpleCovers k) (split_of_isAlgClosed B k) a]
    simp [eq]
  let := Module.Finite.of_injective (classFunctionEquiv k a).toLinearMap (classFunctionEquiv k a).injective
  have inj := characterMap_injective k a p (split_of_isAlgClosed B k)
  exact AlgEquiv.ofBijective (characterMap k a p) ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (characterMap k a p).toLinearMap) dim).mp inj⟩
end

open DualModuleCategory
universe v
variable [CharZero k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FusionCategory k C] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
local notation "D" => DualModuleCategory C M k

/-- Corollary 5.13. -/
def dualGrothendieck :
    letI := fusion k ss irr
    letI := (fusion k ss irr).rigid
    PivotalStructure D → (k ⊗[ℤ] GrothendieckRing D ≃ₐ[k] End (adjoint k C M)) := by
  letI := fusion k ss irr
  letI := (fusion k ss irr).rigid
  intro p
  let a := FusionCategory.centralInductionAdjunction k D
  exact (fusionCharacters k a p).trans (dualAlgebra k C M a).symm

end CatLib.ActionEnd
