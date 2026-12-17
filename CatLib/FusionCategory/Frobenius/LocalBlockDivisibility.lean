/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:37:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockAction
public import CatLib.FusionCategory.Frobenius.LocalDivisibility

/-! # Theorem 1.4, the positive assertion in a multifusion category

The diagonal subcategory E contains JJ*. The module, its linear action,
the normalized dimension vector, and the identification of the internal
end with JJ* are all obtained from the given block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open BlockMorita
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] LocalBlock.action ClosedSimpleClasses.fusionCategory

attribute [local instance] blockFusion
local instance diagonalPreadditive {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U : A} [Simple U] (u : Retract U (𝟙_ A)) : MonoidalPreadditive (Block u u) :=
  diagonalMonoidalPreadditive ℂ u

section
variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))

theorem block_ind :
    IsIndecomposableSemisimpleAction (C := Block u u) (M := Block u v) := by
  apply indecomposable_of_simple_quotients (LocalBlock.semisimple u v)
  intro i j
  obtain ⟨f,hf⟩ := LocalBlock.translate_epi u v i.rep j.rep (Simple.not_isZero i.rep)
  exact ⟨_,f,hf⟩

/-- The normalization is intrinsic. On simple objects this gives the first
identity in (9.2), and the same equality holds for arbitrary objects. -/
theorem block_fpDim [Fintype (SimpleClass (Block u v))] [Nonempty (SimpleClass (Block u v))]
    {d : Block u v → ℝ} (hd : IsModuleFPDimension (C := Block u u) ℂ d)
    (n : mass d = fusionGlobalFPDim (C := Block u u) ℂ) (J : Block u v) :
    fusionFPDim ℂ (LocalBlock.homObj J J) = d J ^ 2 := by
  let := LocalBlock.linear u v
  exact internalEnd_fpDim hd (block_ind u v) (LocalBlock.semisimple u v) n (LocalBlock.internalHom J J)

end

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))

variable [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))

/-- Burciu–Palcoux v2, Theorem 1.4, strong Frobenius version.
The two simple unit summands may coincide. -/
theorem theorem1_4_fp (J : Block u v) [Simple J]
    (contains : E.property (LocalBlock.homObj J J)) (strong : StrongFrobenius E.Category) :
    IsIntegral ℤ (E.fpDim / Real.sqrt (fusionFPDim ℂ (LocalBlock.homObj J J))) := by
  let := LocalBlock.finite u v
  let := LocalBlock.linear u v
  let := SimpleClass.fintype ℂ (Block u v)
  let : Nonempty (SimpleClass (Block u v)) := ⟨SimpleClass.of J⟩
  have irr := block_ind u v
  have ss := LocalBlock.semisimple u v
  obtain ⟨d,⟨hd,n⟩,_⟩ := existsUnique_moduleFPDimension ℂ irr ss
  rw [block_fpDim u v hd n J,Real.sqrt_sq (simple_pos hd (ss J)).le]
  exact local_divisibility E hd irr ss n J (LocalBlock.internalHom J J) contains strong

/-- Pseudo-unitarity is needed only locally. This specialization inherits
the two inputs of the CatLib strong Frobenius reduction in §9. -/
theorem theorem1_4_pseudoUnitary (J : Block u v) [Simple J]
    (contains : E.property (LocalBlock.homObj J J))
    (pu : IsPseudoUnitary E.Category) (odd : HasOddProducts E.Category)
    (div : ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B], Divisibility B) :
    IsIntegral ℤ (E.fpDim / Real.sqrt (fusionFPDim ℂ (LocalBlock.homObj J J))) :=
  theorem1_4_fp u v E J contains (odd.strong_of_pseudoUnitary div pu)

end CatLib.Frobenius.Local
