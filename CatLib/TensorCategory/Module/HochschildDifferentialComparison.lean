/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:30:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildLastCoordinates
public import CatLib.TensorCategory.Module.HochschildFaceSum
public import CatLib.TensorCategory.Module.HochschildTensorBoundary

/-! # The Hochschild comparison commutes with the conventional categorical differential -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj Words
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "H" => algebraKernel k h T (unmopEquiv C) r.orbit
local notation "J" => T.tensor.obj
local notation "Word" => DavydovYetter.Multilinear.Word

/-- Evaluation as a linear map, useful for alternating sums of bar faces. -/
def evalWord (n : ℕ) (w : Word Cᴹᵒᵖ n) :
    (power (endAlgebra h) n ⟶ A) →ₗ[k] ((wordPair n w).1 ⟶ (wordPair n w).1) :=
  LinearMap.proj w ∘ₗ (tensorCochains (C := C) k n).subtype ∘ₗ (degreeEquiv k h T r.orbit n).toLinearMap

@[simp] theorem evalWord_apply (n : ℕ) (w : Word Cᴹᵒᵖ n) (f : power (endAlgebra h) n ⟶ A) :
    evalWord k h T r n w f = wordComponents k h T r.orbit n f w := rfl

variable [MonoidalPreadditive E] [MonoidalLinear k E]

omit [MonoidalLinear k E] in
private theorem eval_middle (n : ℕ) (w : Word Cᴹᵒᵖ (n+1)) (f : power (endAlgebra h) n ⟶ A) :
    evalWord k h T r (n+1) w (middle (endAlgebra h) n ≫ f) =
      ∑ i : Fin n, ((-1 : ℤ)^i.val) • innerEnd n i (wordComponents k h T r.orbit n f) w := by
  rw [middle_eq_sum,Preadditive.sum_comp,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp,map_zsmul]
  congr 1
  cases n with
  | zero => exact i.elim0
  | succ n => exact wordComponents_mergeFace k h T r n i w f

/-- The comparison in all degrees intertwines the differentials term by term.
The right-hand side is given solely by tensor, composition and the structural
isomorphisms in C, with no occurrence of the canonical internal algebra. -/
theorem wordComponents_differential (n : ℕ) (f : power (endAlgebra h) n ⟶ A) :
    wordComponents k h T r.orbit (n+1) (differential (endAlgebra h) k (Bimod.regular (endAlgebra h)) n f) =
      tensorBoundary n (wordComponents k h T r.orbit n f) := by
  funext w
  let ev := evalWord k h T r (n+1) w
  change ev _ = _
  rw [differential_eq,map_sub,map_sub,map_zsmul]
  have left : ev (A ◁ f ≫ μ[(endAlgebra h).X]) = ((unmop w.1)ᘁ : C) ◁ wordComponents k h T r.orbit n f w.2 :=
    wordComponents_leftFace k h T r n w.2 w.1 f
  have right : ev ((splitLast (endAlgebra h) n).hom ≫ f ▷ A ≫ μ[(endAlgebra h).X]) =
      lastEnd n (wordComponents k h T r.orbit n f) w := by
    obtain ⟨v,x,eq⟩ : ∃ v x, snoc n v x = w := ⟨_,_,snoc_unsnoc n w⟩
    subst w
    rw [lastEnd_snoc]
    exact wordComponents_rightFace k h T r n v x f
  change (ev (A ◁ f ≫ μ[(endAlgebra h).X]) - ev (middle (endAlgebra h) n ≫ f)) -
    (-1 : ℤ)^n • ev ((splitLast (endAlgebra h) n).hom ≫ f ▷ A ≫ μ[(endAlgebra h).X]) = _
  rw [left,right,eval_middle]
  rfl

end CatLib.InternalHochschild
