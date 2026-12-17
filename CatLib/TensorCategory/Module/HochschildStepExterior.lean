/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:43:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildStepDual

/-! # Exterior tensor naturality on a single argument -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words.Step

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite Functor.Monoidal Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "Word" => DavydovYetter.Multilinear.Word
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "J" => T.tensor.obj

/-- The mixed term is a single exterior product, just as for a diagonal tuple. -/
def exteriorIso {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) :
    q.test T V ≅ (J).obj ((wordPair n y).1,(wordPair n x).2) := by
  induction q with
  | head g s => exact whiskerLeftIso _ (exteriorWordIso k T _ s) ≪≫ μIso (J) _ _
  | tail X q ih => exact whiskerLeftIso _ ih ≪≫ μIso (J) _ _

/-- The source coend leg acts on the positive word. -/
theorem source_exterior {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) :
    q.source T V ≫ (exteriorWordIso k T n x).hom =
      (q.exteriorIso k T).hom ≫ (J).map (q.positive ×ₘ 𝟙 (wordPair n x).2) := by
  induction q with
  | head g s =>
    change (J).map _ ▷ _ ≫ _ ◁ _ ≫ μ (J) _ _ = (_ ◁ _ ≫ μ (J) _ _) ≫ (J).map _
    rw [← whisker_exchange_assoc,μ_natural_left,Category.assoc]
    congr 2
    apply congrArg (J).map
    ext <;> simp [positive] <;> rfl
  | tail X q ih =>
    change _ ◁ q.source T V ≫ _ ◁ _ ≫ μ (J) _ _ = (_ ◁ _ ≫ μ (J) _ _) ≫ (J).map _
    rw [← whiskerLeft_comp_assoc,ih,whiskerLeft_comp_assoc,μ_natural_right,Category.assoc]
    congr 2
    apply congrArg (J).map
    ext <;> simp [positive] <;> rfl

/-- The target coend leg acts on the negative word. -/
theorem target_exterior {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) :
    q.target T V ≫ (exteriorWordIso k T n y).hom =
      (q.exteriorIso k T).hom ≫ (J).map (𝟙 (wordPair n y).1 ×ₘ q.negative) := by
  induction q with
  | head g s =>
    change (J).map _ ▷ _ ≫ _ ◁ _ ≫ μ (J) _ _ = (_ ◁ _ ≫ μ (J) _ _) ≫ (J).map _
    rw [← whisker_exchange_assoc,μ_natural_left,Category.assoc]
    congr 2
    apply congrArg (J).map
    ext <;> simp [negative]
    rfl
  | tail X q ih =>
    change _ ◁ q.target T V ≫ _ ◁ _ ≫ μ (J) _ _ = (_ ◁ _ ≫ μ (J) _ _) ≫ (J).map _
    rw [← whiskerLeft_comp_assoc,ih,whiskerLeft_comp_assoc,μ_natural_right,Category.assoc]
    congr 2
    apply congrArg (J).map
    ext <;> simp [negative]
    rfl

end CatLib.InternalHochschild.Words.Step
