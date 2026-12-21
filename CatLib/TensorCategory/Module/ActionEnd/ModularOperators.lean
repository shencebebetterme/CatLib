/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:37:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Copairing
public import CatLib.TensorCategory.Module.ActionEnd.ModularExt
public import CatLib.TensorCategory.Module.ActionEnd.Operations

/-! # The categorical modular operators on the adjoint end -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))


def multiply : A ⊗ A ⟶ A := μ[B]

def transform (a : 𝟭 C ⟶ 𝟭 C) : A ⟶ A :=
  (U).map (show I ⟶ I from ObjectProperty.homMk a)

theorem transform_spec (a : 𝟭 C ⟶ 𝟭 C) (X : C) :
    transform k C a ≫ π X = π X ≫ a.app X ▷ (Xᘁ) := by
  have h := (adj k C C).counit.naturality (show I ⟶ I from ObjectProperty.homMk a)
  have e : (families k C _ (transform k C a)).app X =
      (families k C _ (𝟙 _)).app X ≫ a.app X := by
    change _ = (𝟙 _ ▷ X ≫ _) ≫ _
    rw [id_whiskerRight,id_comp]
    exact congrArg (fun z => z.hom.app X) h
  rw [component,e,tensorRightHomEquiv_naturality]
  rfl

variable [BraidedCategory C]

/-- The copairing dual to the Hopf pairing. -/
def Q : 𝟙_ C ⟶ A ⊗ A := (regular k C).copairing

theorem Q_spec (X Y : C) : Q k C ≫ (π X ⊗ₘ π Y) = link X Y :=
  (regular k C).copairing_spec X Y

/-- The modularity condition of §7.3. -/
def Nondegenerate : Prop :=
  ∃ p : ExactPairing A A, p.coevaluation' = Q k C

def normalized (l : A ⟶ 𝟙_ C) : Prop :=
  Q k C ≫ (l ⊗ₘ l) ≫ (λ_ (𝟙_ C)).hom = 𝟙 _

/-- Contraction against the Frobenius functional, in the order of §7.3. -/
def fourier (l : A ⟶ 𝟙_ C) : A ⟶ A :=
  (ρ_ A).inv ≫ A ◁ Q k C ≫ (α_ A A A).inv ≫
    multiply k C ▷ A ≫ l ▷ A ≫ (λ_ A).hom

variable (r : RibbonStructure C)

/-- Integrate the twist in the first factor of each projection. -/
def twistOperator : A ≅ A :=
  (U).mapIso (show I ≅ I from (rightExactLinear k C C).fullyFaithfulι.preimageIso r.θ)

theorem twist_spec (X : C) :
    (twistOperator k C r).hom ≫ π X = π X ≫ r.θ.hom.app X ▷ (Xᘁ) :=
  transform_spec k C r.θ.hom X

end CatLib.AdjointEnd
