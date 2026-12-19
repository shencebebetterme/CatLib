/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:05:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystem
public import CatLib.FusionCategory.Grading.OuterPseudonatural
public import CatLib.FusionCategory.Grading.OuterPentagon

/-! # The coherent outer action of a crossed product grading -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The crossed system of a choice of homogeneous invertibles. -/
def system : CrossedSystem G (D) where
  twist := P.twist
  equiv _ := inferInstance
  core := P.outerCore
  factor := P.factor
  inv := P.factor_invertible
  chi := P.chi
  omega := P.omega

theorem system_omegaAt {g h m n : G} (l : G) (p : g*h = m) (q : h*l = n) :
    P.system.omegaAt l p q = P.omegaAt l p q := by subst m n; rfl

theorem system_chiAt {g h m : G} (p : g*h = m) (V : D) :
    P.system.chiAt p V = P.chiAt p V := by subst m; rfl

/-- Galindo §3.4. The pentagon on homogeneous objects gives all the
coherence diagrams in the neutral component. -/
theorem system_coherent : P.system.Coherent where
  natural g h _ _ f := P.chi_natural g h f
  tensor g h V W := P.chi_tensor g h V W
  unit g h := P.chi_unit g h
  modification V p q d e := by
    simp only [P.system_chiAt,P.system_omegaAt]
    exact P.omega_modification V p q d e
  pentagon b p q u d e v w := by
    simp only [P.system_chiAt,P.system_omegaAt]
    exact P.outer_pentagon b p q u d e v w

end Frame

end CatLib.FusionGrading
