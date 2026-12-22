/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:22:57 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.RelativeEmbedding

/-! # Condensing a connected étale algebra in a slightly degenerate category

Central induction embeds the reversed source into the relative center.
Its complementary factor has the original super-Witt class and dimension
divided by the square of the algebra dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)

variable (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

def modulesOver :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    Over k (RightModules A) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  exact relativeOver X.reverse (centralInduction X A h) (inductionOver X A h)

def inductionSubcategory :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    Subcategory X.reverse (modulesOver X A h).center := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  exact relativeEmbedding X.reverse (centralInduction X A h) (inductionOver X A h)

/-- The complementary factor to the reversed source. -/
def Model.condense : Model k := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := SimpleClass.fintype k (modulesOver X A h).center.C
  exact (inductionSubcategory X A h).complement

def condensationProduct :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    Product X.reverse (X.condense A h) (modulesOver X A h).center := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := SimpleClass.fintype k (modulesOver X A h).center.C
  exact (inductionSubcategory X A h).product

theorem condensation : classOf X = classOf (X.condense A h) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  have e := (condensationProduct X A h).add.trans (center_zero _)
  rwa [reverse_class,neg_add_eq_zero] at e

theorem condensation_dim :
    fusionGlobalFPDim (C := (X.condense A h).C) k =
      fusionGlobalFPDim (C := X.C) k / fusionFPDim k A ^ 2 := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := SimpleClass.fintype k (modulesOver X A h).center.C
  have e := (condensationProduct X A h).fpDim
  rw [mul_comm _ (2 : ℝ),(modulesOver X A h).center_fpDim,RightModules.globalFPDim k A h] at e
  have lo := one_le_fusionGlobalFPDim k X.C
  apply mul_left_cancel₀ (show fusionGlobalFPDim (C := X.C) k ≠ 0 by linarith)
  exact e.trans (by rw [div_pow,sq]; ring)

end CatLib.SuperWitt