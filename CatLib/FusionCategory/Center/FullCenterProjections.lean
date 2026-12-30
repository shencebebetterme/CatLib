/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:48:14 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterBlocks
public import CatLib.FusionCategory.AlgebraComponents
public import CatLib.TensorCategory.Module.CanonicalDimension

/-! # The underlying algebra of the full center as a product of internal Ends -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open scoped MonoidalLeftAction MonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "Z" => Sigma.fst P.obj

open MonoidalPreadditive
variable [Fintype (SimpleClass (RightModules A))]
  {H : SimpleClass (RightModules A) → C}
  (r : ∀ i : SimpleClass (RightModules A), ModuleInternalHom C i.rep i.rep (H i))

variable [Nonempty (SimpleClass (RightModules A))]
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) («M» := RightModules A))

abbrev underlyingAlgebra := (Center.forget C).mapMon.obj (Mon.mk P.obj)

def inclusion (i : SimpleClass (RightModules A)) : H i ⟶ P.obj.1 :=
  letI := P.joint_isIso r ss irr
  biproduct.ι H i ≫ inv (P.joint r)

@[reassoc] theorem inclusion_joint (i : SimpleClass (RightModules A)) :
    P.inclusion r ss irr i ≫ P.joint r = biproduct.ι H i := by
  let := P.joint_isIso r ss irr
  simp [inclusion]

theorem inclusion_component (i : SimpleClass (RightModules A)) :
    P.inclusion r ss irr i ≫ P.component (r i) = 𝟙 _ := by
  rw [← P.joint_π r,← Category.assoc,inclusion_joint,biproduct.ι_π_self]

theorem inclusion_other {i j : SimpleClass (RightModules A)} (h : i ≠ j) :
    P.inclusion r ss irr i ≫ P.component (r j) = 0 := by
  rw [← P.joint_π r,← Category.assoc,inclusion_joint,biproduct.ι_π_ne _ h]

/-- The full center as a direct sum of internal ends, with its
canonical projections. -/
def componentFrame : AlgebraBlocks.Frame H P.underlyingAlgebra.X :=
  letI := P.joint_isIso r ss irr
  AlgebraBlocks.Frame.ofIso (asIso (P.joint r))

theorem componentFrame_proj (i : SimpleClass (RightModules A)) :
    (P.componentFrame r ss irr).proj i = (P.componentHom (r i)).hom :=
  P.joint_π r i

theorem sum_projections :
    ∑ i, P.component (r i) ≫ P.inclusion r ss irr i = 𝟙 _ := by
  have h := (P.componentFrame r ss irr).total
  simp only [P.componentFrame_proj r ss irr] at h
  exact h

def block (i : SimpleClass (RightModules A)) : AlgebraBlock (P.componentHom (r i)) :=
  AlgebraBlocks.Frame.algebraBlock (A := P.underlyingAlgebra) (V := fun j => endAlgebra (r j))
    (P.componentFrame r ss irr) (fun j => P.componentHom (r j)) (P.componentFrame_proj r ss irr) i

end CatLib.FullCenter
