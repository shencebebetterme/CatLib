/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:27:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.InvariantLine

/-! # Modular relations and the graded action for any choice of integral -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

local notation "Δ" => coproduct k C
local notation "i" => unit k C
local notation "j" => augment k C

variable {k C} {l w : obj k C ⟶ 𝟙_ C}

theorem normalized_scale {x : k} (hn : normalized k C (x • l)) :
    (x ^ 2) • (Q k C ≫ (l ⊗ₘ l) ≫ (λ_ _).hom) = 𝟙 _ := by
  unfold normalized at hn
  rw [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul] at hn
  simp only [Linear.smul_comp,Linear.comp_smul,← mul_smul] at hn
  rw [pow_two,MonoidalCategory.tensorHom_def]
  exact hn

variable [IsAlgClosed k]

theorem integral_sign (nd : Nondegenerate k C) (hl : NormalizedIntegral k C l)
    (hw : NormalizedIntegral k C w) : l = w ∨ l = -w := by
  obtain ⟨d,h,hh⟩ := exists_invariant nd
  obtain ⟨x,rfl⟩ := invariant_line h hh ((integral_iff nd _).mp hl).1
  obtain ⟨y,rfl⟩ := invariant_line h hh ((integral_iff nd _).mp hw).1
  have u := normalized_scale hl.norm
  have v' := normalized_scale hw.norm
  have eq : y^2 = x^2 := by
    have t := congrArg (fun f => (y^2) • f) u
    rw [smul_comm,v'] at t
    apply (IsTensorCategory.unit_scalars (k := k) (C := C)).injective
    exact End.ext t.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e,neg_smul])

variable (r : RibbonStructure C)

omit [IsAlgClosed k] in
theorem neg_relations (h : ModularRelations k C r w) : ModularRelations k C r (-w) := by
  have e : fourier k C (-w) = -fourier k C w := by
    simpa using fourier_scale (k := k) (C := C) (l := w) (-1)
  obtain ⟨c,hc⟩ := h.cube
  refine ⟨⟨-c,?_⟩,?_⟩
  · simp only [e,Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,hc,Units.val_neg,neg_smul]
  · simp only [e,Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,h.fourth]

include r in
theorem integral_exists (nd : Nondegenerate k C) :
    ∃ f, NormalizedIntegral k C f := by
  obtain ⟨f,h,n,_⟩ := modular_relations r nd
  exact ⟨f,(integral_iff nd f).mpr ⟨h,n⟩⟩

theorem integral_relations (nd : Nondegenerate k C) (h : NormalizedIntegral k C l) :
    ModularRelations k C r l := by
  obtain ⟨f,u,n,d⟩ := modular_relations r nd
  rcases integral_sign nd h ((integral_iff nd f).mpr ⟨u,n⟩) with e | e
  · exact e.symm ▸ d
  · rw [e]
    exact neg_relations r d

open Abelian GradedModular Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped DirectSum MatrixGroups
attribute [local instance] ProjectiveEvaluation.abelian
universe w' z
variable [HasExt.{w'} C] [HasExt.{z} (RightExactLinearFunctor k C C)]

/-- Shimizu, Theorem 7.6, for either sign in (7.5). -/
theorem integral_action (nd : Nondegenerate k C) (h : NormalizedIntegral k C l) :
    ∃! ρ : SL(2,ℤ) →* PGL k (⨁ n, HH k C n),
      ρ S = project k _ (total (onDegree (comparison k C) (fourierIso (integral_relations r nd h)))) ∧
      ρ T = project k _ (total (onDegree (comparison k C) (twistOperator k C r))) :=
  hochschildAction (integral_relations r nd h)

end CatLib.AdjointEnd
