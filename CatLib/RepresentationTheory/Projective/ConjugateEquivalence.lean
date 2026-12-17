/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:44:09 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ConjugateRescale
public import CatLib.RepresentationTheory.Projective.Action
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Conjugate pairs give equivalent module categories (EGNO 7.12.24)

If `e g = x g x⁻¹`, the operator `ρ_V(x)` intertwines the two restrictions
of any representation `V` of the ambient group. It supplies the module
structure on the equivalence which pulls back and rescales projective lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Conjugate

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
    {H K : Subgroup G} {ψ : H → H → kˣ} {χ : K → K → kˣ}

section Comparison
variable (x : G) (e : H ≃* K) (a : H → kˣ)
    (he : ∀ g : H, (e g).val = x * g.val * x⁻¹)
    (ha : ∀ g h, ψ g h * a (g * h) = a g * a h * χ (e g) (e h))
    (ha1 : a 1 = 1)

local notation "F" => rescale e a ha ha1

/-- The lineator acts by `x` on the ordinary factor and fixes the projective factor. -/
def lineator (V : FDRep k G) (X : ProjectiveRep χ) :
    V ⊙ₗ (F).obj X ≅ (F).obj (V ⊙ₗ X) := by
  let i := (forget₂ (FGModuleCat k) (ModuleCat k)).mapIso (Action.ρAut V x).asIso
  refine isoMk (whiskerRightIso i X.V) (fun g t => ?_)
  let p := TensorProduct.map (V.ρ x) (LinearMap.id (R := k) (M := X.V))
  suffices eq : p ∘ₗ (V ⊙ₗ (F).obj X).ρ g = ((F).obj (V ⊙ₗ X)).ρ g ∘ₗ p from
    LinearMap.congr_fun eq t
  refine TensorProduct.ext' fun v z => ?_
  have h : V.ρ x * V.ρ g.val = V.ρ (e g).val * V.ρ x := by
    rw [← map_mul, ← map_mul, he, inv_mul_cancel_right]
  change V.ρ x (V.ρ g.val v) ⊗ₜ[k] ((a g : k) • X.ρ (e g) z) =
    (a g : k) • (V.ρ (e g).val (V.ρ x v) ⊗ₜ[k] X.ρ (e g) z)
  rw [TensorProduct.tmul_smul, ← Module.End.mul_apply, h]
  rfl

@[simp] theorem lineator_apply_tmul (V : FDRep k G) (X : ProjectiveRep χ)
    (v : V) (z : X.V) :
    (lineator x e a he ha ha1 V X).hom.hom.hom (v ⊗ₜ[k] z) = V.ρ x v ⊗ₜ[k] z := rfl

/-- The tensor product and the trivial representation act diagonally and
trivially respectively, giving the associativity and unit axioms. -/
@[instance_reducible] def leftLinear : (F).LeftLinear (FDRep k G) := by
  letI : (F).LaxLeftLinear (FDRep k G) := {
    μₗ V X := (lineator x e a he ha ha1 V X).hom
    μₗ_naturality_left := by
      intro V W f X
      apply hom_ext
      apply ModuleCat.hom_ext
      refine TensorProduct.ext' fun v z => ?_
      have p : f.hom.hom.hom (V.ρ x v) = W.ρ x (f.hom.hom.hom v) :=
        LinearMap.congr_fun (congrArg (fun p => p.hom.hom) (f.comm x)) v
      exact congrArg (fun w => w ⊗ₜ[k] z) p.symm
    μₗ_naturality_right := by
      intro V X Y f
      apply hom_ext
      apply ModuleCat.hom_ext
      exact TensorProduct.ext' fun _ _ => rfl
    μₗ_associativity := by
      intro V W X
      apply hom_ext
      apply ModuleCat.hom_ext
      exact TensorProduct.ext_threefold fun _ _ _ => rfl
    μₗ_unitality := by
      intro X
      apply hom_ext
      apply ModuleCat.hom_ext
      exact TensorProduct.ext' fun _ _ => rfl }
  letI (V : FDRep k G) (X : ProjectiveRep χ) : IsIso (μₗ (F) V X) :=
    (lineator x e a he ha ha1 V X).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (F)

/-- The explicit module equivalence associated to a conjugating element
and a change of lifts. -/
def moduleEquivalence :
    ModuleEquivalence (FDRep k G) (ProjectiveRep χ) (ProjectiveRep ψ) where
  toFunctor := F
  linear := leftLinear x e a he ha ha1

end Comparison

/-- Conjugate normalized multipliers yield linearly equivalent module
categories. The argument uses neither finiteness nor semisimplicity. -/
theorem equivalence_of_normalized (hc : Conjugate ψ χ) (h1 : ψ 1 1 = 1) (h2 : χ 1 1 = 1) :
    ∃ E : ModuleEquivalence (FDRep k G) (ProjectiveRep χ) (ProjectiveRep ψ),
      E.toFunctor.Linear k := by
  obtain ⟨x, e, a, he, ha⟩ := hc
  have ha1 : a 1 = 1 := by
    have h := ha 1 1
    simp only [one_mul, map_one, h1, h2, mul_one] at h
    exact mul_left_cancel (a := a 1) (h.symm.trans (mul_one _).symm)
  exact ⟨moduleEquivalence x e a he ha ha1, inferInstanceAs ((rescale e a ha ha1).Linear k)⟩

/-- EGNO 7.12.24, invariance of the projective representation module
category under conjugation of a subgroup together with its cocycle class. -/
theorem equivalence (hc : Conjugate ψ χ)
    (_hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ) (h1 : ψ 1 1 = 1)
    (_hχ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) K χ) (h2 : χ 1 1 = 1) :
    ∃ E : ModuleEquivalence (FDRep k G) (ProjectiveRep χ) (ProjectiveRep ψ),
      E.toFunctor.Linear k :=
  hc.equivalence_of_normalized h1 h2

end CatLib.ProjectiveRep.Conjugate
