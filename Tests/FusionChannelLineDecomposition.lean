/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:16:05 +08:00
-/
import CatLib.FusionCategory.FusionChannels.LineDecomposition

/-! The canonical channel decomposition, including a product with no outputs. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    (N : FusionChannels I) (a b : I) (P : I → Prop) [DecidablePred P]
    (outputs : ∀ c, N.allows a b c ↔ P c)

example : N.tensor (GradedVec.line k a) (GradedVec.line k b) ≅
    ⨁ fun i : {c // P c} => GradedVec.line k i.val :=
  N.lineTensorIsoBiproduct a b P outputs

example (i : {c // P c}) :
    (N.lineTensorIsoBiproduct (k := k) a b P outputs).hom ≫
      biproduct.π (fun j : {c // P c} => GradedVec.line k j.val) i = N.lineProj a b i.val := by
  simp

example (i : {c // P c}) :
    biproduct.ι (fun j : {c // P c} => GradedVec.line k j.val) i ≫
      (N.lineTensorIsoBiproduct a b P outputs).inv = N.lineIncl a b i.val := by
  simp

example (h : ∀ c, ¬ N.allows a b c) :
    IsZero (N.tensor (GradedVec.line k a) (GradedVec.line k b)) := by
  let e : Empty ↪ I := ⟨Empty.elim, fun {_ _} _ => Subsingleton.elim _ _⟩
  have eq := N.lineProj_incl_total (k := k) a b e (fun c => by simp [h, Set.mem_range])
  apply (IsZero.iff_id_eq_zero _).mpr
  simpa using eq.symm

#print axioms CatLib.FusionChannels.lineProj_incl_total
#print axioms CatLib.FusionChannels.lineTensorBiconeIsBilimit
#print axioms CatLib.FusionChannels.lineTensorIsoBiproduct
#print axioms CatLib.FusionChannels.lineTensorIsoBiproduct_hom_π
#print axioms CatLib.FusionChannels.ι_lineTensorIsoBiproduct_inv
