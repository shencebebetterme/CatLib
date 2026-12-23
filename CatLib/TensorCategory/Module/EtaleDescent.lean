/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:32:35 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Tensor
public import CatLib.TensorCategory.Module.AlgebraTensor

/-! # Descent of the existence of an étale algebra structure on a given object -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct Filter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K L C : Type*} [Field K] [Field L] [Algebra K L]
  [Category* C] [Preadditive C] [Linear K C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [BraidedCategory C]
local notation "J" => of K L C

open MonObj Specializes
local notation "D" => ScalarExtension K L C

/-- The multiplication, unit and bimodule section can be specialized at
the same point. Connectedness and nondegeneracy are unnecessary. -/
theorem etale_descent [IsAlgClosed K] (X : C) [MonObj ((J).obj X)]
    (h : IsEtaleAlgebraObject ((J).obj X)) :
    ∃ M : MonObj X, letI := M; IsEtaleAlgebraObject X := by
  obtain ⟨comm,b,hb,split⟩ := h
  let Y := (J).obj X
  have a := Specializes.eventually (X:=𝟙_ C) (Y:=X) (K:=K) (L:=L) η[Y]
  have m := Specializes.eventually (X:=X ⊗ X) (Y:=X) (K:=K) (L:=L) μ[Y]
  have d := Specializes.eventually (X:=X) (Y:=X ⊗ X) (K:=K) (L:=L) b
  obtain ⟨s,hu,hm,hd⟩ := (a.and (m.and d)).exists
  obtain ⟨φ⟩ := Specializes.point (K:=K) s
  obtain ⟨u,hu⟩ := hu φ
  obtain ⟨p,hp⟩ := hm φ
  obtain ⟨q,hq⟩ := hd φ
  have assoc := constant φ (α_ X X X).hom
  have back := constant φ (α_ X X X).inv
  let M : MonObj X := {
    one := u, mul := p
    one_mul := ((hu.right X).comp hp).eq (constant φ (λ_ X).hom) (MonObj.one_mul Y)
    mul_one := ((hu.left X).comp hp).eq (constant φ (ρ_ X).hom) (MonObj.mul_one Y)
    mul_assoc := ((hp.right X).comp hp).eq (assoc.comp ((hp.left X).comp hp))
      (MonObj.mul_assoc Y) }
  exact ⟨M,⟨((constant φ (β_ X X).hom).comp hp).eq hp (IsCommMonObj.mul_comm Y)⟩,
    q,⟨(hp.comp hq).eq ((hq.left X).comp (back.comp (hp.right X))) hb.1,
      (hp.comp hq).eq ((hq.right X).comp (assoc.comp (hp.left X))) hb.2⟩,
    (hq.comp hp).eq (constant φ (𝟙 X)) split⟩

end CatLib.ScalarExtension
