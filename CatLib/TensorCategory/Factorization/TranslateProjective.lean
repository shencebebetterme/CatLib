/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:46:20 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitQuotient

/-! # Testing projectivity on one nonzero translate -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FiniteFactorization

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]


omit [i.Additive] [j.Additive] [IsTensorFunctor k i] [IsTensorFunctor k j] in
/-- Every translate by projectives is a retract of a further translate
of one fixed nonzero pair of multipliers. -/
theorem translate_retract {X : A} {Y : C} (W : B)
    (a : 0 < fpDim k X) (b : 0 < fpDim k Y)
    (U : A) [Projective U] (V : C) [Projective V] :
    ∃ (L : A) (R : C), Nonempty (Retract ((i.obj U ⊗ W) ⊗ j.obj V)
      ((i.obj L ⊗ ((i.obj X ⊗ W) ⊗ j.obj Y)) ⊗ j.obj R)) := by
  have := RingCategory.simpleUnit (C := A) k
  have := RingCategory.simpleUnit (C := C) k
  have := (coevaluation_mono_evaluation_epi X (Xᘁ : A)
    (fun z => a.ne' ((fpDim_eq_zero_iff k _).mpr ((IsZero.iff_id_eq_zero X).mpr z)))).2
  have : Epi (ε_ (ᘁY : C) Y) := by
    apply epi_of_nonzero_to_simple
    intro e
    apply b.ne'
    apply (fpDim_eq_zero_iff k _).mpr
    apply (IsZero.iff_id_eq_zero Y).mpr
    have t := ExactPairing.coevaluation_evaluation (ᘁY : C) Y
    simpa [e] using congrArg (fun f => (ρ_ Y).inv ≫ f ≫ (λ_ Y).hom) t.symm
  let L := U ⊗ (Xᘁ : A)
  let R := (ᘁY : C) ⊗ V
  let f : L ⊗ X ⟶ U := (α_ _ _ _).hom ≫ (𝟙 U ⊗ₘ ε_ X (Xᘁ)) ≫ (ρ_ U).hom
  let g : Y ⊗ R ⟶ V := (α_ _ _ _).inv ≫ (ε_ (ᘁY) Y ⊗ₘ 𝟙 V) ≫ (λ_ V).hom
  have := MultiringCategory.epi_tensorHom k (𝟙 U) (ε_ X (Xᘁ))
  have := MultiringCategory.epi_tensorHom k (ε_ (ᘁY) Y) (𝟙 V)
  have : Epi f := by unfold f;infer_instance
  have : Epi g := by unfold g;infer_instance
  let r : Retract U (L ⊗ X) := ⟨Projective.factorThru (𝟙 U) f,f,Projective.factorThru_comp ..⟩
  let s : Retract V (Y ⊗ R) := ⟨Projective.factorThru (𝟙 V) g,g,Projective.factorThru_comp ..⟩
  let w := (((r.map i).map (tensorRight W)).map (tensorRight (j.obj V))).trans
    ((s.map j).map (tensorLeft (i.obj (L ⊗ X) ⊗ W)))
  let e : (i.obj L ⊗ ((i.obj X ⊗ W) ⊗ j.obj Y)) ⊗ j.obj R ≅
      (i.obj (L ⊗ X) ⊗ W) ⊗ j.obj (Y ⊗ R) :=
    tensorIso ((α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _).symm (Iso.refl _)) (Iso.refl _) ≪≫
      α_ _ _ _ ≪≫ tensorIso (tensorIso (Functor.Monoidal.μIso i L X) (Iso.refl W))
        (Functor.Monoidal.μIso j Y R)
  exact ⟨L,R,⟨w.trans (Retract.ofIso e.symm)⟩⟩

omit [i.Additive] [j.Additive] [IsTensorFunctor k i] [IsTensorFunctor k j] in
/-- A single projective translate of W, with nonzero multipliers,
suffices to test all translates by projectives. -/
theorem projective_of_translate {X : A} {Y : C} {W : B}
    (a : 0 < fpDim k X) (b : 0 < fpDim k Y)
    (pr : Projective ((i.obj X ⊗ W) ⊗ j.obj Y)) (U : A) [Projective U] (V : C) [Projective V] :
    Projective ((i.obj U ⊗ W) ⊗ j.obj V) := by
  obtain ⟨L,R,⟨w⟩⟩ := translate_retract k i j W a b U V
  have := projective_tensor_left (i.obj L) ((i.obj X ⊗ W) ⊗ j.obj Y)
  have := projective_tensor_right (i.obj L ⊗ ((i.obj X ⊗ W) ⊗ j.obj Y)) (j.obj R)
  exact @Retract.projective _ _ _ _ w inferInstance

end FiniteFactorization
end CatLib
