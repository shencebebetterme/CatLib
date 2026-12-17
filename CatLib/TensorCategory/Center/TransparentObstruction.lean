/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:31:59 +08:00
-/
module

public import CatLib.TensorCategory.Center.Factorizable
public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom

/-! # A transparent obstruction to factorizability

On a transparent object the two central embeddings agree. If the object is
nonzero and has no map to the unit, the exterior Hom formula then rules out
fullness of the functor of EGNO 8.6.2. This argument needs no finiteness of
the set of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

variable {k : Type} [Field k] {C : Type 1} [Category.{0} C] [MultitensorCategory k C]
  [BraidedCategory C] {P : Type 1} [Category.{0} P] [Abelian P] [Linear k P]

/-- A nonzero transparent object orthogonal to the unit obstructs fullness. -/
theorem centerLift_not_full (T : DeligneTensorProduct.{0,1} k C C P)
    (X : C) (h : ∀ Y, (β_ X Y).hom = (β_ Y X).inv)
    (nz : 𝟙 X ≠ 0) (zero : ∀ f : X ⟶ 𝟙_ C, f = 0) : ¬ (centerLift k C T).Full := by
  intro full
  let F := centerLift k C T
  let : F.Linear k := (T.lift (centralPairBilinear k C)).property.2
  let i : (Center.ofBraided C).obj X ≅ (reverseBraided (A := C)).obj X := by
    refine @Center.isoMk C _ _ _ _ ⟨𝟙 X, fun Y => ?_⟩ (by change IsIso (𝟙 X); infer_instance)
    change 𝟙 X ▷ Y ≫ (β_ Y X).inv = (β_ X Y).hom ≫ Y ◁ 𝟙 X
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, h]
  let a := (centerLiftPositive k C T).app X
  let b := (centerLiftNegative k C T).app X
  let e : F.obj (T.tensor.obj.obj (X, 𝟙_ C)) ≅ F.obj (T.tensor.obj.obj (𝟙_ C, X)) :=
    a ≪≫ i ≪≫ b.symm
  obtain ⟨f, hf⟩ := F.map_surjective e.hom
  obtain ⟨v, rfl⟩ := (T.mapTensor_bijective_of_universal (𝟙_ C) X X (𝟙_ C)).2 f
  have hv : v = 0 := by
    clear hf
    induction v using TensorProduct.inductionOn with
    | tmul f g => rw [zero f, TensorProduct.zero_tmul]
    | add _ _ ha hb => rw [ha, hb, add_zero]
  rw [hv, map_zero, F.map_zero] at hf
  have hi : i.hom = 0 := by
    calc
      i.hom = a.inv ≫ e.hom ≫ b.hom := by simp [e]
      _ = 0 := by rw [← hf, Limits.zero_comp, Limits.comp_zero]
  exact nz (congrArg Center.Hom.f hi)

end CatLib.FusionCenter
