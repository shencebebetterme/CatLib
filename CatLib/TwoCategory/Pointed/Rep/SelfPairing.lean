/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:33:56 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Lines
public import CatLib.GroupTheory.AssociatorNormalization
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # The loop value on a line of order two

On the skeletal categorical group, the evaluation of a self-dual degree
has scalar given by the restriction of the associator. The monoidal
functor to twisted graded vector spaces preserves this loop.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) (a : G) (p : a*a = 1)
local notation "D" => SkeletalCocycle ω h

@[instance_reducible] def degreePairing : ExactPairing (⟨a⟩ : D) (⟨a⟩ : D) where
  coevaluation' := ⟨CategoricalGroupModel.ext p.symm,1⟩
  evaluation' := ⟨CategoricalGroupModel.ext p,ω a a a⟩
  evaluation_coevaluation' := by
    apply CategoricalGroupModel.Hom.ext
    change 1 * (ω a a a * ω a a a) = (ω 1 1 a)⁻¹ * (ω a 1 1)⁻¹
    simpa [p,n.left,n.right,n.middle] using (h a a a a).symm
  coevaluation_evaluation' := by
    apply CategoricalGroupModel.Hom.ext
    change 1 * ((ω a a a)⁻¹ * ω a a a) = ω a 1 1 * ω 1 1 a
    simp [n.left,n.right]

include n p in
theorem line_self_pairing :
    ∃ q : ExactPairing (basis h a) (basis h a),
      q.coevaluation' ≫ q.evaluation' = (ω a a a : k) • 𝟙 _ := by
  let d := degreePairing h n a p
  let F := lines h
  have t : d.coevaluation' ≫ d.evaluation' = (⟨rfl,ω a a a⟩ : (𝟙_ D) ⟶ (𝟙_ D)) :=
    CategoricalGroupModel.Hom.ext (one_mul _)
  have s : F.map (d.coevaluation' ≫ d.evaluation') = (ω a a a : k) • 𝟙 (F.obj (𝟙_ D)) := by
    rw [t]
    exact lines_scalar h 1 _
  refine ⟨mapExactPairing F (⟨a⟩ : D) (⟨a⟩ : D),?_⟩
  change (ε F ≫ F.map d.coevaluation' ≫ δ F (⟨a⟩ : D) (⟨a⟩ : D)) ≫
    μ F (⟨a⟩ : D) (⟨a⟩ : D) ≫ F.map d.evaluation' ≫ η F = _
  rw [Category.assoc,Category.assoc,Functor.Monoidal.δ_μ_assoc,
    ← Category.assoc (F.map _),← F.map_comp,s,Linear.smul_comp,Linear.comp_smul,
    Category.id_comp,Functor.Monoidal.ε_η]

end CatLib.TwoCategory.Pointed
