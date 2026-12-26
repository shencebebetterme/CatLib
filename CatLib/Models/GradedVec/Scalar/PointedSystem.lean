/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.PointedVecG
public import CatLib.Models.GradedVec.Scalar.Braided

@[expose] public section
/-! # Braided fusion categories with a strict system of invertible representatives -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace PointedCenter

namespace GroupFamily

universe w v u u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [CommGroup G] (P : GroupFamily k D G)

variable [MonoidalPreadditive D] [HasFiniteBiproducts D] [BraidedCategory D]

/-- The tensorator of direct sums of members intertwines the braiding of the ambient category
with the monomial matrix of the braiding scalars of the family. -/
theorem tensorator_comp_matHom_braiding (c : G → G → kˣ)
    (hbraid : ∀ g h : G, (β_ (P.obj g) (P.obj h)).hom ≫ (P.mulIso h g).hom =
      (c g h : k) • ((P.mulIso g h).hom ≫ P.eqHom (g * h) (h * g)))
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (d : ι → G) (d' : κ → G) :
    P.tensorator d d' ≫ P.matHom (fun p : ι × κ => d p.1 * d' p.2)
        (fun q : κ × ι => d' q.1 * d q.2)
        (Matrix.of fun p q => if Equiv.prodComm ι κ p = q then (c (d p.1) (d' p.2) : k) else 0) =
      (β_ (P.sumObj d) (P.sumObj d')).hom ≫ P.tensorator d' d := by
  refine P.tensor_hom_ext d d' fun i j => ?_
  rw [P.ι_tensor_ι_comp_tensorator_assoc,
    P.ι_matHom_of_equiv (fun p : ι × κ => d p.1 * d' p.2) (fun q : κ × ι => d' q.1 * d q.2)
      (Equiv.prodComm ι κ) (fun p => (c (d p.1) (d' p.2) : k)) (i, j),
    BraidedCategory.braiding_naturality_assoc, P.ι_tensor_ι_comp_tensorator,
    reassoc_of% (hbraid (d i) (d' j))]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rfl

end GroupFamily

end PointedCenter
