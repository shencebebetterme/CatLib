/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:45:29 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Supported
public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom

/-! # Finite braid images via a fusion subcategory of the square -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false

open ArtinBraid FusionCenter ClosedSimpleClasses Limits Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1600000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
  [Fintype (SimpleClass D)]
  (T : DeligneTensorProduct.{u,u+1} k C C D) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj

/-- If a fusion subcategory of the square contains all diagonal simple
pairs, finite braid images in its center imply the same for the original
center. No integrality or nondegeneracy hypothesis is used. -/
theorem center_descent (S : ClosedSimpleClasses k D)
    (diag : ∀ i : SimpleClass C, S.property ((J).obj (i.rep,i.rep)))
    (fin : PropertyF (Center S.Category)) : PropertyF (Center C) := by
  intro Y n
  let Z := T.centerExterior.obj (Y,Y)
  obtain ⟨W,u,v,fix,cross⟩ := crossing_supported Z (S.supportedPart Z.1)
  obtain ⟨m,a,⟨e⟩⟩ := exists_rep_decomposition k Y.1
  let V (i : Fin m) := (a i).rep
  let p (i : Fin m) := e.hom ≫ biproduct.π V i
  let q (i : Fin m) := biproduct.ι V i ≫ e.inv
  have sum : ∑ i, p i ≫ q i = 𝟙 _ := by
    have h : e.hom ≫ (∑ i, biproduct.π V i ≫ biproduct.ι V i) ≫ e.inv = 𝟙 _ := by
      rw [biproduct.total,Category.id_comp,Iso.hom_inv_id]
    rw [Preadditive.sum_comp,Preadditive.comp_sum] at h
    simpa only [p,q,Category.assoc] using h
  refine finite_of_diagonal (k := k) (Center.forget C) (J) (fun i => p i ≫ q i)
    sum (F := carrier S) (X := W) u v ?_ ?_ ?_ n (fin W n)
  · apply paired_crossing
    exact cross.trans (congrArg (fun f => (u ⊗ₘ u) ≫ f)
      (T.centerExterior_crossing (Y,Y) (Y.1,Y.1)))
  · intro i
    change (J).map ((p i ×ₘ p i) ≫ (q i ×ₘ q i)) ≫ _ = (J).map ((p i ×ₘ p i) ≫ (q i ×ₘ q i))
    rw [Functor.map_comp,Category.assoc,fix (diag (a i))]
  · intro X f g eq
    apply (T.exteriorHomEquiv X X X X).injective
    rw [T.exteriorHomEquiv_tmul,T.exteriorHomEquiv_tmul,eq]

end CatLib.DiagonalBraid
