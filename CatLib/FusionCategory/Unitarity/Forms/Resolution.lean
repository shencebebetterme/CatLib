/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:35 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Contravariant
public import CatLib.TensorCategory.Existence
public import CatLib.CategoryTheory.Semisimple.SimpleRepresentatives

/-! # Resolving a form into simple forms

A resolution of the identity by adjoint pairs may be redundant.
Redundancy lets these resolutions descend to isometric summands
without rechoosing bases. The initial resolutions use the actual
simple biproducts of the fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (D : ContravariantTensor C)
  {X Y : C}

/-- A choice of one form on the representative of each simple class. -/
abbrev SimpleForms := ∀ i : SimpleClass C, D.Form i.rep

/-- A finite family of simple summands with adjoint inclusions and projections. -/
structure Resolution (s : D.SimpleForms) {X : C} (p : D.Form X) where
  index : Type
  [finite : Fintype index]
  label : index → SimpleClass C
  ι : ∀ j, (label j).rep ⟶ X
  π : ∀ j, X ⟶ (label j).rep
  total : ∑ j, π j ≫ ι j = 𝟙 X
  adj_ι (j : index) : D.adj (s (label j)) p (ι j) = π j
  adj_π (j : index) : D.adj p (s (label j)) (π j) = ι j

attribute [instance] Resolution.finite

/-- A form is admissible if it admits a resolution by the given simple forms. -/
def Admissible (s : D.SimpleForms) {X : C} (p : D.Form X) : Prop :=
  Nonempty (D.Resolution s p)

theorem simple (s : D.SimpleForms) (i : SimpleClass C) : D.Admissible s (s i) :=
  ⟨{ index := Unit
     label _ := i
     ι _ := 𝟙 _
     π _ := 𝟙 _
     total := by simp
     adj_ι _ := D.adj_id _
     adj_π _ := D.adj_id _ }⟩

/-- Every object admits an admissible form. The sum of forms on its
simple biproduct coordinates gives the requested isomorphism. -/
theorem exists_admissible (s : D.SimpleForms) (X : C) :
    ∃ p : D.Form X, D.Admissible s p := by
  let := AdmitsFusion.ofExisting ℂ C
  let := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  obtain ⟨d⟩ := SimpleClass.nonempty_decomposition X
  let a := ∑ i, d.π i ≫ (s (d.idx i)).hom ≫ (D.F.map (d.π i)).unop
  let b := ∑ i, (D.F.map (d.ι i)).unop ≫ (s (d.idx i)).inv ≫ d.ι i
  have r (i) : a ≫ (D.F.map (d.ι i)).unop = d.π i ≫ (s (d.idx i)).hom := by
    unfold a
    rw [Preadditive.sum_comp,Fintype.sum_eq_single i]
    · rw [assoc,assoc,← unop_comp,← D.F.map_comp,d.ι_π,D.F.map_id,unop_id,comp_id]
    · intro j ne
      rw [assoc,assoc,← unop_comp,← D.F.map_comp,d.ι_π_ne i j ne.symm,D.F.map_zero]
      simp
  have l (i) : d.ι i ≫ a = (s (d.idx i)).hom ≫ (D.F.map (d.π i)).unop := by
    unfold a
    rw [Preadditive.comp_sum,Fintype.sum_eq_single i]
    · rw [← assoc,d.ι_π,id_comp]
    · intro j ne
      rw [← assoc,d.ι_π_ne i j ne.symm,zero_comp]
  have ab : a ≫ b = 𝟙 X := by
    unfold b
    rw [Preadditive.comp_sum,← d.total]
    apply Finset.sum_congr rfl
    intro i _
    rw [← assoc,r,assoc,Iso.hom_inv_id_assoc]
  have ba : b ≫ a = 𝟙 _ := by
    unfold b
    rw [Preadditive.sum_comp,← unop_id,← D.F.map_id,← d.total,D.F.map_sum,unop_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [assoc,assoc,l,Iso.inv_hom_id_assoc,D.F.map_comp,unop_comp]
  refine ⟨⟨a,b,ab,ba⟩,⟨{ index := Fin d.n
                         label := d.idx
                         ι := d.ι
                         π := d.π
                         total := d.total
                         adj_ι := fun i => (D.adj_eq _ _ _ _).mpr (r i)
                         adj_π := fun i => (D.adj_eq _ _ _ _).mpr (l i).symm }⟩⟩

end CatLib.ContravariantTensor
