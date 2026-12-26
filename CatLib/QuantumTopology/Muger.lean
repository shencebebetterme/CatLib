/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:56:36 +08:00
-/
module

public import CatLib.QuantumTopology.Deligne
public import CatLib.QuantumTopology.Subcategory
public import CatLib.TensorCategory.ProdBraided
import CatLib.TensorCategory.ModularFactorization.Theorems
import CatLib.TensorCategory.NondegenerateFactorization.Theorems

/-! # Müger factorization in the two presentations (R160 and R508)

A modular subcategory of a premodular category already splits off.
Modularity of the ambient category enters only to infer modularity of
the second factor.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (P Q : ObjectProperty C)

theorem productBraided [P.IsMonoidal] [Q.IsMonoidal] (e : Q = CatLib.TensorCategory.centralizer P) :
    CatLib.TensorCategory.IsProdBraided ((P.ι.prod Q.ι) ⋙ tensor C) := by
  subst Q
  exact CatLib.TensorCategory.isProdBraided_tensor_centralizer P

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]

private theorem productNondegenerate [IsAlgClosed k] [CatLib.AdmitsFusion k C]
    [CatLib.TensorCategory.IsFusionSubcategory k P] [Q.IsMonoidal] (e : Q = CatLib.TensorCategory.centralizer P)
    (h : CatLib.TensorCategory.IsNondegenerate k P.FullSubcategory) :
    CatLib.TensorCategory.IsDeligneProduct k ((P.ι.prod Q.ι) ⋙ tensor C) ∧
      (CatLib.TensorCategory.IsNondegenerate k C ↔ CatLib.TensorCategory.IsNondegenerate k Q.FullSubcategory) := by
  subst Q
  obtain ⟨⟨p, _⟩, n⟩ := CatLib.TensorCategory.isDeligneProduct_tensor_centralizer_of_isNondegenerate_proved P h
  exact ⟨p, n⟩

private theorem productModular [RightRigidCategory C] (e : Q = CatLib.TensorCategory.centralizer P)
    (θ : 𝟭 C ≅ 𝟭 C) (h : CatLib.TensorCategory.IsPremodular k θ)
    (split : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (hp : CatLib.TensorCategory.IsModularSubcategory k θ P) :
    CatLib.TensorCategory.IsDeligneProduct k ((P.ι.prod Q.ι) ⋙ tensor C) := by
  classical
  subst Q
  let := h.1
  let := SimpleClass.finite_of_admits k C
  let := Fintype.ofFinite (CatLib.SimpleClass C)
  obtain ⟨_, d, _⟩ := (CatLib.TensorCategory.isModularSubcategory_iff_isThickMonoidal k θ P).mp hp
  exact CatLib.TensorCategory.isDeligneProduct_tensor_centralizer k θ h split P
    (Finset.univ.filter fun a => P a.rep) (fun a => by simp)
    ((CatLib.TensorCategory.isModularSubcategory_iff_isUnit_det k θ P d h _ (fun a => by simp)).mp hp)

end Braided

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- The subcategory's dimension is the only nonvanishing hypothesis
for factorization. In particular the ambient dimension can vanish. -/
theorem mugerProductOfNonzero (nz : FusionCategory.intrinsicDim k S.Category ≠ 0)
    (h : IsMugerNondegenerate S.Category) :
    CatLib.TensorCategory.IsDeligneProduct k ((S.property.ι.prod S.centralizer.property.ι) ⋙ tensor C) := by
  let := AdmitsFusion.ofExisting k C
  let := fusionSubcategory S
  let := BraidedFusionCategory.ofExisting k S.Category
  exact (productNondegenerate _ _ (centralizer_eq S)
    ((nondegenerate_iff_of_ne_zero k S.Category nz).mpr h)).1

/-- R160 with CatLib's two full subcategories, including the comparison
of nondegeneracy in the ambient category and in its second factor. -/
theorem mugerFactorization [CharZero k] (h : IsMugerNondegenerate S.Category) :
    CatLib.TensorCategory.IsDeligneProduct k ((S.property.ι.prod S.centralizer.property.ι) ⋙ tensor C) ∧
      (IsMugerNondegenerate C ↔ IsMugerNondegenerate S.centralizer.Category) := by
  let := AdmitsFusion.ofExisting k C
  let := fusionSubcategory S
  let := BraidedFusionCategory.ofExisting k S.Category
  let := BraidedFusionCategory.ofExisting k S.centralizer.Category
  rw [← nondegenerate_iff k C, ← nondegenerate_iff k S.centralizer.Category]
  exact productNondegenerate _ _ (centralizer_eq S) ((nondegenerate_iff k S.Category).mpr h)

/-- The Deligne product assertion of R508 with only the ambient ribbon
and modularity of the first factor. -/
theorem premodularFactorization (r : RibbonStructure C) (h : (S.restrictRibbon r).IsModular k) :
    CatLib.TensorCategory.IsDeligneProduct k ((S.property.ι.prod S.centralizer.property.ι) ⋙ tensor C) :=
  productModular _ _ (centralizer_eq S) r.θ (premodular k r)
    (fun X _ => split_of_isAlgClosed C k X)
    ((modularSubcategory_iff S r).mpr h)

/-- R508, with the ambient and both restricted twists fixed. -/
theorem modularCentralizer (r : RibbonStructure C) (hm : r.IsModular k)
    (h : (S.restrictRibbon r).IsModular k) :
    (S.centralizer.restrictRibbon r).IsModular k := by
  rw [← modularSubcategory_iff, centralizer_eq]
  exact (CatLib.TensorCategory.isModularSubcategory_centralizer_and_isDeligneProduct_proved
    r.θ ((modularCriterion k r).mpr hm)
    (fun X _ => split_of_isAlgClosed C k X)
    S.property ((modularSubcategory_iff S r).mpr h)).1

end CatLib.QuantumTopology
