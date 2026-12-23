/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:42:06 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.AutomaticExactness
public import CatLib.TensorCategory.Module.EnvelopingExactAction
public import CatLib.CategoryTheory.Abelian.DeligneProjective

/-! # Exterior projectives test exactness of the two-sided action -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization
open MonoidalLeftAction
open scoped MonoidalLeftAction

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]


variable {E : Type*} [Category.{v} E] [FiniteMultitensorCategory k E]
    [MonoidalLeftAction E B] [LinearModuleCategory E B k]
    (T : DeligneTensorProduct.{v,max (v+1) l} k A C E)
    (act : ∀ (X : A) (Y : C) (Z : B),
      Nonempty (T.tensor.obj.obj (X,Y) ⊙ₗ Z ≅ (i.obj X ⊗ Z) ⊗ j.obj Y))
include act

omit [i.Full] [j.Full] [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [j.Additive]
  [IsTensorFunctor k j] [i.Monoidal] [j.Monoidal] in
/-- For every realization of the left and right translations by the
Deligne product, the test on pairs is equivalent to module exactness. -/
theorem exterior_exact_iff :
    IsExactModuleAction E B ↔ TwoSidedExact (k := k) i j := by
  constructor
  · intro h P hp Q hq V
    exact Projective.of_iso (act P Q V).some (h _ (T.projective P Q) V)
  intro h
  obtain ⟨G,pG,sG⟩ := FiniteAbelianCategory.exists_projective_separator (C := A) k
  obtain ⟨H,pH,sH⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  intro P hp V
  let F := actionRight E V
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let Q := T.tensor.obj.obj (G,H)
  let _ : Projective (F.obj Q) := Projective.of_iso (act G H V).some.symm (h G H V)
  obtain ⟨n,a,b,dec⟩ := T.projective_identity_sum G H sG sH P
  change Projective (F.obj P)
  constructor
  intro X Y f g eg
  refine ⟨∑ j, F.map (a j) ≫ Projective.factorThru (F.map (b j) ≫ f) g, ?_⟩
  rw [Preadditive.sum_comp]
  simp only [Category.assoc,Projective.factorThru_comp]
  simp only [← Category.assoc,← Functor.map_comp,← Preadditive.sum_comp]
  rw [← F.map_sum,dec,F.map_id,Category.id_comp]

/-- Question 3.12 in terms of exactness over the Deligne product. -/
theorem Disjoint.exact_module (d : Disjoint (k := k) i j)
    (eq : globalFPDim k B = globalFPDim k A * globalFPDim k C) :
    IsExactModuleAction E B :=
  (exterior_exact_iff T act).mpr (d.automatic_exactness eq)

end FiniteFactorization
end CatLib
