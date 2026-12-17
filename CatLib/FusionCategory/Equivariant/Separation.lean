/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:23:32 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CarrierKernel
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.FusionCategory.Grading.TensorSupport

/-! # Matrix coefficients separating cosets of the carrier kernel -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
local notation "I" => 𝟙_ (EquivariantObject G C)
variable {P : ObjectProperty (EquivariantObject G C)}

section
include k

/-- A group element moving an arrow moves a vector in a tensor product
with a dual. The unitor and the cup used to bend the arrow are equivariant. -/
theorem exists_moved_vector (hp : IsTensorSubcategory P) {g : G} (hg : g ∉ carrierKernel P) :
    ∃ V : D, P V ∧ ∃ p : 𝟙_ C ⟶ V.obj, cc g I V p ≠ p := by
  by_contra! all
  apply hg
  intro X Y x y f
  let A := Xᘁ
  let V := Y ⊗ A
  let T := I ⊗ X
  let j : I ⟶ T ⊗ A := (ρ_ I).inv ≫ I ◁ η_ X A ≫ (α_ I X A).inv
  let a := (λ_ X).hom
  let b := a.hom ≫ f
  have eq := all V (hp.tensor y (hp.dual x).2) (j.hom ≫ (b ⊗ₘ 𝟙 A.obj))
  rw [conjugateCarrier_comp g I (T ⊗ A) V,conjugateCarrier_fixed g j,
    conjugateCarrier_tensor g T Y A A,
    show cc g A A (𝟙 A.obj) = 𝟙 A.obj from conjugateCarrier_fixed g (𝟙 A)] at eq
  dsimp only [b] at eq
  rw [conjugateCarrier_comp g T X Y,conjugateCarrier_fixed g a,tensorHom_id,tensorHom_id] at eq
  rw [show j.hom = (ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ η_ X.obj (X.objᘁ)) ≫
      (α_ (𝟙_ C) X.obj A.obj).inv from rfl] at eq
  simp only [id_tensorHom, Category.assoc] at eq
  apply (cancel_epi (λ_ X.obj).hom).mp
  exact (tensorRightHomEquiv (𝟙_ C) X.obj (X.objᘁ) Y.obj).injective eq

end

/-- A coefficient constant on the kernel, with value there exceeding
the value at the specified outside element by one. -/
theorem exists_separating_coefficient (hp : IsTensorSubcategory P) {g : G}
    (hg : g ∉ carrierKernel P) :
    ∃ (V : D) (_ : P V) (p : 𝟙_ C ⟶ V.obj) (r : V.obj ⟶ 𝟙_ C) (a : G → k),
      (∀ t, cc t I V p ≫ r = a t • 𝟙 (𝟙_ C)) ∧
      (∀ t ∈ carrierKernel P, a t - a g = 1) := by
  obtain ⟨V,v,p,moved⟩ := exists_moved_vector k hp hg
  let : Simple (I).obj := FusionCategory.simpleUnit k (C := C)
  obtain ⟨r,hr⟩ := (IsMultifusionCategory.semisimple (k := k) V.obj).simple_map_retract
    (sub_ne_zero.mpr (Ne.symm moved))
  have coeff (t : G) : ∃ a : k, cc t I V p ≫ r = a • 𝟙 (𝟙_ C) := by
    obtain ⟨a,h⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective
      (End.of (cc t I V p ≫ r))
    exact ⟨a,congrArg End.asHom h.symm⟩
  choose a ha using coeff
  refine ⟨V,v,p,r,a,ha,?_⟩
  intro t ht
  apply (IsTensorCategory.unit_scalars (k := k) (C := C)).injective
  apply End.ext
  change (a t - a g) • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C)
  rw [sub_smul,one_smul,← ha,← ha,ht I V hp.unit v p,← Preadditive.sub_comp,hr]
  rfl

end CatLib.EquivariantObject
