/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 21:36:46 +08:00
-/
module

public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.Recognition

/-! # Tensor structures recognized on a fixed linear monoidal category -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Add duals and bilinearity to a compatible locally finite structure. -/
theorem AdmitsLocallyFinite.multitensor (h : AdmitsLocallyFinite k C)
    (r : Nonempty (RigidCategory C)) (a : MonoidalPreadditive C) (l : MonoidalLinear k C) :
    AdmitsMultitensor k C := by
  let := abelianOfPreadditive _ h.abelian
  let := h.laws
  let := r.some
  let : IsMultitensorCategory k C := { }
  exact .ofExisting k C

/-- A finite multitensor category whose objects decompose as finite
biproducts of simples is multifusion. -/
theorem AdmitsMultitensor.multifusion (h : AdmitsMultitensor k C)
    (finite : Finite (SimpleClass C)) (ss : HasSimpleBiproducts C) :
    AdmitsMultifusion k C := by
  let := abelianOfPreadditive _ h.abelian
  let := h.additive
  let := h.rigid.some
  let := @h.laws ‹RigidCategory C›
  let := IsMultifusionCategory.ofSemisimple k C
    (fun X => (hasSimpleBiproduct_iff X).mp (ss.decompose X))
  exact .ofExisting k C

theorem AdmitsMultitensor.tensor (h : AdmitsMultitensor k C)
    (scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))) : AdmitsTensor k C := by
  let := abelianOfPreadditive _ h.abelian
  let := h.additive
  let := h.rigid.some
  let := @h.laws ‹RigidCategory C›
  let : IsTensorCategory k C := { unit_scalars := scalars }
  exact .ofExisting k C

theorem AdmitsMultifusion.fusion (h : AdmitsMultifusion k C)
    (scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))) : AdmitsFusion k C := by
  let := abelianOfPreadditive _ h.abelian
  let := h.additive
  let := h.rigid.some
  let := @h.laws ‹RigidCategory C›
  let : IsFusionCategory k C := { unit_scalars := scalars }
  exact .ofExisting k C

end CatLib
