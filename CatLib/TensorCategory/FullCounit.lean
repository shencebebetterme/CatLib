/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:50:37 +08:00
-/
module

public import CatLib.TensorCategory.FullSubquotients

/-! # Maximal subobjects in the image of a tensor embedding

The counit at Y identifies F(R(Y)) with the largest subobject belonging
to the image of F. This is the subobject comparison needed in EGNO 7.17.4.
-/

@[expose] public section
namespace CatLib.IsTensorFunctor

open CategoryTheory Limits

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full]
    {R : D ⥤ C} (adj : F ⊣ R)

include k in
/-- Every subobject of F(R(Y)) lies in the essential image by 6.3.1.
The adjunction therefore detects the kernel of the counit. -/
theorem mono_counit_of_full (Y : D) : Mono (adj.counit.app Y) := by
  let i := kernel.ι (adj.counit.app Y)
  obtain ⟨X, ⟨e⟩⟩ := essImage_of_mono k F i
  have h : F.preimage (e.hom ≫ i) = 0 := by
    apply (adj.homEquiv X Y).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit, F.map_preimage, Category.assoc,
      kernel.condition, comp_zero, F.map_zero, zero_comp]
  apply Preadditive.mono_of_kernel_zero
  apply (cancel_epi e.hom).mp
  rw [comp_zero, ← F.map_preimage (e.hom ≫ i), h, F.map_zero]

end CatLib.IsTensorFunctor
