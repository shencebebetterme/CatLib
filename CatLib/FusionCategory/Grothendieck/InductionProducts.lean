/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:27:29 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # Products recovered from a tensor functor's multiplicity matrix

Expanding either side of the tensorator computes the same multiplicity.
This determines products even when the images of simples are reducible,
as long as their classes span the desired part of the target ring.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The structure constants of a tensor functor in possibly non-simple
images. We use the column of maps to a fixed target simple as in induction
Gram matrices. -/
theorem tensorFunctor_induction_products (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (X : ι → C) (e : ι ≃ SimpleClass C) (iso : ∀ i, (e i).rep ≅ X i)
    (d : κ ≃ SimpleClass D) (H : Matrix ι κ ℤ)
    (h : ∀ i s, (Module.finrank k (F.obj (X i) ⟶ (d s).rep) : ℤ) = H i s)
    (i j : ι) (l : κ) :
    (∑ a, H i a * ∑ b, H j b * (fusionMultiplicity k (d a).rep (d b).rep (d l).rep : ℤ)) =
      ∑ m, (fusionMultiplicity k (X i) (X j) (X m) : ℤ) * H m l := by
  let := Fintype.ofEquiv _ e
  let := Fintype.ofEquiv _ d
  have col (a : ι) (b : κ) :
      (Module.finrank k ((d b).rep ⟶ F.obj (X a)) : ℤ) = H a b := by
    rw [(IsMultifusionCategory.semisimple (k := k) _).finrank_simple_swap k (d b),h]
  calc
    _ = (Module.finrank k ((d l).rep ⟶ F.obj (X i) ⊗ F.obj (X j)) : ℤ) := by
      erw [hom_finrank_map_eq_sum_simples k (tensorRight (F.obj (X j))) (d l).rep (F.obj (X i)),
        ← Equiv.sum_comp d,Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.cast_mul,col]
      congr 1
      change _ = (Module.finrank k ((d l).rep ⟶ (d a).rep ⊗ F.obj (X j)) : ℤ)
      erw [hom_finrank_map_eq_sum_simples k (tensorLeft (d a).rep) (d l).rep (F.obj (X j)),
        ← Equiv.sum_comp d,Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Nat.cast_mul,col]
      rfl
    _ = _ := by
      rw [(Linear.homCongr k (Iso.refl _) (Functor.Monoidal.μIso F (X i) (X j))).finrank_eq,
        (IsMultifusionCategory.semisimple (k := k) _).finrank_map_sum k F,
        ← Equiv.sum_comp e,Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul,(Linear.homCongr k (iso m) (Iso.refl _)).finrank_eq,
        (Linear.homCongr k (Iso.refl _) (F.mapIso (iso m))).finrank_eq,col]
      rfl

end CatLib
