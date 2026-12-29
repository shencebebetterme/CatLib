/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:57:48 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Numbering
public import CatLib.FusionCategory.Grothendieck.TableRealization

/-! # Realizing fusion rules by a family of simple objects

The unit row of the multiplication table separates the entries. Equality
of the sum of squared dimensions with the global dimension then proves
that none of the simple classes are missing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Laws
open CategoryTheory

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}
    (h : t.Laws u d) (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (V : Fin n → C) [∀ i, Simple (V i)]
    (prod : ∀ i j l, fusionMultiplicity k (V i) (V j) (V l) = t i j l)
    (total : ∑ i, fusionFPDim k (SimpleClass.of (V i)).rep ^ 2 =
      fusionGlobalFPDim (C := C) k)

include h prod in
theorem injective_of_products : Function.Injective (fun i => SimpleClass.of (V i)) := by
  intro i j eq
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp eq
  have m := fusionMultiplicity_congr k (Iso.refl (V u)) (Iso.refl (V i)) e
  rw [prod,prod,h.leftUnit,h.leftUnit,ite_eq_left rfl] at m
  by_contra ne
  simp [ne] at m

def numberingOfSimples : Fin n ≃ SimpleClass C :=
  let inj := h.injective_of_products k V prod
  Equiv.ofBijective _ ⟨inj,FusionCategory.surjective_of_sq_sum k _ inj total⟩

theorem table_of_simples :
    categoryTable k (h.numberingOfSimples k V prod total) = t := by
  funext i j l
  exact (fusionMultiplicity_congr k (SimpleClass.repOfIso (V i))
    (SimpleClass.repOfIso (V j)) (SimpleClass.repOfIso (V l))).trans (prod i j l)

def realizationOfSimples [IsAlgClosed k] : Realization k h :=
  .ofTable k h C _ (h.table_of_simples k V prod total)

end CatLib.FusionTable.Laws
