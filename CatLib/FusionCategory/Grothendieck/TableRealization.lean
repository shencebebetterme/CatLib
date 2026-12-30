/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Grothendieck.MarkedCoefficients
public import CatLib.TensorCategory.Semisimple.MarkingRecognition
public import CatLib.TensorCategory.Basic

/-! # Fusion-category realizations of finite based rings -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace CatLib.FusionTable

/-- A fusion category over `k` together with a basis-preserving identification of
its Grothendieck ring with the table `t`. The object and morphism universes are independent. -/
structure Realization.{u, v, w} (k : Type w) [Field k] {n : ℕ}
    {t : FusionTable n} {unit dual} (h : t.Laws unit dual) where
  /-- The realizing fusion category. -/
  C : Type u
  [category : Category.{v} C]
  /-- The tensor, linear and semisimple structures of the realizing category. -/
  [fusion : FusionCategory k C]
  /-- Identification of the distinguished basis with simple isomorphism classes. -/
  identification : Categorification h.basedRingData k C

attribute [instance] Realization.category Realization.fusion

/-- Construct the based-ring identification from multiplication on the numbered
simple objects. The equivalence `e` supplies the rank as part of the construction. -/
def Realization.ofTable.{u, v, w} (k : Type w) [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)
    (C : Type u) [Category.{v} C] [FusionCategory k C]
    (e : Fin n ≃ SimpleClass C) (ht : categoryTable k e = t) : Realization k h := by
  refine ⟨C, Categorification.ofCoefficients k h.basedRingData e ?_⟩
  intro i j l
  rw [h.basedRingData_coeff, ← ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The realization retains exactly the numbering of the simple objects supplied to it. -/
@[simp] theorem Realization.ofTable_indices.{u, v, w} (k : Type w) [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)
    (C : Type u) [Category.{v} C] [FusionCategory k C]
    (e : Fin n ≃ SimpleClass C) (ht : categoryTable k e = t) :
    (Realization.ofTable k h C e ht).identification.indices = e := rfl

/-- The numbering carried by a realization recovers its multiplication table entry by entry. -/
theorem Realization.categoryTable_indices {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d} (Q : Realization K h)
    : categoryTable K Q.identification.indices = t := by
  funext i j k
  exact Int.ofNat_injective
    ((Q.identification.coeff_eq_multiplicity i j k).symm.trans (h.basedRingData_coeff i j k))

end CatLib.FusionTable
