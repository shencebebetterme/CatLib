module

public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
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
  letI := Fintype.ofEquiv (Fin n) e
  have mul (i j : Fin n) : simpleBasis k (e i) * simpleBasis k (e j) =
      ∑ l, (t i j l : ℤ) • simpleBasis k (e l) := by
    simpa only [simpleBasis_apply, ht] using categoryTable_grothendieck_mul k e i j
  refine ⟨C, { ringEquiv := h.ringEquivOfBasis (simpleBasis k) e mul, indices := e, on_basis := ?_ }⟩
  intro i
  exact (h.ringEquivOfBasis_basis _ e mul i).trans (simpleBasis_apply k (e i))

set_option backward.isDefEq.respectTransparency false in
/-- The realization retains exactly the numbering of the simple objects supplied to it. -/
@[simp] theorem Realization.ofTable_indices.{u, v, w} (k : Type w) [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)
    (C : Type u) [Category.{v} C] [FusionCategory k C]
    (e : Fin n ≃ SimpleClass C) (ht : categoryTable k e = t) :
    (Realization.ofTable k h C e ht).identification.indices = e := rfl

end CatLib.FusionTable
