/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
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

/-- The numbering carried by a realization recovers its multiplication table entry by entry. -/
theorem Realization.categoryTable_indices {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d} (Q : Realization K h)
    [Fintype (SimpleClass Q.C)] : categoryTable K Q.identification.indices = t := by
  classical
  let e := Q.identification.indices
  let hc := categoryTable_laws K e
  let f := Q.identification.ringEquiv.trans (categoryTableRingEquiv K e).symm
  have basis (i : Fin n) : f (h.basis i) = hc.basis i := by
    apply (categoryTableRingEquiv K e).injective
    rw [show categoryTableRingEquiv K e (f (h.basis i)) = Q.identification.ringEquiv (h.basis i)
      from (categoryTableRingEquiv K e).apply_symm_apply _]
    exact (Q.identification.on_basis i).trans (categoryTableRingEquiv_basis K e i).symm
  funext i j k
  have mul := congrArg f (h.basis_mul i j)
  simp only [map_mul, map_sum, map_zsmul, basis] at mul
  rw [hc.basis_mul] at mul
  have coeff := congrArg (fun z => hc.basis.repr z k) mul
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply', Finsupp.smul_apply,
    Finsupp.single_apply, smul_ite, smul_zero, zsmul_one, Int.cast_id, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at coeff
  exact_mod_cast coeff

end CatLib.FusionTable
