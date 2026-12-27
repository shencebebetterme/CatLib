/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionRing.Table.BasedRing
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # The based-ring realization of a numbered fusion category -/

@[expose] public section

noncomputable section
open CatLib CategoryTheory
open scoped Classical

namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {n : ℕ} (e : Fin n ≃ SimpleClass C)

/-- The distinguished basis in the universal Grothendieck ring is indexed by intrinsic
simple classes. It is transported from the book's regular matrix algebra. -/
def simpleBasis : Module.Basis (SimpleClass C) ℤ (GrothendieckRing C) :=
  (fusionClassBasis k).map (grothendieckFusionEquiv k).symm.toAddEquiv.toIntLinearEquiv

@[simp] theorem simpleBasis_apply (i : SimpleClass C) :
    simpleBasis k i = GrothendieckRing.of i.rep := by
  apply (grothendieckFusionEquiv k).injective
  change grothendieckFusionEquiv k ((grothendieckFusionEquiv k).symm (fusionClassBasis k i)) = _
  simp [grothendieckFusionEquiv_of, fusionObjectClass_rep]

/-- The regular ring of the numbered multiplication table is the universal Grothendieck
ring of the original category, as a based ring. -/
def categoryTableRingEquiv : (categoryTable_laws k e).regularAlgebra ≃+* GrothendieckRing C :=
  (categoryTable_laws k e).ringEquivOfBasis (simpleBasis k) e (fun i j => by
    simpa only [simpleBasis_apply] using categoryTable_grothendieck_mul k e i j)

@[simp] theorem categoryTableRingEquiv_basis (i : Fin n) :
    categoryTableRingEquiv k e ((categoryTable_laws k e).basis i) = GrothendieckRing.of (e i).rep := by
  simp [categoryTableRingEquiv]

/-- A numbered fusion category categorifies its own table in the book's sense. -/
def categoryTableCategorification : Categorification (categoryTable_laws k e).basedRingData k C where
  ringEquiv := categoryTableRingEquiv k e
  indices := e
  on_basis := categoryTableRingEquiv_basis k e

/-- A candidate based ring is categorified by this category exactly when its table is
a relabeling of the category's simple multiplication table. -/
theorem categorification_iff_isomorphic {t : FusionTable n} {u d} (ht : t.Laws u d) :
    Nonempty (Categorification ht.basedRingData k C) ↔ t.Isomorphic (categoryTable k e) := by
  rw [FusionTable.isomorphic_iff_based_ring_equiv ht (categoryTable_laws k e)]
  constructor
  · rintro ⟨Q⟩
    let p := Q.indices.trans e.symm
    refine ⟨p, Q.ringEquiv.trans (categoryTableRingEquiv k e).symm, fun i => ?_⟩
    apply (categoryTableRingEquiv k e).injective
    rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, categoryTableRingEquiv_basis]
    simpa only [p, Equiv.trans_apply, Equiv.apply_symm_apply] using
      (show Q.ringEquiv (ht.basis i) = GrothendieckRing.of (Q.indices i).rep from Q.on_basis i)
  · rintro ⟨p, f, hf⟩
    refine ⟨{ ringEquiv := f.trans (categoryTableRingEquiv k e), indices := p.trans e, on_basis := ?_ }⟩
    intro i
    change categoryTableRingEquiv k e (f (ht.basis i)) = _
    rw [hf, categoryTableRingEquiv_basis]
    rfl

/-- Test categorification without choosing a numbering of the simples or
supplying a rank equality. The relabeling supplies both. -/
theorem categorification_iff_relabels {t : FusionTable n} {u d} (ht : t.Laws u d) :
    Nonempty (Categorification ht.basedRingData k C) ↔
      FusionTable.Relabels (categoryRule k C) t := by
  constructor
  · rintro ⟨Q⟩
    have h : FusionTable.Relabels t (categoryTable k Q.indices) :=
      (categorification_iff_isomorphic k Q.indices ht).mp ⟨Q⟩
    exact (h.trans (categoryTable_relabels k Q.indices)).symm
  · rintro ⟨p,hp⟩
    apply (categorification_iff_isomorphic k p.symm ht).mpr
    refine ⟨Equiv.refl _, fun i j l => ?_⟩
    simpa only [categoryTable, categoryRule, Equiv.refl_apply, Equiv.apply_symm_apply] using
      (hp (p.symm i) (p.symm j) (p.symm l)).symm

end CatLib
