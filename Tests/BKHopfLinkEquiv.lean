/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:44:57 +08:00
-/
import CatLib.Modular.HopfLinkEquiv

/-! # The Hopf-link character map has all functions as its image -/

open CategoryTheory CatLib CatLib.FusionCenter
open scoped TensorProduct Classical

-- The inverse constructs the primitive idempotent for each single label.
example (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k) (i : SimpleClass C) :
    ∃ p : k ⊗[ℤ] GrothendieckRing C, p * p = p ∧
      ∀ j, hopfLinkEquiv k r hm p j = if i = j then 1 else 0 := by
  classical
  let e := hopfLinkEquiv k r hm
  let δ (j : SimpleClass C) : k := if i = j then 1 else 0
  refine ⟨e.symm δ, e.injective ?_, fun j => congrFun (e.apply_symm_apply δ) j⟩
  rw [map_mul, e.apply_symm_apply]
  ext j
  by_cases h : i = j <;> simp [δ, h]

#print axioms hopfLinkScalarExtension
#print axioms hopfLinkScalarExtension_surjective
#print axioms hopfLinkEquiv
#print axioms hopfLinkEquiv_tmul
#print axioms hopfLinkEquiv_simple
