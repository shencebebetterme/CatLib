/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Grothendieck.Fusion
public import Canon.Lemmas.TensorCat.FusionSubcategory

@[expose] public section
/-! # The Grothendieck ring of a fusion category in the basis of the simple objects -/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)]

/-- In a fusion category over an algebraically closed field, the class of an object `X` in the
Grothendieck ring is the sum of the classes of the simple objects `a` with the multiplicities
`dim Hom(a, X)`. -/
theorem mk_eq_sum_finrank_smul (X : C) :
    (mk X : GrothendieckRing C) =
      ∑ a : SimpleClass C, (Module.finrank k (a.out ⟶ X) : ℤ) • mk a.out := by
  classical
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  have hrepr : ∀ (x : GrothendieckRing C) (c : SimpleClass C) (m : GrothendieckRing C →+ ℤ),
      (∀ Y : C, m (mk Y) = (Module.finrank k (c.out ⟶ Y) : ℤ)) → m x = b.repr x c := by
    intro x c m hm
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, Finset.sum_eq_single c]
    · rw [map_zsmul, hb, hm, SimpleClass.finrank_hom_out k hsplit, ite_eq_left rfl]
      simp
    · intro a _ hac
      rw [map_zsmul, hb, hm, SimpleClass.finrank_hom_out k hsplit, ite_eq_right (Ne.symm hac)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [← b.sum_repr (mk X)]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (C := C) a.out
  rw [← hrepr (mk X) a m hm, hm, hb]

end GrothendieckRing

end TensorCat
