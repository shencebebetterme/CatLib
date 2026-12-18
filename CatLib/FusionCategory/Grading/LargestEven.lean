/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:38:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InsideClasses
public import CatLib.FusionCategory.Symmetric.DimensionSignsOver

/-! # The largest Tannakian subcategory inside a symmetric subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable [CharZero k]

theorem largest_even (S : Sub) (sym : S ≤ S.centralizer) :
    ∃ E : Sub, E ≤ S ∧ E.Tannakian ∧ S.fpDim ≤ 2 * E.fpDim ∧
      ∀ T : Sub, T ≤ S → T.Tannakian → T ≤ E := by
  let := S.inheritedSymmetry sym
  let := SymmetricFusionCategory.ofExisting k S.Category
  let := SimpleClass.fintype k S.Category
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k S.Category
  let γ := p.grading k
  let A := γ.neutralClasses
  let E := S.inside A
  have tan : E.Tannakian := by
    let := SymmetricFusionCategory.ofExisting k A.Category
    let j : LinearBraidedEmbedding k A.Category C :=
      { F := A.property.ι ⋙ S.property.ι
        ff := A.property.fullyFaithfulι.comp S.property.fullyFaithfulι }
    exact tannakian_image j (p.neutral_isTannakian_over k hp)
  refine ⟨E,S.inside_self A,tan,?_,?_⟩
  · rw [show E.fpDim = _ from S.inside_fpDim A]
    rcases γ.neutral_eq_top_or_twice_fpDim with all | twice
    · rw [show A = ⊤ from all,fpDim_top]
      change S.fpDim ≤ 2 * S.fpDim
      linarith [S.fpDim_pos]
    · exact twice.le
  intro T le t
  apply (property_le_iff ..).mp
  intro X hx
  let Y : S.Category := ⟨X,(property_le_iff ..).mpr le _ hx⟩
  apply (S.inside_iff A Y).mpr
  intro i hi
  rcases Int.units_eq_one_or (γ.degree i) with one | neg
  · exact one
  obtain ⟨f,hf⟩ := hi
  let := mono_of_nonzero_from_simple hf
  let := S.exactInclusion.1
  have mem := T.property.prop_of_mono (S.property.ι.map f) hx
  obtain ⟨m,hm⟩ := t.2 _ mem
  rw [drinfeldDimension_map,← symmetricDimension_eq_drinfeldDimension] at hm
  obtain ⟨n,hn,hneg⟩ := p.dimension_odd k hp
    ((γ.component_simple_rep _ i).mpr neg) (Simple.not_isZero _)
  have eq : (m : k) + n = 0 := by rw [← hm,hneg,neg_add_cancel]
  rw [← Nat.cast_add,Nat.cast_eq_zero] at eq
  omega

/-- The join of commuting Tannakian subcategories is Tannakian. -/
theorem Tannakian.sup {S T : Sub} (s : S.Tannakian) (t : T.Tannakian)
    (c : S ≤ T.centralizer) : (S ⊔ T).Tannakian := by
  have sym : S ⊔ T ≤ (S ⊔ T).centralizer := by
    rw [centralizer_sup]
    exact sup_le (le_inf s.1 c) (le_inf ((S.le_centralizer_iff T).mp c) t.1)
  obtain ⟨E,_,h,_,great⟩ := largest_even _ sym
  exact h.of_le (sup_le (great S le_sup_left s) (great T le_sup_right t))

end CatLib.ClosedSimpleClasses
