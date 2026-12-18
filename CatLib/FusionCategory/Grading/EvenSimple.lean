/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:35:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LargestEven
public import CatLib.FusionCategory.Grading.AdjointCentralizer

/-! # Recognizing simple objects in a Tannakian subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open FusionCenter
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- A simple object centralizing itself and having nonnegative integral
Drinfeld dimension belongs to a Tannakian subcategory. -/
theorem exists_tannakian_of_self (i : SimpleClass C) (c : Centralizes i.rep i.rep)
    (dim : ∃ m : ℕ, drinfeldDimension k i.rep = m) :
    ∃ E : ClosedSimpleClasses k C, E.Tannakian ∧ E.mem i := by
  let P : ObjectProperty C := fun X => X = i.rep
  have t : IsTensorSubcategory (tensorSerreClosure P) := tensorSerreClosure_isTensor _
  let S := t.simpleClasses (k := k)
  have eq : S.property = tensorSerreClosure P := t.simpleClasses_property
  have mem : S.property i.rep := by rw [eq]; exact fun _ _ _ h => h _ rfl
  have sym : S ≤ S.centralizer := by
    apply (property_le_iff ..).mp
    rw [centralizer,centralizerClasses_property,eq,braidedCentralizer_tensorSerreClosure (k := k)]
    let T := centralizerClasses k P
    rw [← centralizerClasses_property k P]
    intro X hx
    apply hx T.property T.isTensor (T.isTensor.serre k)
    rintro _ rfl
    exact (T.simple_rep i).mpr (show T.mem i from fun _ h => h ▸ c)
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
  let I : S.Category := ⟨i.rep,mem⟩
  let := S.exactInclusion.1
  let : Simple I := @Functor.simple_of_simple_obj _ _ _ _ _ _ S.property.ι _ _ _ _ I
    (inferInstanceAs (Simple i.rep))
  refine ⟨E,tan,(E.simple_rep i).mp ((S.inside_iff A I).mpr ?_)⟩
  have d : γ.component k S.Category (γ.degree (SimpleClass.of I)) I := by
    rintro l ⟨f,hf⟩
    let := isIso_of_hom_simple hf
    exact congrArg γ.degree (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩)
  rcases Int.units_eq_one_or (γ.degree (SimpleClass.of I)) with one | neg
  · rw [one] at d
    exact d
  rw [neg] at d
  obtain ⟨n,hn,hneg⟩ := p.dimension_odd k hp d (Simple.not_isZero I)
  obtain ⟨m,hm⟩ := dim
  change drinfeldDimension k (S.property.ι.obj I) = _ at hm
  rw [drinfeldDimension_map,← symmetricDimension_eq_drinfeldDimension] at hm
  have a : (m : k) + n = 0 := by rw [← hm,hneg,neg_add_cancel]
  rw [← Nat.cast_add,Nat.cast_eq_zero] at a
  omega

end CatLib.ClosedSimpleClasses
