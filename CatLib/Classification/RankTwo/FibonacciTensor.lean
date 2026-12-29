/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:34:30 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciRule
public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Resize
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # The intrinsic dimension classifies tensor forms of the Fibonacci ring

Channel comparison gives either a linear tensor equivalence or one
after an automorphism negating √5. The latter must exchange the two
intrinsic dimensions. Transport to small models allows the input
categories to have arbitrary object and morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

section Transport
variable {k : Type*} [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

theorem TensorCategory.IsTensorEquivalent.globalDim_eq (e : TensorCategory.IsTensorEquivalent k C D) :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D := by
  obtain ⟨E,m,_,l⟩ := (TensorCategory.isTensorEquivalent_iff k C D).mp e
  exact FusionCategory.intrinsicDim_equivalence E

omit [IsAlgClosed k] in
theorem PivotallyEquivalent.tensor {p : PivotalStructure C} {q : PivotalStructure D}
    (e : PivotallyEquivalent k p q) : TensorCategory.IsTensorEquivalent k C D := by
  obtain ⟨E,l,m,_⟩ := e
  exact (TensorCategory.isTensorEquivalent_iff k C D).mpr
    ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

end Transport

namespace Fibonacci
open TensorCategory

local notation "s₅" => (Real.sqrt 5 : ℂ)
local notation "d₊" => ((5 + s₅) / 2)
local notation "d₋" => ((5 - s₅) / 2)

theorem dimensions_ne : d₊ ≠ d₋ := by
  intro h
  have h' : s₅ = 0 := by linear_combination h
  exact (show s₅ ≠ 0 by exact_mod_cast (Real.sqrt_pos_of_pos (by norm_num : 0 < (5:ℝ))).ne') h'

namespace Numbering
variable {C D : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [CategoryTheory.Category.{_} D] [FusionCategory ℂ D] (N : Numbering C) (M : Numbering D)

private theorem tensor_model (N : Numbering C) :
    ∃ (A : Type 1) (_ : CategoryTheory.Category.{0} A) (_ : FusionCategory ℂ A)
      (_ : Numbering A), IsTensorEquivalent ℂ C A := by
  obtain ⟨A,c,f,E,l,⟨m⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let a : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨A,c,f,N.map E,(isTensorEquivalent_iff ℂ C A).mpr ⟨E,m,a,l⟩⟩

include N M in
private theorem tensor_or_conjugate :
    IsTensorEquivalent ℂ C D ∨
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ s₅ = -s₅ ∧ globalDim ℂ C = σ (globalDim ℂ D) := by
  obtain ⟨A,c,f,P,e⟩ := N.tensor_model
  obtain ⟨B,c',f',Q,g⟩ := M.tensor_model
  obtain ⟨p,_⟩ := P.spherical
  obtain ⟨q,_⟩ := Q.spherical
  obtain ⟨⟨v⟩,d,⟨S⟩⟩ := Split.from_table P.label P.unit P.square
  obtain ⟨⟨w⟩,d',⟨T⟩⟩ := Split.from_table Q.label Q.unit Q.square
  let := P.uniquePivot
  rcases Split.pivotal_forms p q v w d d' S T with t|⟨σ,hσ,t⟩
  · exact .inl (e.trans (t.tensor.trans g.symm))
  · refine .inr ⟨σ,hσ,?_⟩
    rw [e.globalDim_eq,g.globalDim_eq]
    have b := conjugate_globalDim (C := B) σ.toRingEquiv
    let := FusionCategory.conjugate (C := B) σ.toRingEquiv
    exact (PivotallyEquivalent.tensor t).globalDim_eq.trans b

include N

/-- The ordinary and Yang–Lee dimensions exhaust all tensor forms. -/
theorem globalDim_cases : globalDim ℂ C = d₊ ∨ globalDim ℂ C = d₋ := by
  rcases N.tensor_or_conjugate standard with h|⟨σ,m,t⟩
  · exact .inl (h.globalDim_eq.trans standard_globalDim)
  · right
    rw [t,standard_globalDim,map_div₀,map_add,map_ofNat,map_ofNat,m,sub_eq_add_neg]

include M in
/-- Equal dimensions give an honest complex-linear tensor equivalence. -/
theorem tensor_iff : IsTensorEquivalent ℂ C D ↔ globalDim ℂ C = globalDim ℂ D := by
  refine ⟨IsTensorEquivalent.globalDim_eq,fun eq => ?_⟩
  rcases N.tensor_or_conjugate M with h|⟨σ,m,t⟩
  · exact h
  · exfalso
    apply dimensions_ne
    rw [eq] at t
    rcases M.globalDim_cases with a|a
    · rw [a,map_div₀,map_add,map_ofNat,map_ofNat,m,← sub_eq_add_neg] at t
      exact t
    · rw [a,map_div₀,map_sub,map_ofNat,map_ofNat,m,sub_neg_eq_add] at t
      exact t.symm

include M in
/-- The same invariant classifies pivotal equivalences for arbitrary choices
of pivot, since each such pivot is unique. -/
theorem pivotal_iff (p : PivotalStructure C) (q : PivotalStructure D) :
    PivotallyEquivalent ℂ p q ↔ globalDim ℂ C = globalDim ℂ D := by
  refine ⟨fun h => h.tensor.globalDim_eq,fun eq => ?_⟩
  obtain ⟨E,m,_,l⟩ := (isTensorEquivalent_iff ℂ C D).mp ((N.tensor_iff M).mpr eq)
  let := N.uniquePivot
  exact pivotallyEquivalent_of_unique p q E l

theorem tensor_standard_iff : IsTensorEquivalent ℂ C Category ↔ globalDim ℂ C = d₊ := by
  rw [N.tensor_iff standard,standard_globalDim]

/-- The FP dimensions cannot distinguish the two forms. -/
theorem globalFPDim : (fusionGlobalFPDim (C := C) ℂ : ℂ) = d₊ := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ Category
  have h : fusionGlobalFPDim (C := C) ℂ = fusionGlobalFPDim (C := Category) ℂ := by
    rw [← categoryTable_globalFPDim ℂ N.label, ← categoryTable_globalFPDim ℂ standard.label,
      N.table,standard.table]
  obtain ⟨s,eq⟩ := pseudoUnitary
  rw [h,← eq,← FusionCategory.intrinsicDim_eq ℂ Category s]
  exact standard_globalDim

theorem pseudoUnitary_iff : IsPseudoUnitary C ↔ IsTensorEquivalent ℂ C Category := by
  rw [N.tensor_standard_iff,← N.globalFPDim]
  constructor
  · rintro ⟨s,h⟩
    exact (FusionCategory.intrinsicDim_eq ℂ C s).trans h
  · intro h
    obtain ⟨p,_⟩ := N.spherical
    let s := fun i : SimpleClass C => p.iso.app i.rep
    exact ⟨s,(FusionCategory.intrinsicDim_eq ℂ C s).symm.trans h⟩

end Numbering
end Fibonacci
end CatLib
