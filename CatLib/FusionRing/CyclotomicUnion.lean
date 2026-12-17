/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:32:40 +08:00
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Descent to one finite cyclotomic level

The cyclotomic extension inside a characteristic zero field is a
directed union of single-root fields when all the roots of unity
are available. A vector in the span over the union belongs to a
span at a single level, regardless of the size of the spanning set.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false

variable (L : Type*) [Field L] [CharZero L]

/-- The union of cyclotomic fields inside L. -/
def cyclotomicUnion : IntermediateField ℚ L :=
  ⨆ z : {z : L // IsOfFinOrder z}, ℚ⟮z.val⟯

namespace cyclotomicUnion
variable {L} [IsAlgClosed L]

omit [IsAlgClosed L] in
theorem adjoin_le {z : L} (h : IsOfFinOrder z) : ℚ⟮z⟯ ≤ cyclotomicUnion L :=
  le_iSup (fun z : {z : L // IsOfFinOrder z} => ℚ⟮z.val⟯) ⟨z,h⟩

omit [IsAlgClosed L] in
theorem root_le {n : ℕ} [NeZero n] {z u : L} (prim : IsPrimitiveRoot u n)
    (h : z ^ n = 1) : ℚ⟮z⟯ ≤ ℚ⟮u⟯ := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨rfl⟩
  obtain ⟨i,_,e⟩ := prim.eq_pow_of_pow_eq_one h
  rw [← e]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) i

theorem common {z w : L} (hz : IsOfFinOrder z) (hw : IsOfFinOrder w) :
    ∃ u : L, IsOfFinOrder u ∧ ℚ⟮z⟯ ≤ ℚ⟮u⟯ ∧ ℚ⟮w⟯ ≤ ℚ⟮u⟯ := by
  obtain ⟨n,hn,ez⟩ := hz.exists_pow_eq_one
  obtain ⟨m,hm,ew⟩ := hw.exists_pow_eq_one
  have h := Nat.mul_pos hn hm
  let : NeZero (n*m) := ⟨h.ne'⟩
  obtain ⟨u,p⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (n*m)
  exact ⟨u,isOfFinOrder_iff_pow_eq_one.mpr ⟨n*m,h,p.pow_eq_one⟩,
    root_le p (by rw [pow_mul,ez,one_pow]),
    root_le p (by rw [Nat.mul_comm,pow_mul,ew,one_pow])⟩

theorem mem {x : L} (hx : x ∈ cyclotomicUnion L) :
    ∃ z : L, IsOfFinOrder z ∧ x ∈ ℚ⟮z⟯ := by
  have d : Directed (· ≤ ·) (fun z : {z : L // IsOfFinOrder z} => ℚ⟮z.val⟯) := by
    intro a b
    obtain ⟨u,h,i,j⟩ := common a.property b.property
    exact ⟨⟨u,h⟩,i,j⟩
  have : Nonempty {z : L // IsOfFinOrder z} := ⟨⟨1,isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩⟩⟩
  change x ∈ (cyclotomicUnion L : Set L) at hx
  rw [cyclotomicUnion, IntermediateField.coe_iSup_of_directed d,Set.mem_iUnion] at hx
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,z.property,hz⟩

variable {M : Type*} [AddCommGroup M] [Module L M] {s : Set M}

omit [IsAlgClosed L] in
theorem span_mono {K T : IntermediateField ℚ L} (le : K ≤ T)
    {x : M} (h : x ∈ Submodule.span K s) : x ∈ Submodule.span T s := by
  induction h using Submodule.span_induction with
  | mem _ h => exact Submodule.subset_span h
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ i j => exact Submodule.add_mem _ i j
  | smul c _ _ i => exact Submodule.smul_mem _ (⟨c,le c.property⟩ : T) i

theorem span {x : M} (h : x ∈ Submodule.span (cyclotomicUnion L) s) :
    ∃ z : L, IsOfFinOrder z ∧ x ∈ Submodule.span ℚ⟮z⟯ s := by
  induction h using Submodule.span_induction with
  | mem _ h => exact ⟨1,isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩,Submodule.subset_span h⟩
  | zero => exact ⟨1,isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩,Submodule.zero_mem _⟩
  | add _ _ _ _ i j =>
    obtain ⟨z,hz,e⟩ := i
    obtain ⟨w,hw,f⟩ := j
    obtain ⟨u,h,a,b⟩ := common hz hw
    exact ⟨u,h,Submodule.add_mem _ (span_mono a e) (span_mono b f)⟩
  | smul c _ _ i =>
    obtain ⟨z,hz,e⟩ := i
    obtain ⟨w,hw,f⟩ := mem c.property
    obtain ⟨u,h,a,b⟩ := common hz hw
    exact ⟨u,h,Submodule.smul_mem _ (⟨c,b f⟩ : ℚ⟮u⟯) (span_mono a e)⟩

end cyclotomicUnion
end CatLib
