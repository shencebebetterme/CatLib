/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:46:08 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.AffineOrbits
public import CatLib.LieTheory.RootSystem.InversionLength

/-! # Weyl opposition on the open alcove

The longest element has determinant `(-1)^|Φ⁺|` and sends every
positive root to a negative one. Thus `-w₀⁻¹` preserves the open alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.Affine
open RootPairing WeylWord
open scoped Classical

variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : RootPairing ι ℝ M V)

/-- Forget the permutation of roots, retaining the action on coweights. -/
def linearPart : P.flip.weylGroup →* Weyl P :=
  ((RootPairing.Equiv.weightHom P.flip).domRestrict P.flip.weylGroup).codRestrict _
    fun w => by
      change _ ∈ Subgroup.closure (Set.range P.flip.reflection)
      rw [← P.flip.range_weylGroup_weightHom]
      exact ⟨w,rfl⟩

variable [FiniteDimensional ℝ V] (b : P.Base)

theorem sign_word (l : List b.flip.support) :
    sign P (linearPart P (eval b.flip l)) = (-1) ^ l.length := by
  induction l with
  | nil => rw [eval_nil, map_one, map_one]; simp
  | cons j l ih =>
    rw [eval_cons, map_mul, map_mul, ih, List.length_cons, pow_succ', ← sign_reflection P j]
    congr 2
    apply Subtype.ext
    ext x
    change weylGroup.ofIdx P.flip j • x = P.flip.reflection j x
    rw [weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]

variable [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    [P.IsRootSystem] [P.flip.IsReduced]

/-- Existence of an opposition element, with its exact determinant. -/
theorem opposition :
    ∃ w : Weyl P, sign P w = (-1) ^ {i | b.IsPos i}.ncard ∧
      ∀ x ∈ P.fundamentalAlcove b, -(w⁻¹).val x ∈ P.fundamentalAlcove b := by
  let := Fintype.ofFinite ι
  obtain ⟨w,_,hlen,_⟩ := longest b.flip
  refine ⟨linearPart P w, ?_, ?_⟩
  · obtain ⟨l,hw,h⟩ := shortest b.flip w
    have he := sign_word P b l
    rw [hw,h,hlen] at he
    simpa only [Base.isPos_flip_iff] using he
  have eq : {i | b.flip.IsPos i ∧ ¬ b.flip.IsPos (P.flip.weylGroupToPerm w i)} =
      {i | b.flip.IsPos i} := Set.eq_of_subset_of_ncard_le (fun _ h => h.1) hlen.ge
  intro x hx
  rw [mem_fundamentalAlcove_iff_forall_isPos] at hx ⊢
  intro i hi
  let j := P.flip.weylGroupToPerm w i
  have hn : ¬ b.flip.IsPos j :=
    (show b.flip.IsPos i ∧ ¬ b.flip.IsPos j from
      (Set.ext_iff.mp eq _).mpr ((Base.isPos_flip_iff P b _).mpr hi)).2
  have hp : b.flip.IsPos (P.flip.reflectionPerm j j) := by
    rw [(rho_sign b.flip _).1, neg_coroot, neg_pos]
    exact (rho_sign b.flip j).2.mp hn
  have hu := hx _ ((Base.isPos_flip_iff P b _).mp hp)
  have h : P.flip.coroot' (P.flip.reflectionPerm j j) x =
      P.root' i (-((linearPart P w)⁻¹).val x) := by
    rw [neg_coroot, map_neg]
    have hh := back_coroot w⁻¹ i x
    rw [inv_inv] at hh
    exact congrArg Neg.neg hh
  rw [← h]
  exact hu

end CatLib.LieTheory.Affine
