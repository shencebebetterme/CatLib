/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:42:48 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Evaluation

/-! # Orthogonality and completeness of the internal character table -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)

local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
variable (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)
variable (r : Conjugacy k I)
local notation "o" => fusionUnitClass (C := C) k

theorem cross (s : Conjugacy k I) (h : r ≠ s) :
    inclusion k r ≫ retraction k p n s = 0 := by
  let := fusion_of_dimension_ne_zero k _ n
  have z := simpleClass_hom_finrank k r.val s.val
  rw [ite_eq_right (show r.val ≠ s.val from fun e => h (Subtype.ext e))] at z
  let := Module.finrank_zero_iff.mp z
  exact Subsingleton.elim _ _

theorem block_action (s : Conjugacy k I) :
    inclusion k r ≫ (block k p n s).asHom = if r = s then inclusion k r else 0 := by
  change inclusion k r ≫ retraction k p n s ≫ inclusion k s = _
  rw [← assoc]
  split_ifs with h
  · subst s
    rw [split,id_comp]
  · rw [cross k p n r s h,zero_comp]

theorem component_mul (s : Conjugacy k I) :
    component k a p n s * component k a p n r =
      if r = s then component k a p n r else 0 := by
  apply (equivalence k a p).injective
  rw [map_mul,component,component,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  split_ifs with h
  · subst s
    rw [AlgEquiv.apply_symm_apply]
    apply End.ext
    change (retraction k p n r ≫ inclusion k r) ≫ (block k p n r).asHom = _
    rw [assoc,block_action,ite_eq_left rfl]
    rfl
  · rw [map_zero]
    apply End.ext
    change (retraction k p n r ≫ inclusion k r) ≫ (block k p n s).asHom = _
    rw [assoc,block_action,ite_eq_right h,comp_zero]
    rfl

include p n in
theorem finite : Finite (Conjugacy k I) := by
  let := fusion_of_dimension_ne_zero k _ n
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  infer_instance

variable [IsMulCommutative (k ⊗[ℤ] GrothendieckRing C)]
section Total
variable [Fintype (Conjugacy k I)]

theorem complete : ∑ s : Conjugacy k I, component k a p n s = 1 := by
  let := fusion_of_dimension_ne_zero k _ n
  apply (equivalence k a p).injective
  simp only [map_sum,component,AlgEquiv.apply_symm_apply,map_one]
  apply End.ext
  apply Semisimple.map_ext_simple (𝟭 (Center C)) (IsMultifusionCategory.semisimple (k := k) (U))
  intro i f
  by_cases h : f = 0
  · simp [h]
  let s : Conjugacy k I := ⟨i,f,h⟩
  obtain ⟨c,e⟩ := multiple k a p n s f
  change f ≫ End.linearEquiv («R» := k) (∑ t : Conjugacy k I, block k p n t) = f ≫ 𝟙 _
  rw [← e,Linear.smul_comp,map_sum,Preadditive.comp_sum,comp_id]
  simp only [show ∀ t, End.linearEquiv («R» := k) (block k p n t) = (block k p n t).asHom from fun _ => rfl,
    block_action,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable [Fintype (SimpleClass C)]

theorem decompose (x : R) :
    x = ∑ s : Conjugacy k I, evaluation k a p n s x • component k a p n s := by
  simp_rw [← evaluate_mul]
  rw [← Finset.mul_sum,complete,mul_one]

/-- Equation (6.13). -/
theorem character_formula (i : SimpleClass C) :
    internalCharacter k a p i.rep =
      ∑ s : Conjugacy k I, entry k a p n s i • indicator k a p n s := by
  have e := congrArg (functions k a p) (decompose k a p n ((B) i))
  simpa only [functions_basis,map_sum,map_smul,evaluate_basis,indicator] using e

/-- First orthogonality relation (6.11). -/
theorem row_relation (i j : SimpleClass C) :
    ∑ s : Conjugacy k I, size k p s / (G) * entry k a p n s i * entry k a p n s ((D) j) =
      if i = j then 1 else 0 := by
  have e := congrArg (fun x => (B).repr x j) (decompose k a p n ((B) i))
  simp only [map_sum,map_smul,Module.Basis.repr_self,Finsupp.single_apply,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,evaluate_basis,coeff_eq] at e
  rw [e]
  exact Finset.sum_congr rfl fun s _ => by ring
end Total

variable [Fintype (SimpleClass C)]

theorem evaluate_component (s : Conjugacy k I) :
    evaluation k a p n r (component k a p n s) = if r = s then 1 else 0 := by
  apply smul_left_injective k (component_ne k a p n r)
  change evaluation k a p n r _ • _ = _ • _
  rw [← evaluate_mul,component_mul]
  split <;> simp

/-- Second orthogonality relation (6.12). -/
theorem column_relation (s : Conjugacy k I) :
    ∑ i : SimpleClass C, size k p r / (G) * entry k a p n r i * entry k a p n s ((D) i) =
      if r = s then 1 else 0 := by
  let e : SimpleClass C ≃ SimpleClass C := ⟨(D),(D),dual_dual k,dual_dual k⟩
  rw [← e.sum_comp]
  have t := evaluate_component k a p n s r
  rw [← (B).sum_repr (component k a p n r),map_sum] at t
  have delta : (if r = s then (1 : k) else 0) = if s = r then 1 else 0 := by
    split_ifs <;> first | rfl | grind
  rw [delta,← t]
  apply Finset.sum_congr rfl
  intro i _
  change _ * entry k a p n r ((D) i) * entry k a p n s ((D) ((D) i)) = _
  rw [dual_dual,map_smul,smul_eq_mul,evaluate_basis,coeff_eq]

variable [Fintype (Conjugacy k I)]

/-- Simultaneous evaluation on all the class projections. -/
def columns : (R) ≃ₐ[k] (Conjugacy k I → k) := by
  refine AlgEquiv.ofBijective (AlgHom.pi (fun s => evaluation k a p n s)) ⟨?_,?_⟩
  · intro x y h
    rw [decompose k a p n x,decompose k a p n y]
    exact Finset.sum_congr rfl fun s _ =>
      congrArg (fun c : k => c • component k a p n s) (congrFun h s)
  · intro v
    refine ⟨∑ s, v s • component k a p n s,funext fun t => ?_⟩
    change evaluation k a p n t _ = v t
    simp only [map_sum,map_smul,evaluate_component,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]

include a p n in
theorem count : Fintype.card (SimpleClass C) = Fintype.card (Conjugacy k I) := by
  rw [← Module.finrank_eq_card_basis (B),(columns k a p n).toLinearEquiv.finrank_eq,
    Module.finrank_pi]

end CatLib.FusionCenter.CharacterTable
