/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:08:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.RadicalCover

/-! # The first two layers at one indecomposable projective -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable [IsAlgClosed k]
local notation "B" => SimpleProjectiveCovers.choose k M
local notation "P" => SimpleProjectiveCovers.obj B
local notation "p" => SimpleProjectiveCovers.π B
local notation "R" => rad k M


variable (i : SimpleClass M)

omit [IsAlgClosed k] in
theorem proj_scalar {n : ℕ} (hn : 1 ≤ n) (a : k) (b : P i ⟶ (R).obj (P i))
    (h : (a • 𝟙 _ + b ≫ inc k (P i)) ≫ proj k n (P i) = 0) : a = 0 := by
  have m := monotone k hn i.rep ((stage_one k i.rep).mpr (IsFiniteSemisimple.of_simple i.rep))
  obtain ⟨u,hu⟩ := factors k (stage k n) m (p i)
  change proj k n (P i) ≫ u = p i at hu
  have e := congrArg (fun z => z ≫ u) h
  change ((_ + _) ≫ _) ≫ u = 0 ≫ u at e
  rw [zero_comp,assoc,hu,Preadditive.add_comp,Linear.smul_comp,id_comp,
    assoc,kills k (IsFiniteSemisimple.of_simple i.rep),comp_zero,add_zero] at e
  exact (smul_eq_zero.mp e).resolve_right (π_ne k i)

def scalarLayer : k ≃ₗ[k] (P i ⟶ (cap k 1).obj (P i)) := by
  apply LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (proj k 1 (P i)))
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro a ha
    exact proj_scalar k i le_rfl a 0 (by rw [zero_comp,add_zero,Linear.smul_comp,id_comp]; exact ha)
  intro x
  obtain ⟨f,rfl⟩ := Projective.factors x (proj k 1 (P i))
  obtain ⟨a,b,rfl⟩ := decompose k f
  refine ⟨a,?_⟩
  have h := (stage_one k _).mp (tau_mem k (stage k 1) (P i))
  rw [Preadditive.add_comp,assoc,kills k h,comp_zero,add_zero,Linear.smul_comp,id_comp]
  rfl

abbrev top (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] (X : M) := (tau k (first M k)).obj.obj X

omit [IsAlgClosed k] in
theorem middle_zero (X : M) :
    inc k ((R).obj X) ≫ inc k X ≫ proj k 2 X = 0 := by
  have h := (quotient_iff k 2 (proj k 2 X)).mp (tau_mem k _ X)
  change ((𝟙 _ ≫ inc k ((R).obj X)) ≫ inc k X) ≫ proj k 2 X = 0 at h
  rwa [id_comp,assoc] at h

/-- The top of the radical inside the two-step truncation. -/
def middle (X : M) : top k ((R).obj X) ⟶ (cap k 2).obj X :=
  Abelian.epiDesc (head k ((R).obj X)) (inc k X ≫ proj k 2 X) (middle_zero k X)

omit [IsAlgClosed k] in
@[reassoc] theorem middle_comp (X : M) :
    head k ((R).obj X) ≫ middle k X = inc k X ≫ proj k 2 X := Abelian.comp_epiDesc ..

/-- Use the identity endomorphism to split off the scalar term. -/
def pairLayer :
    (k × (P i ⟶ top k ((R).obj (P i)))) ≃ₗ[k] (P i ⟶ (cap k 2).obj (P i)) := by
  let l : (k × (P i ⟶ top k ((R).obj (P i)))) →ₗ[k] (P i ⟶ (cap k 2).obj (P i)) := (LinearMap.toSpanSingleton k _ (proj k 2 (P i))).coprod
    (Linear.rightComp k (P i) (middle k (P i)))
  have val (a : k) (b : P i ⟶ (R).obj (P i)) :
      l (a,b ≫ head k ((R).obj (P i))) = (a • 𝟙 _ + b ≫ inc k (P i)) ≫ proj k 2 (P i) := by
    change a • proj k 2 (P i) + (_ ≫ _) ≫ middle k _ = _
    rw [assoc,middle_comp,Preadditive.add_comp,Linear.smul_comp,id_comp,assoc]
  refine LinearEquiv.ofBijective l ?_
  constructor
  · apply (injective_iff_map_eq_zero _).2
    rintro ⟨a,x⟩ hx
    obtain ⟨b,rfl⟩ := Projective.factors x (head k ((R).obj (P i)))
    rw [val] at hx
    obtain rfl := proj_scalar k i (by decide : 1 ≤ 2) a b hx
    rw [zero_smul,zero_add] at hx
    obtain ⟨g,hg⟩ := (proj_kernel k _ _).mp hx
    change g ≫ (𝟙 _ ≫ inc k ((R).obj (P i))) ≫ inc k (P i) = b ≫ inc k (P i) at hg
    rw [id_comp,← assoc,cancel_mono] at hg
    rw [← hg,assoc,show inc k ((R).obj (P i)) ≫ head k _ = 0 from kernel.condition _,comp_zero]
    rfl
  intro x
  obtain ⟨f,rfl⟩ := Projective.factors x (proj k 2 (P i))
  obtain ⟨a,b,rfl⟩ := decompose k f
  exact ⟨_,val a b⟩

end CatLib.Loewy
