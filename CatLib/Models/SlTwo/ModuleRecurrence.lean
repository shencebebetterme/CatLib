/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:36:35 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleGraphs
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The fundamental action determines all SU(2) action matrices

The truncated Clebsch–Gordan rule with the fundamental line gives
the Chebyshev recurrence for the action on a semisimple module category.
Thus an isomorphism between the spin-half fusion graphs also matches
the diagonal multiplicities of the internal ends.
-/

@[expose] public section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped Classical MonoidalLeftAction
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} (hk : 1 ≤ k)
    {M N : Type*} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction (SU2 k) M]
    [LinearModuleCategory (SU2 k) M ℂ] [Fintype (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)

local notation "A" => moduleActionMatrix (M:=M) ℂ
local notation "X" => line k (Fin.mk 1 (Nat.lt_succ_of_le hk))

include ss in
theorem module_recurrence {a b c : Weight k} (l : a.val+1=b.val) (r : b.val+1=c.val) :
    A (line k b) * A (X) = A (line k a) + A (line k c) := by
  let := SimpleClass.fintype ℂ (SU2 k)
  rw [← moduleActionMatrix_tensor ℂ ss,moduleActionMatrix_expand,← Equiv.sum_comp (labels k)]
  have e (i : Weight k) : (Module.finrank ℂ ((labels k i).rep ⟶ line k b ⊗ (X)) : ℤ) •
      A (labels k i).rep =
      (if i=a then A (line k a) else 0) + (if i=c then A (line k c) else 0) := by
    let u : (labels k i).rep ≅ line k i := SimpleClass.repOfIso _
    have t : A (labels k i).rep = A (line k i) := by
      ext s z
      exact congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl s.rep)
        ((actionRight (SU2 k) z.rep).mapIso u)).finrank_eq
    rw [(Linear.homCongr ℂ u (Iso.refl _)).finrank_eq,multiplicity,fusion_one_right hk,t]
    by_cases eq : i=a
    · subst i
      simp [l,show a ≠ c by intro e; have := congrArg Fin.val e; omega]
    by_cases eq' : i=c
    · subst i
      simp [r,eq]
    have n : ¬ (i.val+1=b.val ∨ b.val+1=i.val) := by
      rintro (v|v)
      · exact eq (Fin.ext (by omega))
      · exact eq' (Fin.ext (by omega))
    rw [ite_eq_right n,ite_eq_right eq,ite_eq_right eq']
    simp
  simp_rw [e]
  simp [Finset.sum_add_distrib]

variable [Category* N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction (SU2 k) N]
    [LinearModuleCategory (SU2 k) N ℂ] [Fintype (SimpleClass N)]
    (tt : ∀ n : N, IsFiniteSemisimple n)

local notation "B" => moduleActionMatrix (M:=N) ℂ

include ss tt in
theorem module_action_of_spinHalf (e : SimpleClass M ≃ SimpleClass N)
    (matchX : ∀ s t, B (X) (e t) (e s) = A (X) t s) (i : Weight k) :
    ∀ s t, B (line k i) (e t) (e s) = A (line k i) t s := by
  let R := Matrix.reindexRingEquiv ℤ e.symm
  have x : R (B (X)) = A (X) := Matrix.ext fun t s => matchX s t
  have all : R (B (line k i)) = A (line k i) := by
    induction i using (measure fun j : Weight k => j.val).wf.induction with
    | h i ih =>
      by_cases z : i.val=0
      · rw [show i=0 from Fin.ext z]
        change R (B (𝟙_ (SU2 k))) = A (𝟙_ (SU2 k))
        rw [moduleActionMatrix_unit,moduleActionMatrix_unit,map_one]
      by_cases u : i.val=1
      · rw [show i = (⟨1,Nat.lt_succ_of_le hk⟩ : Weight k) from Fin.ext u]
        exact x
      let a : Weight k := ⟨i.val-2,by omega⟩
      let b : Weight k := ⟨i.val-1,by omega⟩
      have l : a.val+1=b.val := by dsimp [a,b];omega
      have r : b.val+1=i.val := by dsimp [b];omega
      have fa := ih a (show a.val < i.val by omega)
      have fb := ih b (show b.val < i.val by omega)
      have v := congrArg R (module_recurrence hk tt l r)
      rw [map_mul,map_add,fa,fb,x,module_recurrence hk ss l r] at v
      exact add_left_cancel v.symm
  exact fun s t => congrFun (congrFun all t) s

end CatLib.SlTwo.SU2
