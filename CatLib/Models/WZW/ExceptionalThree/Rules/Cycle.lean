/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:19:37 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Rules.Frame

/-! # Left and right translations by the order-three invertible -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree.Rules
open CategoryTheory MonoidalCategory Limits FusionCenter GrothendieckRing Finset
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]

theorem left (g i : SimpleClass V) (h : d g = 1) :
    ∃ l, q g * q i = q l ∧ d l = d i := by
  let inv := tensorInvertible_of_fusionFPDim_sq ℂ g (by change d g ^ 2 = 1; rw [h,one_pow])
  let := inv.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ i.rep) := simple_obj (tensorLeft g.rep) i.rep
  refine ⟨SimpleClass.of (g.rep ⊗ i.rep),?_,?_⟩
  · exact (of_tensor _ _).symm.trans (of_iso (SimpleClass.repOfIso _).symm)
  · refine (fusionFPDim_iso ℂ (SimpleClass.repOfIso _)).trans ?_
    rw [fusionFPDim_tensor,show fusionFPDim ℂ g.rep = 1 from h,one_mul]

theorem right (g i : SimpleClass V) (h : d g = 1) :
    ∃ l, q i * q g = q l ∧ d l = d i := by
  let inv := tensorInvertible_of_fusionFPDim_sq ℂ g (by change d g ^ 2 = 1; rw [h,one_pow])
  let := inv.isEquivalence_tensorRight
  let : Simple (i.rep ⊗ g.rep) := simple_obj (tensorRight g.rep) i.rep
  refine ⟨SimpleClass.of (i.rep ⊗ g.rep),?_,?_⟩
  · exact (of_tensor _ _).symm.trans (of_iso (SimpleClass.repOfIso _).symm)
  · refine (fusionFPDim_iso ℂ (SimpleClass.repOfIso _)).trans ?_
    rw [fusionFPDim_tensor,show fusionFPDim ℂ g.rep = 1 from h,mul_one]

theorem inverse (g : SimpleClass V) (h : d g = 1) :
    IsUnit (q g) ∧ q (fusionDualClass ℂ g) * q g = 1 := by
  let inv := tensorInvertible_of_fusionFPDim_sq ℂ g (by change d g ^ 2 = 1; rw [h,one_pow])
  obtain ⟨_,_⟩ := inv.pairing_isIso (g.repᘁ : V)
  let := simple_rightDual ℂ g.rep
  have e : q (fusionDualClass ℂ g) = of (g.repᘁ : V) := of_iso (SimpleClass.repOfIso _)
  have a : of (g.repᘁ : V) * q g = 1 :=
    (of_tensor _ _).symm.trans ((of_iso (asIso (ε_ g.rep (g.repᘁ : V)))).trans of_unit)
  have b : q g * of (g.repᘁ : V) = 1 :=
    (of_tensor _ _).symm.trans ((of_iso (asIso (η_ g.rep (g.repᘁ : V))).symm).trans of_unit)
  exact ⟨⟨⟨_,_,b,a⟩,rfl⟩,by rw [e,a]⟩

variable [Fintype (SimpleClass V)]

structure Cycle (F : Frame V) where
  g : SimpleClass V
  h : SimpleClass V
  gu : g ≠ u V
  hu : h ≠ u V
  gh : g ≠ h
  eq : F.E = {u V,g,h}

theorem Frame.cycle (F : Frame V) : Nonempty (Cycle F) := by
  obtain ⟨g,h,ne,e⟩ := card_eq_two.mp
    (show (F.E.erase (u V)).card = 2 by rw [card_erase_of_mem F.unit,F.rank])
  have a : u V ∉ ({g,h} : Finset _) := by rw [← e]; exact notMem_erase _ _
  simp at a
  exact ⟨⟨g,h,Ne.symm a.1,Ne.symm a.2,ne,by rw [← e,insert_erase F.unit]⟩⟩

namespace Cycle
variable {F : Frame V} (C : Cycle F)

theorem dg : d C.g = 1 := F.dim _ (by simp [C.eq])
theorem dh : d C.h = 1 := F.dim _ (by simp [C.eq])
theorem ng : q C.g ≠ 1 := fun e => C.gu (class_inj (e.trans qu.symm))
theorem nh : q C.h ≠ 1 := fun e => C.hu (class_inj (e.trans qu.symm))
theorem ne : q C.g ≠ q C.h := fun e => C.gh (class_inj e)

omit [Fintype (SimpleClass V)] in
theorem cancel {i j : SimpleClass V} (hi : d i = 1) (hj : d j = 1)
    (ni : q i ≠ 1) (nj : q j ≠ 1) :
    q i * q j ≠ q i ∧ q i * q j ≠ q j :=
  ⟨fun e => nj ((inverse i hi).1.mul_right_inj.mp (e.trans (mul_one _).symm)),
   fun e => ni ((inverse j hj).1.mul_left_inj.mp (e.trans (one_mul _).symm))⟩

theorem product : q C.g * q C.h = 1 := by
  obtain ⟨l,a,b⟩ := left C.g C.h C.dg
  have t := (F.dimensions l).1 (b.trans C.dh)
  rw [C.eq] at t
  have z := cancel C.dg C.dh C.ng C.nh
  simp only [mem_insert,mem_singleton] at t
  rcases t with e|e|e
  · rw [a,e,qu]
  · exact (z.1 (a.trans (congrArg q e))).elim
  · exact (z.2 (a.trans (congrArg q e))).elim

theorem square : q C.g * q C.g = q C.h := by
  obtain ⟨l,a,b⟩ := left C.g C.g C.dg
  have t := (F.dimensions l).1 (b.trans C.dg)
  rw [C.eq] at t
  simp only [mem_insert,mem_singleton] at t
  rcases t with e|e|e
  · exact (C.ne ((inverse C.g C.dg).1.mul_right_inj.mp
      (by rw [a,e,qu,C.product]))).elim
  · exact ((cancel C.dg C.dg C.ng C.ng).1 (a.trans (congrArg q e))).elim
  · rw [a,e]

theorem not_self : fusionDualClass ℂ C.g ≠ C.g := by
  intro e
  have h := (inverse C.g C.dg).2
  rw [e,C.square] at h
  exact C.nh h

theorem fix (i : SimpleClass V) (t : i = F.x ∨ i = F.m) :
    q C.g * q i = q i ∧ q i * q C.g = q i := by
  have uniq (l) (e : d l = d i) : l = i := by
    rcases t with rfl|rfl
    · exact (F.dimensions _).2.1 (e.trans F.dx)
    · exact (F.dimensions _).2.2.1 (e.trans F.dm)
  obtain ⟨a,ha,da⟩ := left C.g i C.dg
  obtain ⟨b,hb,db⟩ := right C.g i C.dg
  exact ⟨ha.trans (congrArg q (uniq _ da)),hb.trans (congrArg q (uniq _ db))⟩

end Cycle

end CatLib.WZW.ExceptionalThree.Rules
