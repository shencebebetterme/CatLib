/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:05:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionSection

/-! # Colorings and the double transpositions in the kernel of folding -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open ArtinBraid BraidPadding ColoredBraid Disk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}



def Good (w : Fin 4 → I) : Prop := ∀ k, k ≠ 3 → w k = w 3 →
  ∀ i l, i ≠ 3 → i ≠ k → l ≠ 3 → l ≠ k → w i = w l

theorem good_order (w : Fin 4 → I) :
    ∃ t : GroupOn 4, Good (w ∘ endpointPerm 4 t) := by
  by_cases h : ∃ i, ∀ k, w k = w i → k = i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨t,e⟩ := endpointPerm_surjective 4 (Equiv.swap 3 i)
    refine ⟨t,fun k ne hk => ?_⟩
    apply (ne ((endpointPerm 4 t).injective ?_)).elim
    have s : endpointPerm 4 t 3 = i := by rw [e,Equiv.swap_apply_left]
    change w (endpointPerm 4 t k) = w (endpointPerm 4 t 3) at hk
    rw [s] at hk ⊢
    exact hi _ hk
  push Not at h
  refine ⟨1,?_⟩
  rw [map_one]
  change Good w
  intro k ne hk i l ia ib la lb
  obtain ⟨m,hm,mi⟩ := h i
  by_cases il : i = l
  · rw [il]
  obtain ⟨n,hn,nl⟩ := h l
  have a : m = l ∨ m = k ∨ m = 3 := by omega
  have b : n = i ∨ n = k ∨ n = 3 := by omega
  grind

theorem fold_mul (g h : GroupOn 4) :
    cut (g*h) none = cut g none * cut h none := cut_mul _ _ _

theorem fold_inv (g : GroupOn 4) : cut g⁻¹ none = (cut g none)⁻¹ := cut_inv _ _

theorem double (k : Fin 4) (ne : k ≠ 3) :
    ∃ d : GroupOn 4, endpointPerm 4 d 3 = k ∧ endpointPerm 4 d ^ 2 = 1 ∧ cut d none = 1 := by
  let p := Equiv.swap k (2 : Fin 4)
  have p3 : p 3 = 3 := Equiv.swap_apply_of_ne_of_ne ne.symm (by decide)
  obtain ⟨t,ht⟩ := endpointPerm_surjective 4 p
  let r := generator 4 0 * (generator 4 2)⁻¹
  have er : endpointPerm 4 r 3 = 2 ∧ endpointPerm 4 r ^ 2 = 1 := by
    simp only [r,map_mul,map_inv,endpointPerm,lift_generator]
    refine ⟨rfl,Equiv.ext ?_⟩
    intro i
    rw [pow_two]
    fin_cases i <;> rfl
  have f : cut r none = 1 := by
    unfold r
    rw [fold_mul,fold_inv,cut_gen,cut_gen]
    exact mul_inv_cancel _
  refine ⟨t*r*t⁻¹,?_,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,ht,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      show p⁻¹ 3 = 3 from p.symm_apply_eq.mpr p3.symm,er.1]
    exact Equiv.swap_apply_right _ _
  · rw [map_mul,map_mul,map_inv,conj_pow,er.2,mul_one,mul_inv_cancel]
  rw [fold_mul,fold_mul,fold_inv,f,mul_one,mul_inv_cancel]

theorem double_mem (good : Good w) (d : GroupOn 4)
    (c : w (endpointPerm 4 d 3) = w 3) (sq : endpointPerm 4 d ^ 2 = 1)
    (ne : endpointPerm 4 d 3 ≠ 3) : d ∈ stabilizer w := by
  let p := endpointPerm 4 d
  have inv (i : Fin 4) : p (p i) = i := by
    change p^2 = 1 at sq
    rw [pow_two] at sq
    exact DFunLike.congr_fun sq i
  change w ∘ p = w
  funext i
  change w (p i) = w i
  by_cases a : i = 3
  · subst i; exact c
  by_cases b : i = p 3
  · rw [b,inv]; exact c.symm
  exact good _ ne c _ _ (fun e => b ((inv i).symm.trans (congrArg p e))) (p.injective.ne a) a b

structure Ready (w : Fin 4 → I) (j : Sheet) : Prop where
  base : Base j
  good : j = none → Good w
  stable : ∀ g ∈ stabilizer w, act g j = j

theorem adjust {j : Sheet} (r : Ready w j) {g : GroupOn 4} (h : g ∈ stabilizer w) :
    ∃ d ∈ stabilizer w, endpointPerm 4 d 3 = endpointPerm 4 g 3 ∧
      endpointPerm 4 d ^ 2 = 1 ∧ cut d j = 1 := by
  by_cases t : endpointPerm 4 g 3 = 3
  · exact ⟨1,(stabilizer w).one_mem,by rw [map_one,t]; rfl,by rw [map_one,one_pow],cut_one _⟩
  rcases r.base with e|e
  · subst j
    obtain ⟨d,hd,sq,c⟩ := double _ t
    exact ⟨d,double_mem (r.good rfl) d (by rw [hd]; exact congrFun h 3) sq (hd.trans_ne t),hd,sq,c⟩
  subst j
  exact (t (Option.some.inj (r.stable g h))).elim

theorem cut_color {j : Sheet} (r : Ready w j) {g : GroupOn 4} (h : g ∈ stabilizer w) :
    cut g j ∈ stabilizer (colors w) ∧ (cut g j = 1 → endpointPerm 4 g ^ 2 = 1) := by
  obtain ⟨d,hd,e,sq,c⟩ := adjust r h
  have p : endpointPerm 4 (d⁻¹*g) 3 = 3 := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← e]
    exact Equiv.symm_apply_apply _ _
  have a := perm_cut r.base p
  have t := r.stable d hd
  have u : act d⁻¹ j = j := by
    nth_rw 1 [← t]
    rw [← act_mul,inv_mul_cancel,act_pure (map_one _)]
  rw [cut_mul,r.stable g h,cut_inv,u,c,inv_one,one_mul] at a
  constructor
  · apply add_mem.mp
    change w ∘ endpointPerm 4 (add (cut g j)) = w
    rw [a]
    exact (stabilizer w).mul_mem ((stabilizer w).inv_mem hd) h
  intro k
  rw [k,map_one,map_one,map_mul,map_inv] at a
  rw [← inv_mul_eq_one.mp a.symm,sq]

end CatLib.Frobenius.External.Forget
