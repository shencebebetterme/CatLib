/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:59:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpherePresentation

/-! # The contribution of the last puncture

Prescribe coboundaries on an initial segment of the free generators
and zero on the rest. At the last puncture these cocycles realize the
differences for every prefix of the boundary word. A functional killing
all the resulting values is therefore invariant.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {I B V : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {p ℓ : ℕ} [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}

variable {K : Type} [NormedField K] {e : ℂ →+* K} {r : ℕ}

namespace adicCocycles

theorem agree_pow {z w : adicCocycles e α} {x : B} (h : eval x z = eval x w)
    (n : ℕ) : eval (x^n) z = eval (x^n) w := by
  induction n with
  | zero => rw [pow_zero,eval_one,eval_one]
  | succ n ih => rw [pow_succ,law,law,h,ih]

theorem agree_word {z w : adicCocycles e α} {l : List I} {g : I → B}
    (h : ∀ i ∈ l, eval (g i) z = eval (g i) w) :
    eval (l.map g).prod z = eval (l.map g).prod w := by
  induction l with
  | nil => rw [List.map_nil,List.prod_nil,eval_one,eval_one]
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,law,law,h a List.mem_cons_self,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi)]

end adicCocycles

namespace SpherePresentation

variable (S : SpherePresentation I B p)

def residues (e : ℂ →+* K) (α : Representation ℂ B V) (r : ℕ) : Submodule ℂ V where
  carrier := {v | ∃ z : adicCocycles e α, (∀ i, eval (S.gen i ^ r) z = 0) ∧ eval S.last z = v}
  zero_mem' := ⟨0,fun _ => map_zero _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨z,h,rfl⟩ ⟨w,k,rfl⟩
    exact ⟨z+w,fun i => by rw [map_add,h,k,add_zero],map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨z,h,rfl⟩
    exact ⟨a • z,fun i => by rw [map_smul,h,smul_zero],map_smul _ _ _⟩

variable [Finite I] [T2Space B] [FiniteDimensional ℂ V]
  (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom α)
  (h : ∀ i, α (S.gen i ^ r) = 1)

include hp c h in
theorem prefix_residue (l k : List I) (e : S.word = l ++ k) (v : V) :
    α (l.map S.gen).prod v - v ∈ S.residues κ.toRingHom α r := by
  classical
  have dis : List.Disjoint l k := by
    have n : (l ++ k).Nodup := e ▸ S.distinct
    exact fun a u v => (List.nodup_append.mp n).2.2 a u a v rfl
  let d := delta c v
  obtain ⟨z,hz⟩ := S.assign hp c (fun i => if i ∈ l then eval (S.gen i) d else 0)
  have u (i) (hi : i ∈ l) : eval (S.gen i) z = eval (S.gen i) d := by rw [hz,ite_eq_left hi]
  have t (i) (hi : i ∉ l) : eval (S.gen i) z = eval (S.gen i) (0 : adicCocycles κ.toRingHom α) := by
    rw [hz,ite_eq_right hi,map_zero]
  refine ⟨z,fun i => ?_,?_⟩
  · by_cases hi : i ∈ l
    · rw [agree_pow (u i hi),show d = delta c v from rfl,eval_delta,h,End.one_apply,sub_self]
    rw [agree_pow (t i hi),map_zero]
  have w := agree_word (l := k) (fun i hi => t i (fun b => dis b hi))
  rw [last,e,List.map_append,List.prod_append,law,agree_word u,w,map_zero,map_zero,zero_add]
  rfl

include hp c h in
theorem invariant_of_annihilates {L : Dual ℂ V}
    (kill : ∀ y ∈ S.residues κ.toRingHom α r, L y = 0) (i : I) (v : V) :
    L (α (S.gen i) v) = L v := by
  have pref (l k : List I) (e : S.word = l ++ k) (w : V) : L (α (l.map S.gen).prod w) = L w :=
    sub_eq_zero.mp ((map_sub L _ _).symm.trans (kill _ (S.prefix_residue hp c h l k e w)))
  obtain ⟨l,k,b⟩ := List.append_of_mem (S.all i)
  have e : S.word = (l ++ [i]) ++ k := by rw [b,List.append_assoc,List.singleton_append]
  have a := pref _ _ e v
  rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,map_mul,
    End.mul_apply,pref _ _ b] at a
  exact a

end SpherePresentation

end CatLib.Frobenius.External.Companion
