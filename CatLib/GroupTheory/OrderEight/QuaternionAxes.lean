/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:24:03 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.Presentation
public import CatLib.GroupTheory.OuterCohomology

/-! # Outer automorphisms of Q₈ permute the three axes -/

@[expose] public section
noncomputable section
namespace CatLib.QuaternionEight
open QuaternionGroup
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "Q" => QuaternionGroup 2
local notation "z" => (a 2 : QuaternionGroup 2)
local notation "P" => Equiv.Perm (Fin 3)

def axis (i : Fin 3) : Q :=
  if i=0 then a 1 else if i=1 then xa 0 else xa 1

def label : Q → Fin 3
  | a _ => 0
  | xa j => if j+j=0 then 1 else 2

@[simp] theorem label_axis (i) : label (axis i) = i := by fin_cases i <;> decide

theorem axis_sq (i) : axis i * axis i ≠ 1 := by fin_cases i <;> decide

theorem label_inv (g) : label g⁻¹ = label g := by
  cases g with
  | a i | xa i => fin_cases i <;> decide

theorem axis_label (g) (h : g*g ≠ (1 : Q)) :
    axis (label g) = g ∨ axis (label g) = g⁻¹ := by
  revert h
  cases g with
  | a i | xa i => fin_cases i <;> decide

def permute (f : MulAut (Q)) (i : Fin 3) := label (f (axis i))

theorem comp (f t : MulAut (Q)) (i) :
    permute (f*t) i = permute f (permute t i) := by
  have n : t (axis i) * t (axis i) ≠ 1 := by
    rw [← map_mul,ne_eq,map_eq_one_iff _ t.injective]
    exact axis_sq _
  change label (f (t (axis i))) = label (f (axis (label (t (axis i)))))
  rcases axis_label _ n with e|e
  · rw [e]
  · rw [e,map_inv,label_inv]

def action : MulAut (Q) →* (P) :=
  MonoidHom.mk' (fun f => ⟨permute f,permute f⁻¹,
    fun i => by rw [← comp,inv_mul_cancel]; exact label_axis i,
    fun i => by rw [← comp,mul_inv_cancel]; exact label_axis i⟩)
    (fun f t => Equiv.ext (comp f t))

theorem generators (p q : MulAut (Q)) (h : p (a 1)=q (a 1)) (t : p (xa 0)=q (xa 0)) :
    p=q := by
  have e (i : ZMod (2*2)) : p (a i) = q (a i) := by
    simpa only [← map_pow,a_one_pow,ZMod.natCast_zmod_val] using congrArg (· ^ i.val) h
  apply MulEquiv.ext
  rintro (i|i)
  · exact e i
  · simpa using (show p (xa 0*a i) = q (xa 0*a i) by rw [map_mul,map_mul,t,e])

theorem ker_action : action.ker = (MulAut.conj (G := Q)).range := by
  ext f
  constructor
  · intro h
    have t (i : Fin 3) : axis i = f (axis i) ∨ axis i = (f (axis i))⁻¹ := by
      have e : label (f (axis i)) = i := DFunLike.congr_fun (MonoidHom.mem_ker.mp h) i
      have d := axis_label (f (axis i)) (by rw [← map_mul,ne_eq,map_eq_one_iff _ f.injective]; exact axis_sq _)
      rwa [e] at d
    have u : f (a 1) = a 1 ∨ f (a 1) = (a 1)⁻¹ :=
      (t 0).imp Eq.symm (fun e => (inv_inv _).symm.trans (congrArg Inv.inv e.symm))
    have v : f (xa 0) = xa 0 ∨ f (xa 0) = (xa 0)⁻¹ :=
      (t 1).imp Eq.symm (fun e => (inv_inv _).symm.trans (congrArg Inv.inv e.symm))
    rcases u with u|u <;> rcases v with v|v
    · exact ⟨1,generators _ _ (by rw [u]; decide) (by rw [v]; decide)⟩
    · exact ⟨a 1,generators _ _ (by rw [u]; decide) (by rw [v]; decide)⟩
    · exact ⟨xa 0,generators _ _ (by rw [u]; decide) (by rw [v]; decide)⟩
    · exact ⟨xa 1,generators _ _ (by rw [u]; decide) (by rw [v]; decide)⟩
  · rintro ⟨g,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro i
    change label (g * axis i * g⁻¹) = i
    cases g with
    | a j | xa j => fin_cases i <;> fin_cases j <;> decide

end CatLib.QuaternionEight