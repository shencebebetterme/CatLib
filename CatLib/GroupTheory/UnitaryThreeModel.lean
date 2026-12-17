/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:29:37 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryThreeRoots
public import CatLib.GroupTheory.UnitaryBasisMatrix
public import CatLib.GroupTheory.UnitaryForm

/-! # The isotropic model of SU₃

The anti-diagonal Hermitian form makes the two unipotent groups
triangular. Transport to an orthonormal basis embeds its determinant-one
isometries into the standard special unitary group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Three

open Matrix Subgroup
open scoped Matrix MatrixGroups

variable {F : Type*} [Field F] [StarRing F]

def form (F : Type*) [Field F] : Matrix (Fin 3) (Fin 3) F := !![0,0,1;0,1,0;1,0,0]

theorem hermitian : (form F)ᴴ = form F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form]

theorem form_unit (F : Type*) [Field F] : IsUnit (form F) := by
  have h : form F * form F = 1 := by simp [form,one_fin_three]
  exact ⟨⟨_,_,h,h⟩,rfl⟩

def model (F : Type*) [Field F] [StarRing F] : Subgroup SL(3,F) where
  carrier := {g | g.valᴴ * form F * g.val = form F}
  one_mem' := by simp
  mul_mem' := by
    intro a b h k
    change a.valᴴ * form F * a.val = form F at h
    change b.valᴴ * form F * b.val = form F at k
    change (a*b).valᴴ * form F * (a*b).val = form F
    rw [SpecialLinearGroup.coe_mul,conjTranspose_mul]
    calc
      _ = b.valᴴ * (a.valᴴ * form F * a.val) * b.val := by simp only [mul_assoc]
      _ = form F := by rw [h,k]
  inv_mem' := by
    intro a h
    change a.valᴴ * form F * a.val = form F at h
    change a⁻¹.valᴴ * form F * a⁻¹.val = form F
    calc
      _ = a⁻¹.valᴴ * (a.valᴴ * form F * a.val) * a⁻¹.val := by rw [h]
      _ = (a.val * a⁻¹.val)ᴴ * form F * (a.val * a⁻¹.val) := by
        rw [conjTranspose_mul]; simp only [mul_assoc]
      _ = form F := by rw [← SpecialLinearGroup.coe_mul,mul_inv_cancel,
        SpecialLinearGroup.coe_one,conjTranspose_one,one_mul,mul_one]

theorem swap_mem : swap F ∈ model F := by
  change (swap F).valᴴ * form F * (swap F).val = form F
  have h : (swap F).valᴴ = (swap F).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap]
  rw [h]
  simp [swap,form]

theorem unipotent_le : unipotent F ≤ model F := by
  rintro _ ⟨x,y,h,rfl⟩
  change (upper x y).valᴴ * form F * (upper x y).val = form F
  have ht : (upper x y).valᴴ = !![1,0,0; -x,1,0; star y,star x,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  rw [ht]
  simp [upper,form]
  unfold Root at h
  linear_combination h

theorem exists_embedding [Finite F] {Q : ℕ} (hq : 2 ≤ Q)
    (card : Nat.card F = Q^2) (frob : ∀ x : F, star x = x^Q) :
    ∃ f : model F →* specialUnitaryGroup (Fin 3) F, Function.Injective f := by
  obtain ⟨P,hp,eq⟩ := exists_gram hq card frob (form F) hermitian (form_unit F)
  let ρ := SpecialLinearGroup.coeMonoidHom.comp (model F).subtype
  refine exists_special (Equiv.refl _) ρ ?_ (fun g => g.val.property) P hp ?_
  · exact fun _ _ h => Subtype.ext (Subtype.ext h)
  · intro g
    rw [eq]
    exact g.property

end CatLib.Unitary.Three
