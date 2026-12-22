/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:44:17 +08:00
-/
module

public import CatLib.GroupTheory.PrimeProduct.Coordinates

/-! # Dilation and translation in the affine coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
variable {p q : ℕ} [hq : Fact q.Prime] {G : Type} [Group G]
variable (D : Frame p q G)

theorem dilates (f : MulAut G) {i : ZMod q} (e : f (D.r 1) = D.r i) (j : ZMod q) :
    f (D.r j) = D.r (i*j) := by
  calc
    _ = f (D.r 1 ^ j.val) := by rw [D.pow,one_mul,ZMod.natCast_zmod_val]
    _ = _ := by rw [map_pow,e,D.pow,ZMod.natCast_zmod_val]

theorem exists_scalar (x : G) :
    ∃ u : (ZMod q)ˣ, ∀ j, x * D.r j * x⁻¹ = D.r (u.val*j) := by
  obtain ⟨i,e⟩ := D.casesR (D.nr.conj_mem _ (D.mem 1) x)
  have ne : i ≠ 0 := by
    intro hi
    rw [hi,D.zero] at e
    have h := (MulAut.conj x).injective (show MulAut.conj x (D.r 1) = MulAut.conj x (D.r 0) by
      rw [D.zero,map_one]; exact e)
    exact one_ne_zero (D.inj h)
  exact ⟨Units.mk0 i ne,D.dilates (MulAut.conj x) e⟩

def scale : G →* (ZMod q)ˣ :=
  MonoidHom.mk' (fun x => (D.exists_scalar x).choose) (by
    intro a b
    apply Units.ext
    apply D.inj
    have e := (D.exists_scalar (a*b)).choose_spec 1
    rw [mul_one] at e
    rw [← e,show a*b*D.r 1*(a*b)⁻¹ = a*(b*D.r 1*b⁻¹)*a⁻¹ by group,
      (D.exists_scalar b).choose_spec,mul_one,(D.exists_scalar a).choose_spec]
    rfl)

theorem conj (x : G) (j : ZMod q) : x * D.r j * x⁻¹ = D.r ((D.scale x).val*j) :=
  (D.exists_scalar x).choose_spec j

@[simp] theorem scale_r (i : ZMod q) : D.scale (D.r i) = 1 := by
  apply Units.ext
  apply D.inj
  have h := D.conj (D.r i) 1
  rw [mul_one,← D.add,add_comm,D.add,mul_inv_cancel_right] at h
  exact h.symm

theorem factor_mul (i : ZMod q) (x : D.K) (j : ZMod q) (y : D.K) :
    D.r i * x * (D.r j * y) = D.r (i + (D.scale x).val*j) * (↑(x*y) : G) := by
  rw [D.add,← D.conj,Subgroup.coe_mul]
  group

theorem parts (a b : G) :
    D.shift (a*b) = D.shift a + (D.scale a).val*D.shift b ∧
    D.tail (a*b) = D.tail a * D.tail b := by
  obtain ⟨⟨i,x⟩,rfl⟩ := D.coord.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := D.coord.surjective b
  change D.shift (D.r i * x * (D.r j * y)) = D.shift (D.r i * x) +
    (D.scale (D.r i * x)).val * D.shift (D.r j * y) ∧
    D.tail (D.r i * x * (D.r j * y)) = D.tail (D.r i * x) * D.tail (D.r j * y)
  rw [D.factor_mul,(D.read i x).1,(D.read j y).1,(D.read i x).2,(D.read j y).2,
    map_mul,D.scale_r,one_mul]
  exact D.read _ _

@[simp] theorem shift_r (i : ZMod q) : D.shift (D.r i) = i := by
  simpa using (D.read i 1).1

@[simp] theorem shift_tail (u : D.K) : D.shift u = 0 := by
  simpa using (D.read 0 u).1

end CatLib.PrimeProduct.Frame