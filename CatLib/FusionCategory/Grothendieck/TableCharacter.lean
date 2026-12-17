/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:58:41 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Positive Grothendieck characters from simple dimensions -/

@[expose] public section

noncomputable section

namespace CatLib.ModularDimension

open CategoryTheory CatLib
open CategoryTheory.MonoidalCategory

section Pullback

open CategoryTheory.Limits

variable {C E : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* E] [Abelian E] [MonoidalCategory E]
  (F : E ⥤ C) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Pull a ring character through an exact tensor functor. -/
def pullCharacter {R : Type*} [Ring R] (χ : GrothendieckRing C →+* R) : GrothendieckRing E →+* R :=
  GrothendieckRing.lift (fun X => χ (GrothendieckRing.of (F.obj X)))
    (fun e => congrArg χ (GrothendieckRing.of_iso (F.mapIso e)))
    (fun S h => (congrArg χ (GrothendieckRing.of_shortExact (S.map F) (h.map_of_exact F))).trans (map_add ..))
    (fun X Y => by rw [GrothendieckRing.of_iso (Functor.Monoidal.μIso F X Y).symm,
      GrothendieckRing.of_tensor,map_mul])
    (by rw [GrothendieckRing.of_iso (Functor.Monoidal.εIso F).symm,GrothendieckRing.of_unit,map_one])

end Pullback

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A field-valued multiplicative row, nonzero on the unit, extends to a
character of the Grothendieck ring. -/
theorem character_of_table {n : ℕ} {F : Type*} [Field F]
    (e : Fin n ≃ SimpleClass C) (d : Fin n → F)
    (hn : d (e.symm (fusionUnitClass ℂ)) ≠ 0)
    (hm : ∀ i j, d i * d j = ∑ k, (categoryTable ℂ e i j k : F) * d k) :
    ∃ χ : GrothendieckRing C →+* F, ∀ i, χ (GrothendieckRing.of (e i).rep) = d i := by
  let := FusionCategory.ofExisting ℂ C
  let B := (simpleBasis (C := C) ℂ).reindex e.symm
  have basis (i : Fin n) : B i = GrothendieckRing.of (e i).rep := by simp [B]
  let L := B.constr ℤ d
  have on_basis (i : Fin n) : L (B i) = d i := by simp [L]
  have rows (i j : Fin n) : L (B i * B j) = L (B i)*L (B j) := by
    rw [on_basis,on_basis,basis,basis,categoryTable_grothendieck_mul ℂ e i j]
    simp only [← basis,map_sum]
    simp_rw [L.map_smul, on_basis]
    simp only [zsmul_eq_mul,Int.cast_natCast]
    exact (hm i j).symm
  have row_mul (i : Fin n) (b : GrothendieckRing C) : L (B i*b) = L (B i)*L b := by
    conv_lhs => rw [← B.sum_repr b]
    conv_rhs => rw [← B.sum_repr b]
    simp only [Finset.mul_sum, mul_smul_comm,map_sum,map_smul,rows]
  have mult (a b : GrothendieckRing C) : L (a*b) = L a * L b := by
    conv_lhs => rw [← B.sum_repr a]
    conv_rhs => rw [← B.sum_repr a]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,row_mul]
  let v := e.symm (fusionUnitClass ℂ)
  have one : L 1 = 1 := by
    apply mul_right_cancel₀ (b := L (B v)) (by rw [on_basis]; exact hn)
    simpa using (mult 1 (B v)).symm
  let χ : GrothendieckRing C →+* F := { L.toAddMonoidHom with map_one' := one, map_mul' := mult }
  exact ⟨χ,fun i => by change L _ = _; rw [← basis,on_basis]⟩

/-- Extend a positive character on a numbered multiplication table to a ring
map on the original Grothendieck ring. -/
theorem exists_character {n : ℕ} (e : Fin n ≃ SimpleClass C) (d : Fin n → ℝ)
    (hd : (categoryTable ℂ e).DimensionCharacter d) :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ i, χ (GrothendieckRing.of (e i).rep) = d i :=
  character_of_table e d (hd.positive _).ne' hd.map_mul

end CatLib.ModularDimension
