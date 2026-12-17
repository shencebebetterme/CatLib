/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:55:07 +08:00
-/
module

public import CatLib.Modular.HopfLinkCharacters
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Coprime dimensions and algebraic integrality of the normalized Hopf link

The two Hopf-link characters give integrality after division by either
simple dimension. Bézout gives division by their product (EGNO 9.15.1).
Neither this step nor the character construction needs nondegeneracy.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter

/-- Coprime integer denominators can be combined for algebraic integers. -/
theorem isIntegral_div_mul_of_coprime {k : Type*} [Field k] [CharZero k]
    {s : k} {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (cop : d.Coprime e)
    (a : IsIntegral ℤ (s / d)) (b : IsIntegral ℤ (s / e)) :
    IsIntegral ℤ (s / (d * e)) := by
  obtain ⟨u, v, bez⟩ := (Nat.isCoprime_iff_coprime.mpr cop : IsCoprime (d : ℤ) (e : ℤ))
  have hk : (u : k) * d + (v : k) * e = 1 := by exact_mod_cast bez
  have same : (u : k) * (s / e) + (v : k) * (s / d) = s / (d * e) := by
    field_simp [Nat.cast_ne_zero.mpr hd, Nat.cast_ne_zero.mpr he]
    linear_combination s * hk
  rw [← same]
  exact ((isIntegral_algebraMap (R := ℤ) (A := k) (x := u)).mul b).add
    ((isIntegral_algebraMap (R := ℤ) (A := k) (x := v)).mul a)

/-- For two simple objects whose ribbon dimensions are coprime positive
integers, Sᵢⱼ/(dᵢ dⱼ) is an algebraic integer over the ground field. -/
theorem normalized_link_isIntegral_of_coprime {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (i j : SimpleClass C)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (cop : d.Coprime e)
    (di : ribbonTrace k r i.rep (𝟙 _) = d) (dj : ribbonTrace k r j.rep (𝟙 _) = e) :
    IsIntegral ℤ (r.sMatrix k i j / (d * e)) := by
  let : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis (simpleBasis (C := C) k)
  have value (a b : SimpleClass C) :
      IsIntegral ℤ (r.sMatrix k a b / ribbonTrace k r a.rep (𝟙 _)) := by
    rw [← hopfLinkCharacter_simple_over]
    exact (IsIntegral.of_finite ℤ (GrothendieckRing.of b.rep)).map
      (hopfLinkCharacterOver k r a).toIntAlgHom
  apply isIntegral_div_mul_of_coprime hd.ne' he.ne' cop
  · simpa only [di] using value i j
  · simpa only [dj, r.sMatrix_comm k j i] using value j i

end CatLib
