/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:27:49 +08:00
-/
module

public import CatLib.Modular.JointObstruction
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Testing S by balancing on numbered fusion tables

Once the dimension and twist vectors are fixed, the balancing equations
determine every entry of S. A model realizing just those two vectors
therefore realizes both proposed matrices if the equations hold.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {N : FusionTable n} {d θ : Fin n → ℂ}
    {I : Type*} {e : Fin n ≃ I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- Only polynomial identities in the proposed scalars. The final
vector contains the twists, while T contains the inverse twists. -/
structure BalancedEntries (N : FusionTable n) (e : Fin n ≃ I) (S : Matrix I I ℂ)
    (T : I → ℂ) (d θ : Fin n → ℂ) : Prop where
  diagonal (i : Fin n) : T (e i) * θ i = 1
  link (i j : Fin n) : θ i * θ j * S (e i) (e j) =
    ∑ m, (N i j m : ℂ) * θ m * d m

section Numbered

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (p : Fin n ≃ SimpleClass C) (table : categoryTable ℂ p = N)

include table

theorem numbered_balance (i j : Fin n) :
    twistScalar ℂ r (p i) * twistScalar ℂ r (p j) * r.sMatrix ℂ (p i) (p j) =
      ∑ m, (N i j m : ℂ) * twistScalar ℂ r (p m) * ribbonSimpleDimension r (p m) := by
  let := Fintype.ofEquiv (Fin n) p
  rw [sMatrix_balancing_sum,← Equiv.sum_comp p,← table]
  simp only [categoryTable,ribbonTrace_id_eq_ribbonSimpleDimension]

end Numbered

namespace BalancedEntries
section Necessity
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- The test is forced by realizing the specified table and scalars. -/
theorem of_table (r : RibbonStructure C) (f : I ≃ SimpleClass C)
    (table : categoryTable ℂ (e.trans f) = N)
    (hd : ∀ i, ribbonSimpleDimension r (f (e i)) = d i)
    (hθ : ∀ i, twistScalar ℂ r (f (e i)) = θ i)
    (hs : ∀ i j, r.sMatrix ℂ (f i) (f j) = S i j)
    (ht : ∀ i, twistScalar ℂ r (f i) = (T i)⁻¹) :
    BalancedEntries N e S T d θ := by
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · have hn : (T (e i))⁻¹ ≠ 0 := (ht _).symm ▸ (Vafa.twistUnit ℂ r (f (e i))).ne_zero
    rw [← hθ,ht,mul_inv_cancel₀ (by simpa only [inv_eq_zero,ne_eq] using hn)]
  · simpa only [Equiv.trans_apply,hθ,hd,hs] using
      numbered_balance r (e.trans f) table i j

end Necessity

/-- A model with the given dimensions and twists realizes the raw pair
with the specified multiplication table. -/
theorem realizes [Fintype I] [DecidableEq I]
    (h : BalancedEntries N e S T d θ) {a : Fin n} {δ : Fin n → Fin n} (laws : N.Laws a δ)
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (p : Fin n ≃ SimpleClass C) (table : categoryTable ℂ p = N)
    (hd : ∀ i, ribbonSimpleDimension r (p i) = d i)
    (hθ : ∀ i, twistScalar ℂ r (p i) = θ i) :
    JointRealizable (e a) S T ∧
      ∀ i j m, matrixMultiplicity (e a) S (e i) (e j) (e m) = (N i j m : ℂ) := by
  let f := e.symm.trans p
  have hu : f (e a) = fusionUnitClass ℂ := by
    simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply] using (laws.simple_labels ℂ p table).1
  have hs (i j) : r.sMatrix ℂ (f i) (f j) = S i j := by
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
    have nz (m) : twistScalar ℂ r (p m) ≠ 0 := (Vafa.twistUnit ℂ r (p m)).ne_zero
    apply mul_left_cancel₀ (mul_ne_zero (nz i) (nz j))
    rw [numbered_balance r p table]
    simp only [hd,hθ,h.link]
  refine ⟨⟨C,inferInstance,inferInstance,r,f,hm,hu,hs,?_⟩,
    (matrixMultiplicity_iff_table r hm f hu hs e N).mpr ?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply,hθ]
    have nz : T (e i) ≠ 0 := left_ne_zero_of_mul (by rw [h.diagonal]; exact one_ne_zero)
    apply mul_left_cancel₀ nz
    rw [h.diagonal, mul_inv_cancel₀ nz]
  · rwa [show e.trans f = p by ext; simp [f]]

end BalancedEntries
end CatLib.ModularDatum
