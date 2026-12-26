/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:38:07 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenGeneration
public import CatLib.FusionCategory.Grading.AdjointCentralizer

/-! # The center detected by the first nontrivial even column -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo ClosedSimpleClasses
open scoped Classical
set_option maxHeartbeats 900000
variable {k : ℕ} {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "Iₖ" => Fin (k / 2 + 1)
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
variable {e : Fin (k/2+1) ≃ SimpleClass C}
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace EvenRows

variable [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "d" => ribbonSimpleDimension r
local notation "S" => r.sMatrix ℂ

theorem transparent {f : L} (fp : fusionFPDim ℂ f.rep = 1)
    (row : ∀ i : L, S f i = d f * d i) : f ∈ Z := by
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ f (by rw [fp,one_pow])
  let := inv.isEquivalence_tensorLeft
  have all (i : L) : Centralizes f.rep i.rep := by
    let : Simple (f.rep ⊗ i.rep) := simple_obj (tensorLeft f.rep) i.rep
    obtain ⟨a,w⟩ := endomorphism_simple_eq_smul_id ℂ (doubleBraiding f.rep i.rep).hom
    have eq := row i
    rw [r.sMatrix_apply ℂ] at eq
    change ribbonTrace ℂ r _ (doubleBraiding f.rep i.rep).hom = _ at eq
    rw [← w,map_smul,smul_eq_mul,ribbonTrace_id_eq_pivotalDimension,pivotalDimension_tensor] at eq
    change a * (d f * d i) = _ at eq
    have one := mul_right_cancel₀
      (mul_ne_zero (ribbonSimpleDimension_ne_zero r f) (ribbonSimpleDimension_ne_zero r i))
      (eq.trans (one_mul _).symm)
    rw [one,one_smul] at w
    exact w.symm
  exact (braidedCentralizer_iff_simples (⊤ : Sub) f.rep).mpr fun Y _ _ =>
    (all (SimpleClass.of Y)).of_mono_right (SimpleClass.repOfIso Y).inv

omit [Fintype (SimpleClass C)] in
theorem ends {q : ℂ} (pr : IsPrimitiveRoot (q^2) (k+2)) (big : 2 ≤ k)
    (dim : ∀ i, d (e i) = bracket q (2*i.val+1))
    (link : ∀ i j, S (e i) (e j) = bracket q ((2*i.val+1)*(2*j.val+1)))
    (i : Iₖ) (mem : e i ∈ Z) : i = 0 ∨ i = Fin.last _ := by
  let j : Iₖ := ⟨1,by omega⟩
  have eq : S (e i) (e j) / d (e i) = d (e j) := by
    have c : Centralizes (e i).rep (e j).rep := mem _ (fun _ _ => trivial)
    rw [r.sMatrix_of_centralizes ℂ _ _ c]
    exact mul_div_cancel_left₀ _ (ribbonSimpleDimension_ne_zero r _)
  rw [dim,dim,link,normalized pr] at eq
  change bracket (q^(2*i.val+1)) 3 = bracket q 3 at eq
  have one := row_three pr (n := 1) (by omega) (by omega)
  simp only [pow_one] at one
  rw [one,row_three pr (by omega) (by omega)] at eq
  have nz := pr.ne_zero (by omega)
  rcases (trace_iff (pow_ne_zero _ nz) nz).mp eq with a|a
  · have b := pr.pow_inj (show 2*i.val+1 < k+2 by omega) (show 1 < k+2 by omega)
      (a.trans (pow_one _).symm)
    exact Or.inl (Fin.ext (show i.val = 0 by omega))
  have b := pr.dvd_of_pow_eq_one (2*i.val+1+1) (by rw [pow_succ,a,inv_mul_cancel₀ nz])
  have c := Nat.le_of_dvd (by omega : 0 < 2*i.val+1+1) b
  exact Or.inr (Fin.ext (by simp;omega))

end EvenRows
end CatLib.Transitive
