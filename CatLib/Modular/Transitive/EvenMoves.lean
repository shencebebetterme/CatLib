/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:34:35 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenOrbit
public import CatLib.Modular.Transitive.Fermion
public import CatLib.Modular.Transitive.EvenModel

/-! # The orbit criterion on even ribbon categories -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo
open scoped Classical
set_option maxHeartbeats 900000
variable {k : ℕ} {q : ℂ}
local notation "Iₖ" => Fin (k / 2 + 1)
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace EvenRows

theorem matrix (k : ℕ) (i j : Fin (k/2+1)) :
    (SlTwo.sMatrix k (evenWeight k i) (evenWeight k j) : ℂ) =
      bracket (phase k) ((2*i.val+1)*(2*j.val+1)) := by
  rw [sMatrix_eq_div_sin,Complex.ofReal_div]
  have a := phase_sin k ((2*i.val+1)*(2*j.val+1))
  have b := phase_sin k 1
  simp only [Nat.cast_one,mul_one,pow_one] at b
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,← mul_assoc] at a
  change (Real.sin (Real.pi * ((↑(2*i.val : ℕ):ℝ)+1) * ((↑(2*j.val : ℕ):ℝ)+1) /
    (k+2:ℝ)) : ℂ) / _ = _
  rw [a,b,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),
    mul_div_mul_right _ _ Complex.I_ne_zero]
  rfl

theorem moves_iff {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {r : RibbonStructure C}
    (e : Iₖ ≃ SimpleClass C) (pr : IsPrimitiveRoot (q^2) (k+2))
    (dim : ∀ i, ribbonSimpleDimension r (e i) = bracket q (2*i.val+1))
    (link : ∀ i j, r.sMatrix ℂ (e i) (e j) = bracket q ((2*i.val+1)*(2*j.val+1))) :
    Moves r ↔ Orbit k q := by
  constructor
  · intro h i
    obtain ⟨σ,a⟩ := h (e i)
    exact ⟨σ,fun j => by simpa only [dim,link,normalized pr] using a (e j)⟩
  intro h i
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨σ,a⟩ := h i
  refine ⟨σ,fun j => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [dim,dim,link,normalized pr,a]

end EvenRows

open SlTwo.SU2
local instance numberedSU (k : ℕ) : Fintype (SimpleClass (SU2 k)) := Fintype.ofEquiv _ (labels k)
local instance numberedEven (k : ℕ) : Fintype (SimpleClass (EvenPart k)) := Fintype.ofEquiv _ (evenLabels k)
local instance braidedEven (k : ℕ) : BraidedFusionCategory ℂ (EvenPart k) :=
  BraidedFusionCategory.ofExisting ℂ _

theorem even_matrix (k : ℕ) (i j : Fin (k/2+1)) :
    (evenRibbon k).sMatrix ℂ (evenLabels k i) (evenLabels k j) =
      EvenRows.bracket (phase k) ((2*i.val+1)*(2*j.val+1)) := by
  rw [evenRibbon,ClosedSimpleClasses.restrictRibbon_sMatrix,evenLabels_val,evenLabels_val,
    ← EvenRows.matrix]
  exact congrFun (congrFun (SU2.sMatrix_eq k) (evenWeight k i)) (evenWeight k j)

theorem even_moves {m : ℕ} (level : k = 4*m+2) :
    Moves (evenRibbon k) ↔ ∃ x : ℕ, m+1 = 2^x :=
  (EvenRows.moves_iff (evenLabels k) (phase_primitive k)
    (fun i => (even_dim k i).trans (phase_qdim k i)) (even_matrix k)).trans
    (EvenRows.criterion level (phase_primitive k))
end CatLib.Transitive
