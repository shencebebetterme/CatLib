/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:35:52 +08:00
-/
module

public import CatLib.FusionCategory.OddSquarefree.Index
public import CatLib.FusionCategory.NearIntegral.Signs

/-! # The group representation theorem for near-integral categories of index three -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (S : ClosedSimpleClasses ℂ C) (mem : ∀ i, S.mem i ↔ i ≠ ρ)
local notation "n" => (fun i : SimpleClass C => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
include mem

theorem complement_mass : S.fpDim = (N : ℝ) := by
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  have e : univ.filter S.mem = univ.erase ρ := by ext i; simp [mem]
  rw [S.fpDim_eq_sum,e]
  exact h.mass

/-- The proof works for any odd square-free index. Nontransparency
would force index two, so the entire complement is Tannakian. -/
theorem group_of_odd_squarefree_index {m : ℕ} (odd : Odd m) (sf : Squarefree m)
    (dim : fusionGlobalFPDim (C := C) ℂ = m * S.fpDim) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), (Nat.card G : ℝ) = m * S.fpDim ∧
      ∃ e : C ≌ FDRep ℂ G, e.functor.Linear ℂ ∧ e.functor.Additive ∧ Nonempty e.functor.Monoidal := by
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  have central : S ≤ centralizerClasses ℂ (⊤ : ObjectProperty C) := by
    intro i hi
    by_contra nt
    have zero := h.kappa_eq_zero ((mem _).mp hi) nt
    have sq := h.fp_square
    rw [zero,Nat.cast_zero,zero_mul,add_zero] at sq
    rw [complement_mass S mem,h.global_real,← sq] at dim
    have ne := (sq_pos_of_pos (fusionFPDim_rep_pos ℂ ρ)).ne'
    have eq : (m : ℝ) = 2 := mul_right_cancel₀ ne (by rw [two_mul]; exact dim.symm)
    have z : m = 2 := by exact_mod_cast eq
    obtain ⟨r,hr⟩ := odd
    omega
  have tan := (h.complement_tannakian_iff S mem).mpr central
  have le : S ≤ (⊤ : ClosedSimpleClasses ℂ C).centralizer := by
    rw [ClosedSimpleClasses.centralizer,ClosedSimpleClasses.property_top]
    exact central
  have sym := OddSquarefree.symmetrizable_of_index S le tan odd sf dim
  obtain ⟨G,g,t,e,w⟩ := OddSquarefree.representation_of_symmetrizable sym
  exact ⟨G,g,t,e.symm.trans dim,w⟩

/-- Dong–Schopieray, Proposition 4.13. Here N is the FP dimension of
the subcategory of corank one, as fixed in §3.1. -/
theorem group_of_index_three (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (dim : categoricalDimOfIso ℂ e = 3 * (S.fpDim : ℂ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), (Nat.card G : ℝ) = 3 * S.fpDim ∧
      ∃ E : C ≌ FDRep ℂ G, E.functor.Linear ℂ ∧ E.functor.Additive ∧ Nonempty E.functor.Monoidal := by
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  obtain ⟨f,σ,q⟩ := h.conjugate_dimension
  rw [categoricalDimOfIso_independent ℂ f e,dim,complement_mass S mem,
    Complex.ofReal_intCast,map_mul,map_ofNat,map_intCast] at q
  have t : fusionGlobalFPDim (C := C) ℂ = (3 : ℕ) * S.fpDim := by
    rw [complement_mass S mem]
    exact_mod_cast q.symm
  simpa using group_of_odd_squarefree_index S mem (by decide : Odd 3) (by exact (by decide : Nat.Prime 3).squarefree) t

end CatLib.IsNearIntegralAt
