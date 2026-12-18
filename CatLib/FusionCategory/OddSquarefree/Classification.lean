/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:11:22 +08:00
-/
module

public import CatLib.FusionCategory.OddSquarefree.Nondegenerate
public import CatLib.FusionCategory.OddSquarefree.Transparent
public import CatLib.FusionCategory.Dimension.Dominant

/-! # Braided fusion categories of odd square-free dimension

An odd power of the given braiding is symmetric. De-equivariantization by
the transparent Tannakian subcategory reduces to smaller dimension, and
faithful braided functors reflect the odd crossing identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.OddSquarefree
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Deequivariantization FiniteGroupRepresentations
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- Pull an odd symmetric crossing back along the free module functor. -/
theorem of_deequivariantization {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]
    {G : Type} [Group G] [Fintype G] (F : FDRep k G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (central : ∀ V X, Centralizes X (F.obj V))
    (s : letI := braidedFusion F central
         OddCrossing.Symmetrizable (Modules F)) :
    OddCrossing.Symmetrizable C := by
  let := braidedFusion F central
  let := (functionAlgebra_connectedEtale F).1.1
  let := RightModules.braidedOfTransparent (algebra F).X (central (functionAlgebra k G).X)
  let J := (rightModuleMonad (algebra F).X).free
  let : J.Braided := RightModules.freeBraidedOfTransparent (algebra F).X
    (central (functionAlgebra k G).X)
  let := faithful_of_fusionTensorFunctor k J
  exact OddCrossing.of_faithful J s

variable (k) {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]

theorem symmetrizable {N : ℕ} (odd : Odd N) (sf : Squarefree N)
    (dim : fusionGlobalFPDim (C := C) k = N) : OddCrossing.Symmetrizable C := by
  induction N using Nat.strong_induction_on generalizing C with
  | h N ih =>
    by_cases nd : IsMugerNondegenerate C
    · exact OddCrossing.of_pointed k (pointed k nd odd sf dim) odd dim
    obtain ⟨G,g,fg,large,dvd,F,b,a,l,u,v,t⟩ := transparent_group nd odd dim
    let := braidedFusion F t
    obtain ⟨m,e⟩ := dvd
    have dv : m ∣ N := ⟨_,e.trans (mul_comm _ _)⟩
    have pos : 0 < m := Nat.pos_of_ne_zero (by
      intro z
      rw [z,mul_zero] at e
      exact sf.ne_zero e)
    have lt : m < N := by
      rw [e]
      exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right large pos)
    apply of_deequivariantization F t
    have d : fusionGlobalFPDim (C := Modules F) k = m := by
      rw [dim_modules F t,dim,e,Nat.cast_mul,mul_div_cancel_left₀ _ (by exact_mod_cast Nat.card_pos.ne')]
    exact ih m lt (Odd.of_dvd_nat odd dv) (sf.squarefree_of_dvd dv) d

/-- Bruguières–Natale, Theorem 0.1 with the FP dimension assumption of §6. The tensor equivalence need not preserve
the original braiding. The group has order equal to the specified dimension. -/
theorem classification {N : ℕ} (odd : Odd N) (sf : Squarefree N)
    (dim : fusionGlobalFPDim (C := C) k = N) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nat.card G = N ∧
      ∃ e : C ≌ FDRep k G, e.functor.Linear k ∧ e.functor.Additive ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨_,s,_⟩ := symmetrizable k odd sf dim
  let := s
  have t := isTannakian_of_odd_fpDim_over k dim odd
  obtain ⟨G,g,fg,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k C).mp t
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  refine ⟨G,g,inferInstance,?_,E.equiv,inferInstance,inferInstance,⟨inferInstance⟩⟩
  apply Nat.cast_injective (R := ℝ)
  rw [← dim,fusionGlobalFPDim_equivalence k E.equiv,FiniteGroupRepresentations.globalFPDim]

end CatLib.OddSquarefree
