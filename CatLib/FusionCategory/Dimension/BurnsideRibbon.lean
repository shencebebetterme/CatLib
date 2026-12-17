/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:48:39 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RibbonDescent

/-! # The coprime Hopf link alternative over any algebraically closed field of characteristic zero

Integral Frobenius–Perron dimensions can be read as natural numbers
in every realization. Thus no auxiliary choice of embedding appears
in the final statement.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]

/-- A weakly integral braided fusion category has a ribbon structure
whose simple dimensions are simultaneously positive under an embedding
of the field of definition into the complex numbers. -/
theorem IsWeaklyIntegralFusion.exists_positive_ribbon (w : IsWeaklyIntegralFusion (C := C) k) :
    ∃ (s : RibbonStructure C) (K : Type) (_ : Field K) (a : K →+* k) (b : K →+* ℂ)
      (d : SimpleClass C → K), ∀ i : SimpleClass C,
        ribbonTrace k s i.rep (𝟙 _) = a (d i) ∧ b (d i) = (fusionFPDim k i.rep : ℂ) := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  choose d hd using r.exists_lift_fpDim w
  obtain ⟨s,h⟩ := r.ribbon_of_lift w d hd
  exact ⟨s,r.K,inferInstance,r.left.field,r.right.field,d,fun i => ⟨h i,hd i⟩⟩

/-- In the integral case the ribbon dimensions agree with the given natural numbers. -/
theorem IsIntegralFusion.exists_positive_ribbon (h : IsIntegralFusion (C := C) k)
    (d : SimpleClass C → ℕ) (hd : ∀ i, fusionFPDim k i.rep = d i) :
    ∃ s : RibbonStructure C, ∀ i : SimpleClass C, ribbonTrace k s i.rep (𝟙 _) = d i := by
  obtain ⟨s,K,f,a,b,z,hz⟩ := (h.isWeaklyIntegral k).exists_positive_ribbon
  refine ⟨s,fun i => ?_⟩
  have eq : z i = d i := b.injective (by rw [(hz i).2,hd,map_natCast]; simp)
  rw [(hz i).1,eq,map_natCast]

/-- EGNO 9.15.1. No nondegeneracy assumption and no embedding of k into ℂ. -/
theorem FusionCenter.integral_coprime_link_of_charZero (integral : IsIntegralFusion (C := C) k) :
    ∃ r : RibbonStructure C,
      (∀ (i : SimpleClass C) (n : ℕ), fusionFPDim k i.rep = n → ribbonTrace k r i.rep (𝟙 _) = n) ∧
      ∀ (i j : SimpleClass C) (u v : ℕ),
        fusionFPDim k i.rep = u → fusionFPDim k j.rep = v → u.Coprime v →
        ProjectivelyCentralizes k i.rep j.rep ∨ r.sMatrix k i j = 0 := by
  let := SimpleClass.fintype k C
  choose d pos hd using integral.exists_pos_nat
  obtain ⟨r,hr⟩ := integral.exists_positive_ribbon d hd
  have eq (i : SimpleClass C) (n : ℕ) (h : fusionFPDim k i.rep = n) : d i = n := by
    exact_mod_cast (hd i).symm.trans h
  refine ⟨r,fun i n h => (hr i).trans (congrArg Nat.cast (eq i n h)),?_⟩
  intro i j u v hi hj cop
  exact projectivelyCentralizes_or_link_eq_zero r d pos hr i j
    (by rw [eq i u hi,eq j v hj]; exact cop)

end CatLib
