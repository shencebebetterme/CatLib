/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:51:29 +08:00
-/
module

public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Tactic.Module

/-! # Simplicity of the algebra spanned by an sl₂ triple -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- If an sl₂ triple spans a Lie algebra, every nonzero ideal contains all three
generators. Two applications of ad(e) or ad(f) isolate a root-vector component. -/
theorem isSimple_of_spanning_slTwoTriple {h e f : L} (t : IsSl2Triple h e f)
    (span : ∀ x : L, ∃ a b c : K, x = a • e + b • f + c • h) : IsSimple K L := by
  have he : ⁅h, e⁆ = (2 : K) • e := t.lie_h_e_smul K
  have hf : ⁅h, f⁆ = (-2 : K) • f := by simpa using t.lie_lie_smul_f K
  have fe : ⁅f, e⁆ = -h := by rw [← lie_skew, t.lie_e_f]
  have eh : ⁅e, h⁆ = (-2 : K) • e := by rw [← lie_skew, he, neg_smul]
  have fh : ⁅f, h⁆ = (2 : K) • f := by rw [← lie_skew, hf, neg_smul, neg_neg]
  constructor
  · intro I
    by_cases hz : I = ⊥
    · exact Or.inl hz
    apply Or.inr
    obtain ⟨x, hxI, hx⟩ := I.toSubmodule.exists_mem_ne_zero_of_ne_bot
      (fun he => hz ((LieSubmodule.toSubmodule_eq_bot I).mp he))
    obtain ⟨a,b,c, rfl⟩ := span x
    have cancel {z : L} {k : K} (hk : k ≠ 0) (hm : k • z ∈ I) : z ∈ I := by
      simpa [smul_smul, hk] using I.smul_mem k⁻¹ hm
    have hh : h ∈ I := by
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · subst a; subst b
          apply cancel (k := c)
          · intro hc; simp [hc] at hx
          · simpa using hxI
        · have hv := LieSubmodule.lie_mem I (x := e) (LieSubmodule.lie_mem I (x := e) hxI)
          simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, t.lie_e_f, eh,
            smul_smul, add_zero] at hv
          have em : e ∈ I := cancel (mul_ne_zero hb (by norm_num)) hv
          simpa [fe] using I.neg_mem (LieSubmodule.lie_mem I (x := f) em)
      · have hv := LieSubmodule.lie_mem I (x := f) (LieSubmodule.lie_mem I (x := f) hxI)
        simp only [lie_add, lie_smul, lie_self, smul_zero, fe, lie_neg, fh,
          smul_neg, smul_smul, add_zero] at hv
        have fm : f ∈ I := cancel (k := a * (2 : K)) (mul_ne_zero ha (by norm_num)) (by simpa using I.neg_mem hv)
        simpa [t.lie_e_f] using LieSubmodule.lie_mem I (x := e) fm
    have em : e ∈ I := cancel (k := -2) (by norm_num) (eh ▸ LieSubmodule.lie_mem I (x := e) hh)
    have fm : f ∈ I := cancel (k := 2) (by norm_num) (fh ▸ LieSubmodule.lie_mem I (x := f) hh)
    apply top_unique
    intro y _
    obtain ⟨a,b,c,rfl⟩ := span y
    exact I.add_mem (I.add_mem (I.smul_mem a em) (I.smul_mem b fm)) (I.smul_mem c hh)
  · intro hab
    exact t.h_ne_zero (t.lie_e_f.symm.trans (trivial_lie_zero L L e f))

/-- The adjoint representation of the root sl₂α is irreducible. Its underlying
Cartan-stable subspace is Mathlib's `sl2SubmoduleOfRoot`. -/
theorem rootSlTwo_adjoint_irreducible [FiniteDimensional K L] [IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsAlgClosed K]
    {α : LieModule.Weight K H L} (hα : α.IsNonZero) :
    LieModule.IsIrreducible K (IsKilling.sl2SubalgebraOfRoot hα) (IsKilling.sl2SubalgebraOfRoot hα) := by
  let G := IsKilling.sl2SubalgebraOfRoot hα
  obtain ⟨h,e,f,t,he,hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have mem (a b c : K) : a • e + b • f + c • h ∈ G :=
    (IsKilling.mem_sl2SubalgebraOfRoot_iff hα t he hf).mpr ⟨a,b,c,by rw [t.lie_e_f]⟩
  let h' : G := ⟨h, by simpa using mem 0 0 1⟩
  let e' : G := ⟨e, by simpa using mem 1 0 0⟩
  let f' : G := ⟨f, by simpa using mem 0 1 0⟩
  have t' : IsSl2Triple h' e' f' :=
    ⟨fun hz => t.h_ne_zero (congrArg Subtype.val hz), Subtype.ext t.lie_e_f,
    Subtype.ext t.lie_h_e_nsmul, Subtype.ext t.lie_h_f_nsmul⟩
  have : IsSimple K G := isSimple_of_spanning_slTwoTriple t' fun x => by
    obtain ⟨a,b,c,hx⟩ := (IsKilling.mem_sl2SubalgebraOfRoot_iff hα t he hf).mp x.property
    exact ⟨a,b,c,Subtype.ext (hx.trans (by rw [t.lie_e_f]; rfl))⟩
  change LieModule.IsIrreducible K G G
  infer_instance

end CatLib.LieTheory
