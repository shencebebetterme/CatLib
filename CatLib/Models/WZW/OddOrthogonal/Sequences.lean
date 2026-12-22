/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:49:33 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Greedy
public import CatLib.Models.WZW.OddOrthogonal.Square
public import CatLib.FusionCategory.Signature.IsingFamily

/-! # The signature independence theorem for every admissible sequence -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}

namespace Progression
open Signature

variable (hl : l%4=2)
def term (hl : l%4=2) (i : ℕ) := member hl (index l i)

theorem family : IsingFamily (term hl) where
  square i := by
    let n := rank l (index l i)
    exact ⟨(2*n+1)^2,(show Odd (2*n+1) from ⟨_,rfl⟩).pow,witt_square (big hl (index l i))⟩
  test i s := by
    let f := fun j => rank l (index l j)
    let m := ∏ j ∈ s.erase i, f j
    have pos : 0 < m := prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 2) (big hl _)
    have cop : (f i).Coprime m :=
      Nat.Coprime.prod_right fun j hj => pairwise l (mem_erase.mp hj).1.symm
    obtain ⟨σ,a,e⟩ := isolate hl pos cop
    refine ⟨σ,moved σ hl a,?_⟩
    intro j hj ne
    refine signature_stable (big hl (index l j)) σ (odd _ _) ?_
    intro z hz
    have d : 16*f j ∣ 16*m := Nat.mul_dvd_mul_left 16
      (dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hj⟩))
    obtain ⟨v,hv⟩ := d
    rw [pow_one]
    apply e
    rw [hv,pow_mul,hz,one_pow]

theorem independent (s : Finset ℕ) (z : ℕ → ℤ)
    (e : ∀ σ, ∑ j ∈ s, z j • fp σ (term hl j) = 0) :
    ∀ i ∈ s, Even (z i) :=
  (family hl).independent s z e

theorem finite_kernel (n : ℕ) :
    AddSubgroup.closure (Set.range (fun i : Fin (n+1) => term hl i.val)) ⊓
      signatureMap.ker = AddSubgroup.zmultiples (Witt.classOf Ising.model) :=
  ((family hl).subfamily (u:=Fin.val) Fin.val_injective).kernel

theorem in_unitary (i : ℕ) : term hl i ∈ Signature.unitary := by
  have d := big hl (index l i)
  let n := rank l (index l i)
  exact ⟨Witt.ofCategory ℂ (W (.B n d) (2*n+1)) (quantumModel (.B n d) (2*n+1)).nondegenerate,
    rfl,FusionCenter.pseudoUnitary_iff_positiveRibbon.mpr ⟨_,quantumModel_positive _ _⟩⟩

end Progression
end CatLib.WZW.TypeB
