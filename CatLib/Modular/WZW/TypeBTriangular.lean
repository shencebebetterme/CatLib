/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:47:01 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBRegion

/-! # Unitriangularity of the type B exterior characters -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => B n hn
local notation "E" => exterior hn hk

theorem exterior_triangular (r : ℕ) (hr : r ≤ n) :
    ∃ c : Fin r → ℂ, ∀ b : Weight (T) k, ((E) r).actualCharacter b =
      (T).character k ((E) r).val b + ∑ i, c i * (T).character k ((E) i.val).val b := by
  let a := (E) r
  refine ⟨fun i => a.characterCoefficient ((E) i.val), fun b => ?_⟩
  have e := congrFun (((T).characterBasis k).sum_repr a.actualCharacter) b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, DynkinType.characterBasis_apply] at e
  change a.actualCharacter b = _
  rw [← e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  change a.characterCoefficient a * _ + ∑ c ∈ Finset.univ.erase a, a.characterCoefficient c * _ = _
  rw [a.characterCoefficient_height.1, one_mul]
  congr 1
  symm
  refine sum_of_injOn (fun i : Fin r => (E) i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ h
    have eq : boxes n ((E) i.val).degree = boxes n ((E) j.val).degree :=
      congrArg (fun z : Weight (T) k => boxes n z.degree) h
    rw [boxes_exterior hn hk _ (by omega),boxes_exterior hn hk _ (by omega)] at eq
    exact Fin.ext (by omega)
  · intro i _
    refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
    have eq : boxes n ((E) i.val).degree = boxes n ((E) r).degree :=
      congrArg (fun z : Weight (T) k => boxes n z.degree) h
    rw [boxes_exterior hn hk _ (by omega),boxes_exterior hn hk r hr] at eq
    omega
  · intro c hc hn'
    have hz : a.characterCoefficient c = 0 := by
      by_contra he
      obtain ⟨m,_,hm,hc'⟩ := region_exterior hn hk r c
        (region_coeff hn a c (exterior_region hn hk r hr) he)
      rcases hm.eq_or_lt with h | h
      · exact (ne_of_mem_erase hc) (hc'.trans (congrArg (E) h))
      exact hn' ⟨⟨m,h⟩,mem_univ _,hc'.symm⟩
    rw [hz,zero_mul]

end CatLib.WZW.TypeB
