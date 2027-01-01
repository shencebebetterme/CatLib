/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:19:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ScaleData

/-! # Two scales of leading terms for a collision or a common pole
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {k E : Type} [Field k] [Field E] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {x y : E} {a b : k}

variable {n : ℕ} {z : Fin n → E} {Z : Set (Form n)} {c : Form n → k}
    {A : Set (Fin n)} {v : Fin n → k} {s : k} {t y₀ : E}

open CatLib.PlaneConfiguration

theorem Scaled.cluster (h : Cluster A v s) (nz : t ≠ 0) (small : Reads j t 0)
    (inner : ∀ i ∈ A, Reads j ((z i - y₀)/t) (v i))
    (outer : ∀ i ∉ A, Reads j (z i - y₀) (v i))
    (sum : Reads j (∑ i, z i) s) : Scaled j z (vanishing A) (terms A v s) := by
  refine ⟨h.nonzero,t,1,nz,one_ne_zero,by rwa [div_one],?_⟩
  have zero (i) (m : i ∈ A) : Reads j (z i-y₀) 0 := by
    simpa only [div_mul_cancel₀ _ nz,mul_zero] using (inner i m).mul small
  rintro (_|(_|⟨⟨i,b⟩,ne⟩))
  · simpa [vanishing,diff,terms,form] using Reads.one j
  · simpa [vanishing,diff,terms,form] using sum
  change Reads j ((z i - z b) / if diff ⟨(i,b),ne⟩ ∈ vanishing A then t else 1) (edgeTerm A v i b)
  rw [vanishing_iff,← sub_sub_sub_cancel_right (z i) (z b) y₀]
  by_cases m : i ∈ A <;> by_cases n : b ∈ A <;>
    simp only [edgeTerm,m,n,ite_true,ite_false,true_and,false_and,div_one]
  · rw [sub_div]
    exact (inner _ m).sub (inner _ n)
  · simpa only [zero_sub] using (zero _ m).sub (outer _ n)
  · simpa only [sub_zero] using (outer _ m).sub (zero _ n)
  exact (outer _ m).sub (outer _ n)

theorem Scaled.pole (h : Cluster univ v s) (small : Reads j (1/t) 0) (nz : t ≠ 0)
    (lead : ∀ i, Reads j (z i / t) (v i)) (sum : Reads j ((∑ i, z i)/t) s) :
    Scaled j z (Diagonal.pole n) (terms univ v s) := by
  refine ⟨h.nonzero,1,t,one_ne_zero,nz,small,?_⟩
  rintro (_|(_|⟨⟨i,b⟩,ne⟩))
  · simpa [Diagonal.pole,terms,form] using Reads.one j
  · simpa [Diagonal.pole,terms,form] using sum
  simpa [Diagonal.pole,terms,form,edgeTerm,sub_div] using (lead i).sub (lead b)

theorem reads_numbered (s : Equiv.Perm (Fin n)) (i) :
    Reads j (numbered E s i) (numbered k s i) :=
  ⟨((s i).val : U) + 1,by simp [numbered],by simp [numbered]⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
