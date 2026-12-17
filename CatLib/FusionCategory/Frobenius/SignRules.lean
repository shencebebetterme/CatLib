/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:44:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignWitness

/-! # Sign rules for the elementary tangle operations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open Matrix
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Signs.Witness

theorem cup (A : Signs) :
    Witness empty (pair A A) (fun _ y => A.flip y.1 = y.2) := by
  let u : Matrix Unit (A.ι × A.ι) ℂ := of fun _ y => if A.flip y.1 = y.2 then 1 else 0
  let v : Matrix Unit (A.ι × A.ι) ℕ := of fun _ y => if y.1 = y.2 then 1 else 0
  refine ⟨u,v,?_,?_,?_⟩
  · rintro _ ⟨x,y⟩
    simp [u]
  · change 0 < v () (A.zero,A.zero)
    simp [v]
  · change u * (A.H ⊗ₖ A.H) = (of fun _ _ : Unit => (1 : ℂ)) * count v
    ext _ ⟨x,y⟩
    simp [Matrix.mul_apply,Fintype.sum_prod_type,count,u,v,A.cup]

theorem cap (A : Signs) :
    Witness (pair A A) empty (fun x _ => A.flip x.1 = x.2) := by
  let u : Matrix (A.ι × A.ι) Unit ℂ := of fun x _ => if A.flip x.1 = x.2 then 1 else 0
  let v : Matrix (A.ι × A.ι) Unit ℕ := of fun x _ => if x.1 = x.2 then 1 else 0
  refine ⟨u,v,?_,?_,?_⟩
  · rintro ⟨x,y⟩ _
    simp [u]
  · change 0 < v (A.zero,A.zero) ()
    simp [v]
  · change u * (of fun _ _ : Unit => (1 : ℂ)) = (A.H ⊗ₖ A.H) * count v
    ext ⟨x,y⟩ _
    simp [Matrix.mul_apply,Fintype.sum_prod_type,count,u,v,A.cap]

theorem permute (A B : Signs) (p : A.ι ≃ B.ι) (hz : p A.zero = B.zero)
    (hp : ∀ x y, B.H (p x) (p y) = A.H x y) :
    Witness A B (fun x y => p x = y) := by
  let u : Matrix A.ι B.ι ℂ := of fun x y => if p x = y then 1 else 0
  let v : Matrix A.ι B.ι ℕ := of fun x y => if p x = y then 1 else 0
  refine ⟨u,v,by simp [u],by simp [v,hz],?_⟩
  ext x z
  obtain ⟨y,rfl⟩ := p.surjective z
  simp [Matrix.mul_apply,count,u,v,hp]

end Signs.Witness

end CatLib.Frobenius.Alexander
