/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:33:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.SinglePair
public import CatLib.FusionCategory.Frobenius.TestLines.CleanPoints

/-! # The inertia shape at any finite zero of the pulled-back divisor
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing Polynomial
variable {k E l : Type} [Field k] [Field E] [Field l] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {n : ℕ} {v : Fin n → k} {z : Fin n → E}
    {a b : Fin n}

open ColoredCoordinates ColoredCoordinates.RootFrame

variable {ι : Type*} {w : Fin n → ι} {f : Fin n → l[X]} {P : l[X]}

theorem mapped_open (r : l[X] →+* k) :
    r (MvPolynomial.aeval f (orderedDivisor w l)) ≠ 0 ↔ Injective (r ∘ f) := by
  let := (r.comp C).toAlgebra
  let u : l[X] →ₐ[l] k := ⟨r,fun _ => rfl⟩
  change u (MvPolynomial.aeval f _) ≠ 0 ↔ _
  rw [← AlgHom.comp_apply,MvPolynomial.comp_aeval]
  exact distinct_ordered w (r ∘ f)

theorem finite_shape (good : Clean f) (nz : MvPolynomial.aeval f (orderedDivisor w l) ≠ 0)
    (i : l[X] →+* E) (e : Injective i) (r : l[X] →+* k)
    (h : ∀ a, Reads j (i a) (r a)) (m : r (MvPolynomial.aeval f (orderedDivisor w l)) = 0) :
    HasShape j (i ∘ f) := by
  have a := (mapped_open (w := w) (f := f) i).mp ((map_ne_zero_iff i e).mpr nz)
  have b := mt (mapped_open (w := w) (f := f) r).mpr (not_not.mpr m)
  obtain ⟨x,y,p,q⟩ := not_injective_iff.mp b
  exact double_point (good.finite r) q p a (fun t => h _)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
