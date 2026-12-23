/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:59:41 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.SchemeSequence
public import CatLib.HopfAlgebra.QuasiRep.Gauge
public import CatLib.HopfAlgebra.QuasiRep.SequenceFiber

/-! # Twisted pushforward along a closed subgroup scheme -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open CategoryTheory FiniteModuleRep TensorProduct QuasiBialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
universe u
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B]
    (ω : CoordinateCocycle k A) (f : A →ₐc[k] B)

/-- J is the inverse of the normalized trivializing cochain, in the
convention that the associator acts from left to right. -/
structure Trivialization where
  twist : (ofBialgebra k B).Twist
  coboundary : onTriples f.toAlgHom ω.val = boundary (twist.J⁻¹)

namespace Trivialization
variable {ω f} (t : ω.Trivialization f)

def gauge : (inflate f ω).quasi.GaugeEquiv (ofBialgebra k B) where
  e := AlgEquiv.refl
  twist := t.twist
  counit := fun _ => rfl
  delta := by
    intro a
    change Algebra.TensorProduct.map (AlgHom.id k B) (AlgHom.id k B) _ =
      (t.twist.J⁻¹).val * (Bialgebra.comulAlgHom k B) a * t.twist.J.val
    rw [mul_comm (t.twist.J⁻¹).val, mul_assoc, Units.inv_mul, mul_one]
    simp
    rfl
  associator := by
    change Algebra.TensorProduct.map (AlgHom.id k B)
      (Algebra.TensorProduct.map (AlgHom.id k B) (AlgHom.id k B))
      (onTriples f.toAlgHom ω.val).val = _
    rw [t.coboundary]
    simp
    apply congrArg Units.val
    unfold boundary Twist.twistedAssociator
    simp only [map_inv,inv_inv,div_eq_mul_inv,mul_inv_rev]
    change _ = _ * _ * (1 : (B ⊗[k] (B ⊗[k] B))ˣ) * _ * _
    rw [mul_one]
    simp only [mul_assoc]
    congr 2
    apply Units.ext
    simp only [Units.val_mul]
    exact mul_comm (G:=B ⊗[k] (B ⊗[k] B)) _ _

variable (k B) in
def identity : (ofBialgebra k B).Hom (ofBialgebra k B) where
  toAlgHom := AlgHom.id k B
  counit _ := rfl
  delta _ := by simp
  associator := by simp

@[instance_reducible] def join {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {F : C ⥤ D} {G : D ⥤ E} (m : F.Monoidal) (n : G.Monoidal) :
    (F ⋙ G).Monoidal := inferInstance

local notation "R" => restrict k f.toAlgHom

/-- The tensor comparison on pushforward incorporates the chosen two-cochain. -/
@[instance_reducible] def monoidal :
    letI := ω.quasi.monoidalCategory
    (R).Monoidal := by
  exact @join _ _ _ _ _ _ _ (ofBialgebra k B).monoidalCategory ω.quasi.monoidalCategory
    _ _ (identity k B).inflateMonoidal
    (@join _ _ _ _ _ _ (ofBialgebra k B).monoidalCategory (inflate f ω).quasi.monoidalCategory
      ω.quasi.monoidalCategory _ _ t.gauge.restrictMonoidal (quotientHom f ω).restrictMonoidal)

theorem tensor :
    letI := ω.quasi.monoidalCategory
    letI := t.monoidal
    IsTensorFunctor k (R) := by
  let := ω.quasi.monoidalCategory
  let := t.monoidal
  exact { exactSeq := fun _ h => h.map_of_exact _ }

end Trivialization
end CatLib.CoordinateCocycle
