/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:05:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Balancing
public import CatLib.TensorCategory.Braided.Twist

/-! # Twists for quasitriangular bimonads -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

noncomputable section
namespace RMatrix
variable (r : RMatrix T)

structure Twist where
  θ : Element T
  central : θ.Central
  invertible : θ.Invertible
  balanced : r.Balanced θ

abbrev AlgebraTwist :=
  letI := r.braiding
  BraidingTwist T.Algebra

variable {r}

def algebraAut (r : RMatrix T) (v : r.AlgebraTwist) := @BraidingTwist.θ _ _ _ r.braiding v

def Twist.toAlgebra (v : r.Twist) : r.AlgebraTwist := by
  letI := r.braiding
  exact {
    θ := v.θ.automorphism v.central v.invertible
    tensor M N := by
      apply T.forget.map_injective
      exact (((r.balanced_iff v.θ).mp v.balanced) M N).trans (Category.assoc _ _ _).symm }

def fromAlgebra (r : RMatrix T) (v : r.AlgebraTwist) : r.Twist where
  θ := Element.flat (Element.restrict (r.algebraAut v))
  central := Element.restrict_central (r.algebraAut v)
  invertible := Element.restrict_invertible (r.algebraAut v)
  balanced := by
    let _ := r.braiding
    rw [balanced_iff,Element.sharp_flat]
    intro M N
    rw [← Category.assoc]
    exact congrArg T.forget.map (v.tensor M N)

theorem Twist.ext {v w : r.Twist} (h : v.θ = w.θ) : v = w := by
  cases v
  cases w
  congr

theorem algebraTwist_ext {v w : r.AlgebraTwist}
    (e : Element.restrict (r.algebraAut v) = Element.restrict (r.algebraAut w)) : v = w := by
  let _ := r.braiding
  have h : v.θ = w.θ := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    apply T.forget.map_injective
    exact congrArg (fun n => n.app M) e
  cases v
  cases w
  congr

/-- Theorem 8.13, balancing part. -/
def twists (r : RMatrix T) : r.Twist ≃ r.AlgebraTwist where
  toFun := Twist.toAlgebra
  invFun := fromAlgebra r
  left_inv v := Twist.ext (Element.flat_sharp v.θ)
  right_inv v := algebraTwist_ext (r := r) (Element.sharp_flat (Element.restrict (r.algebraAut v)))

end RMatrix
end
end CatLib.Bimonad
