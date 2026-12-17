/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:35:11 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedPair
public import CatLib.Models.WZW.SymplecticFour.IsingGalois
public import CatLib.NumberTheory.CyclotomicProjection

/-! # The cyclic gluing with the symplectic factors of Lin–Zheng -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory WZW.SymplecticFour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open ModularHeight
set_option maxRecDepth 3600

def LinZhengRows.fromConjugate (X : Witt.Model ℂ) (σ : ℂ ≃+* ℂ)
    (x : IsingExtension (X.conjugate σ) (Ising.ζ ^ 15) (Ising.ζ ^ 7))
    (y : IsingExtension X (Ising.ζ ^ 5) (Ising.ζ ^ 5))
    (hx : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C)) : LinZhengRows :=
  LinZhengRows.ofPair x y hx hx

/-- The conjugated extension and the reversed standard extension over the
symplectic local category with trivial group of invertibles. -/
def symplectic_rows : LinZhengRows := by
  let a := CyclotomicProjection.power_automorphism (N := 16) (k := 3)
    (by decide) (by decide)
  let x := (exists_ising_extension_3 a.choose.toRingEquiv
    (a.choose_spec _ Ising.ζ_primitive.pow_eq_one)).some
  exact LinZhengRows.fromConjugate E a.choose.toRingEquiv x exists_ising_extension.choose E_invertible

/-- The actual symplectic factors give the glued category for every
positive integer N. No gluing data or input category is assumed. -/
theorem cyclic_gluing (N : ℕ) [NeZero N] : Nonempty (CyclicGluing N) :=
  symplectic_rows.cyclic N

end CatLib.PivotalHeight
