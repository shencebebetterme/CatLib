/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:04:01 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CenterMultiplication
public import CatLib.FusionCategory.Center.ActionObstructionLifts
public import CatLib.TensorCategory.Extension.Trivial

/-!
# The third obstruction of a family of invertible bimodule classes

An assignment `g ↦ M_g` with `M_g ⊠_C M_h ≃ M_{gh}` induces a homomorphism
on the braided center. The obstruction `O₃ ∈ H³(G, Inv(Z(C)))` vanishes
exactly when there is a coherent braided action on `Z(C)` identifying the
central translations on all the given bimodules. Its lift classes then form
an `H²(G, Inv(Z(C)))`-torsor. No multiplication coherence is presupposed.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§5, 7 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvertibleBimoduleClass
open CategoryTheory MonoidalCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {G : Type (u+1)} [Group G]
    {c : G → InvertibleBimoduleClass.{u+1,u} k C C}

namespace IsMultiplicative
variable (t : IsMultiplicative c)

/-- A representative in degree `g⁻¹` realizes left-to-right transport
on every representative of the class `c(g)`. -/
theorem centerHom_inv_eq (g : G) (M : InvertibleBimoduleRepresentative.{u+1,u} k C C)
    (j : InvertibleBimoduleClass.of M = c g) :
    t.centerHom g⁻¹ = BraidedAutEquivClass.of M.property.centerEquivalence := by
  rw [map_inv, centerHom_apply, ← j, centerAction_of, of_symm, inv_inv]

/-- A homomorphism realizes the prescribed classes precisely when its
representatives identify `Z · m` and `m · T_{g⁻¹}(Z)` in every degree. -/
theorem centerHom_eq_iff {ρ : G →* BraidedAutEquivClass k (Center C)} (R : Representatives ρ) :
    t.centerHom = ρ ↔ ∀ g (M : InvertibleBimoduleRepresentative.{u+1,u} k C C),
      InvertibleBimoduleClass.of M = c g →
      Nonempty (CentralTranslationComparison M.val.carrier
        ((R.T g⁻¹).equiv.functor ⋙ CenterOpposite.functor C)) := by
  constructor
  · intro w g M j
    apply (M.property.isomorphic_iff_translation _).mp
    apply BraidedAutEquivClass.of_eq_iff.mp
    rw [R.represents, ← w, t.centerHom_inv_eq g M j]
  · intro h
    ext g
    obtain ⟨M,j⟩ := Quotient.exists_rep (c g⁻¹)
    have l := (M.property.isomorphic_iff_translation _).mpr (h g⁻¹ M j)
    have a := (t.centerHom_inv_eq g⁻¹ M j).trans
      ((BraidedAutEquivClass.of_eq_iff.mpr l).trans (R.represents _))
    rwa [inv_inv] at a

/-- The third obstruction of the bimodule classes, with their induced action
on the invertible objects of the center. -/
def obstruction₃ :
    groupCohomology (twistedCoefficients (invertibleCoefficients t.centerHom)) 3 :=
  FusionCenter.obstruction₃ t.centerHom

/-- Vanishing is equivalent to a coherent linear braided action on the
center whose functors realize the original translations. -/
theorem obstruction₃_eq_zero_iff :
    t.obstruction₃ = 0 ↔
      ∃ (ρ : G →* BraidedAutEquivClass k (Center C)) (L : Lift ρ),
        ∀ g (M : InvertibleBimoduleRepresentative.{u+1,u} k C C),
          InvertibleBimoduleClass.of M = c g →
          Nonempty (CentralTranslationComparison M.val.carrier
            ((L.representatives.T g⁻¹).equiv.functor ⋙ CenterOpposite.functor C)) := by
  rw [obstruction₃, FusionCenter.obstruction₃_eq_zero_iff_lift]
  constructor
  · rintro ⟨L⟩
    exact ⟨_, L, (t.centerHom_eq_iff L.representatives).mp rfl⟩
  · rintro ⟨ρ,L,w⟩
    rw [(t.centerHom_eq_iff L.representatives).mpr w]
    exact ⟨L⟩

/-- Coherent center actions, with their functors allowed to vary, form
an `H²(G, Inv(Z(C)))`-torsor once `O₃` vanishes. -/
@[instance_reducible] def liftTorsor (h : t.obstruction₃ = 0) :
    AddTorsor (groupCohomology (twistedCoefficients (invertibleCoefficients t.centerHom)) 2)
      (LiftClasses t.centerHom) :=
  FusionCenter.liftTorsor h

end IsMultiplicative

/-- The constant regular bimodule system has trivial third obstruction. -/
theorem obstruction₃_regular :
    (regular_multiplicative (k := k) (C := C) (G := G)).obstruction₃ = 0 := by
  rw [IsMultiplicative.obstruction₃, FusionCenter.obstruction₃_eq_zero_iff_lift]
  have one : (regular_multiplicative (k := k) (C := C) (G := G)).centerHom = 1 := by
    ext g
    exact centerAction_regular
  rw [one]
  exact ⟨(trivial_associative k G (Center C)).lift⟩

end CatLib.InvertibleBimoduleClass
