/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:05:58 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Scaling
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Monoidal

/-! # The self-dual canonical bimodule of an inclusion -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

open MonoidalCategory

include P in
theorem Inclusion.unit_scalar :
    Function.Bijective (algebraMap ℂ (End (𝟙_ (CentralBimodule ℂ N)))) := by
  have v (c : ℂ) :
      ((algebraMap ℂ (End (𝟙_ (CentralBimodule ℂ N))) c).asHom.hom.hom (1 : N) : N) =
      c • (1 : N) := by
    rw [Algebra.algebraMap_eq_smul_one,End.smul_asHom,End.one_asHom,
      CentralBimodule.smul_hom,CentralBimodule.id_hom]
    change algebraMap ℂ N c * 1 = _
    rw [Algebra.smul_def]
  constructor
  · intro a b h
    have e : a • (1 : N) = b • (1 : N) := by rw [← v,← v,h]
    simpa [P.normalized] using congrArg P.tr e
  intro f
  let g : regular N ⟶ regular N := f.asHom.hom
  have e (a : N) : a * g.hom 1 = g.hom 1 * a := by
    have h := f.asHom.comm (.op a)
    have h' := congrArg (fun t : regular N ⟶ regular N => t.hom 1) h
    change g.hom (1 * a) = g.hom 1 * a at h'
    have l : g.hom (a * 1) = a * g.hom 1 := g.hom.map_smul a 1
    rw [one_mul] at h'
    rw [← l,mul_one,h']
  obtain ⟨c,h⟩ := P.base_factor (g.hom 1) e
  exact ⟨c,End.ext (CentralBimodule.hom_ext (ModuleCat.hom_ext
    (LinearMap.ext_ring ((v c).trans h.symm))))⟩

namespace Basis
variable {P} (B : Basis P)

def canonical : CentralBimodule ℂ N := (evaluation ℂ N).obj B.functor

instance pairing : ExactPairing B.canonical B.canonical :=
  coefficientPairing (F:=B.functor) (G:=B.functor) B.selfAdjunction

def actionIso (Y : CentralBimodule ℂ N) :
    (B.canonical ⊗ Y).V ≅ P.action.obj Y.V := tensorCoefficient B.functor Y

end Basis

namespace Frame
variable {N : Type} [Ring N] {I : Type} [Fintype I]
    {X : ModuleCat.{0} N} {Y : I → ModuleCat.{0} N}

def combine (D : ∀ i, Frame (Y i)) (p : ∀ i, X ⟶ Y i) (q : ∀ i, Y i ⟶ X)
    (total : ∑ i, p i ≫ q i = 𝟙 X) : Frame X := by
  let J := Σ i, Fin (D i).size
  let e := (Fintype.equivFin J).symm
  let a (j : J) := p j.1 ≫ (D j.1).p j.2
  let b (j : J) := (D j.1).q j.2 ≫ q j.1
  refine ⟨_,a ∘ e,b ∘ e,?_⟩
  refine (e.sum_comp (fun j => a j ≫ b j)).trans ?_
  rw [Fintype.sum_sigma]
  simp only [a,b,Category.assoc,← Preadditive.comp_sum]
  simp_rw [← Category.assoc ((D _).p _) ((D _).q _) (q _),← Preadditive.sum_comp,
    Frame.total,Category.id_comp,total]

end Frame

end CatLib.Subfactor
