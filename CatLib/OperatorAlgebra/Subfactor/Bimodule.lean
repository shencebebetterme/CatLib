/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:20:25 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Jones
public import CatLib.OperatorAlgebra.Subfactor.Canonical
public import CatLib.FusionCategory.FiniteDepth.Summands
public import CatLib.FusionCategory.Indicators.RotationObjectIso

/-! # The original N–N bimodule of a subfactor -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat

open MonoidalCategory FiniteDepth
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
  {F : Standard N} {G : Standard M}

namespace Embedding
variable (S : Embedding F G)

/-- M with the two actions induced by the inclusion, prior to any
choice of generators of the Hilbert module. -/
def bimodule : CentralBimodule ℂ N where
  V := S.tracial.base
  action := {
    toFun a := End.of (S.tracial.rightMul a.unop)
    map_one' := by
      apply End.ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (x : M)
      change x * S.ι 1 = x
      rw [map_one,mul_one]
    map_zero' := by
      apply End.ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (x : M)
      change x * S.ι 0 = 0
      rw [map_zero,mul_zero]
    map_add' a b := by
      apply End.ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (x : M)
      change x * S.ι (a.unop + b.unop) = x * S.ι a.unop + x * S.ι b.unop
      rw [map_add,mul_add]
    map_mul' a b := by
      apply End.ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (x : M)
      change x * S.ι (b.unop * a.unop) = x * S.ι b.unop * S.ι a.unop
      rw [map_mul,mul_assoc]
    commutes' c := by
      apply End.ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (x : M)
      change x * S.ι (algebraMap ℂ N c) = S.ι (algebraMap ℂ N c) * x
      have h : S.ι (algebraMap ℂ N c) = algebraMap ℂ M c := S.ι.commutes c
      rw [h,Algebra.commutes] }

end Embedding

namespace FiniteIndex
variable {S : Embedding F G} (D : FiniteIndex S)

def bimoduleIso : S.bimodule ≅ D.basis.canonical :=
  CentralBimodule.isoMk D.basis.coefficientIso fun a => S.tracial.coefficient_comm a.unop

def system {I : Type} (T : System ℂ I S.bimodule) : System ℂ I D.basis.canonical where
  obj := T.obj
  scalar := T.scalar
  orthogonal := T.orthogonal
  occurs i := by
    obtain ⟨n,⟨p⟩⟩ := T.occurs i
    exact ⟨n,⟨p.trans (Retract.ofIso (tensorPowerCongr D.bimoduleIso n))⟩⟩
  powers n := by
    obtain ⟨m,a,p,q,h⟩ := T.powers n
    let e := tensorPowerCongr D.bimoduleIso n
    refine ⟨m,a,fun i => e.inv ≫ p i,fun i => q i ≫ e.hom,?_⟩
    simp only [Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (p _) (q _) e.hom,← Preadditive.sum_comp,h,
      Category.id_comp,Iso.inv_hom_id]

end FiniteIndex

end CatLib.Subfactor
