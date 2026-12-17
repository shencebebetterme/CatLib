/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Actual
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Root
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Labels
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Recognition
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PrincipalBased

/-! # The center of the principal even category

The input to the computation is the principal graph. The positive
spherical structure fixes the normalization of the vacuum entry.
The spectral calculation then supplies the twenty-nine labels
and the seven columns used by the classification.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical goldenRatio
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 7 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (rules : categoryTable ℂ e = HeckeCenter.Exceptional.based)
    (dims : Row.r2.Realizes e) (pu : IsPseudoUnitary C)

include e unit rules dims pu

theorem spectrum : Nonempty (HeckeSpectrum C) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,hs,pos⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  let := SimpleClass.fintype ℂ (Center C)
  let d := modal p hs e unit rules dims pos
  obtain ⟨z,prim,emb⟩ := embedding
  obtain ⟨f,col,twist⟩ := d.labels z prim emb
  have root := root_label f d.q d.u d.uq col
  refine ⟨⟨p,hs,f,root,z,prim,emb,?_,twist⟩⟩
  intro i
  rw [root]
  exact (congrArg (60 * ·) (d.symm (f i) d.u)).trans (col i)

theorem center : Nonempty (HeckeCenter C) := by
  obtain ⟨h⟩ := spectrum e unit rules dims pu
  exact ⟨h.toCenter (.inr ((Nat.card_congr e.symm).trans (Nat.card_fin _)))⟩

end Palcoux

namespace Principal

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)

include P in
theorem exceptional_center (pu : IsPseudoUnitary A.carrier) : Nonempty (HeckeCenter A.carrier) :=
  Palcoux.center P.labels P.labels_unit P.labels_table P.labels_dims pu

end Principal
end CatLib.MoritaClassification
