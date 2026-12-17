/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:46:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.InverseRibbonElement
public import CatLib.HopfAlgebra.FiniteModuleRep.Drinfeld
public import CatLib.HopfAlgebra.FiniteModuleRep.Pivot
public import CatLib.HopfAlgebra.FiniteModuleRep.Ribbon

/-! # The inverse Drinfeld comparison applied to a pivotal element -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory HopfAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H) (p : Hˣ) (hp : ∀ x : H, antipode k (antipode k x) = p.val * x * p.inv)
theorem pivot_comp_drinfeld_inverse (X : FiniteModuleRep k H) :
    let := braidedCategory q
    (pivotComponent p hp X).hom ≫ (CatLib.drinfeldIso X).inv =
      (centralAut (k := k) (q.drinfeldUnit⁻¹*p)
        (fun a ↦ (Semigroup.mem_center_iff.mp (q.drinfeld_pivot_central p hp) a).symm)).hom.app X := by
  let := braidedCategory q
  apply (cancel_mono (CatLib.drinfeldIso X).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Module.evalEquiv k X.V (X.ρ p.val x) = (CatLib.drinfeldIso X).hom.hom.hom (X.ρ ((q.drinfeldUnit⁻¹ * p : Hˣ) : H) x)
  refine Eq.trans ?_ (drinfeldIso_apply q X (X.ρ ((q.drinfeldUnit⁻¹ * p : Hˣ) : H) x)).symm
  apply congrArg (Module.evalEquiv k X.V)
  change X.ρ p.val x = (X.ρ q.drinfeldUnit.val * X.ρ ((q.drinfeldUnit⁻¹ * p : Hˣ) : H)) x
  simp only [← map_mul, Units.val_mul, ← mul_assoc,Units.mul_inv,one_mul]
end CatLib.FiniteModuleRep
