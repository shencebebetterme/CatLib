/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:47:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Maps

/-! # Change of factors along isomorphisms of comodules -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace LaxCentralCoalgebra
variable {b : LaxCentralCoalgebra H} {M N P Q : Comodule H}
    (p : b.Product M N) (i : M ≅ P) (j : N ≅ Q)

abbrev underlying (i : M ≅ P) := (tensorComonad H).forget.mapIso i

theorem outer_nat (f : M ⟶ P) (g : N ⟶ Q) :
    outer M N.A ≫ H ◁ (f.f ⊗ₘ g.f) = (f.f ⊗ₘ g.f) ≫ outer P Q.A := by
  rw [outer,outer,assoc,← id_tensorHom H,← associator_naturality,id_tensorHom,
    ← assoc,whiskerRight_comp_tensorHom,Cotensor.co_nat,← assoc (f.f ⊗ₘ g.f),
    tensorHom_comp_whiskerRight]

def Product.move (p : b.Product M N) (i : M ≅ P) (j : N ≅ Q) : b.Product P Q where
  obj := p.obj
  incl := p.incl ≫ (i.hom.f ⊗ₘ j.hom.f)
  condition := by
    rw [assoc,assoc,Cotensor.first_nat_of,Cotensor.second_nat,← assoc,p.condition,assoc]
  limit := by
    refine Fork.isLimitEquivOfIsos _ _ (underlying i ⊗ᵢ underlying j)
      (underlying i ⊗ᵢ whiskerLeftIso H (underlying j)) (Iso.refl p.obj.A)
      (Cotensor.first_nat_of b i.hom j.hom) (Cotensor.second_nat i.hom j.hom) ?_ p.limit
    exact id_comp _
  coaction := by
    change co p.obj ≫ H ◁ (p.incl ≫ _) = (p.incl ≫ _) ≫ outer P Q.A
    rw [whiskerLeft_comp,assoc,← outer_nat,← assoc,← assoc]
    exact congrArg (· ≫ H ◁ (i.hom.f ⊗ₘ j.hom.f)) p.coaction

theorem move_preserves
    (h : PreservesLimit (parallelPair (b.first M N) (second M N)) (tensorLeft H))
    (i : M ≅ P) (j : N ≅ Q) :
    PreservesLimit (parallelPair (b.first P Q) (second P Q)) (tensorLeft H) :=
  preservesLimit_of_iso_diagram _ (parallelPairIso _ _ _ _ (underlying i ⊗ᵢ underlying j)
    (underlying i ⊗ᵢ whiskerLeftIso H (underlying j))
    (Cotensor.first_nat_of b i.hom j.hom).symm (Cotensor.second_nat i.hom j.hom).symm)

end LaxCentralCoalgebra
end CatLib.Bimonad
