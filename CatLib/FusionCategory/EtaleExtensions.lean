/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:53:07 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.EtaleTower
public import CatLib.FusionCategory.Dimension.LocalModules
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! # The correspondence for connected étale extensions

For a connected étale base algebra `A`, connected étale algebras in
`C_A⁰` correspond to connected étale algebras under `A` in `C`,
including their algebra homomorphisms over `A` (DMNO, §3.6).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- The full subcategory of commutative algebras satisfying separability
and the connectedness condition `dimₖ Hom(𝟙,B) = 1`. -/
def connectedEtale (k : Type*) [Field k] (C : Type*) [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] :
    ObjectProperty (CommMon C) := fun B => IsConnectedEtaleAlgebraObject k B.X

instance (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] :
    (connectedEtale k C).IsClosedUnderIsomorphisms where
  of_iso {B D} e h := by
    let g : B.X ≅ D.X := (CommMon.forget C).mapIso e
    let : IsMonHom g.hom := e.hom.hom.isMonHom_hom
    exact ⟨⟨D.comm, h.1.2.of_iso g⟩, (Linear.homCongr k (Iso.refl (𝟙_ C)) g).finrank_eq.symm.trans h.2⟩

namespace LocalModules
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]

/-- Separability and connectedness of `B` are detected on the corresponding
local algebra over a separable base `A`. -/
theorem liftUnder_connectedEtale_iff (h : IsSeparableAlgebraObject A) (D : Under (CommMon.mk A)) :
    connectedEtale k (LocalModules A) (liftUnder D) ↔ connectedEtale k C D.right := by
  let u : A ⟶ D.right.X := D.hom.hom.hom
  let : IsMonHom u := D.hom.hom.isMonHom_hom
  let : IsCommMonObj D.right.X := D.right.comm
  constructor
  · intro l
    exact ⟨⟨D.right.comm, (fromExtension_separable_iff u h).mp l.1.2⟩,
      (unitHomLinearEquiv k A (ofExtension u)).finrank_eq.symm.trans l.2⟩
  · exact fromExtension_connectedEtale k A u

/-- The underlying algebra of a local algebra is connected étale precisely
when the local algebra is, provided the base is separable. -/
theorem ambientAlgebra_connectedEtale_iff (base : IsSeparableAlgebraObject A)
    (B : CommMon (LocalModules A)) :
    connectedEtale k C ((ambientAlgebra A).obj B) ↔ connectedEtale k (LocalModules A) B := by
  let D := (toExtensions A).obj B
  let e : liftUnder D ≅ B := (toExtensionsFullyFaithful A).preimageIso (fromExtensionIso D)
  change connectedEtale k C D.right ↔ connectedEtale k (LocalModules A) B
  exact (liftUnder_connectedEtale_iff k A base D).symm.trans
    ⟨(connectedEtale k _).prop_of_iso e, (connectedEtale k _).prop_of_iso e.symm⟩

/-- For separable commutative `A`, the equivalence
`CAlg(C_A⁰) ≌ A/CAlg(C)` restricts to the connected étale algebras. -/
def etaleExtensionEquivalence (base : IsSeparableAlgebraObject A) :
    (connectedEtale k (LocalModules A)).FullSubcategory ≌
      ((connectedEtale k C).inverseImage (Under.forget (CommMon.mk A))).FullSubcategory :=
  (extensionEquivalence A).congrFullSubcategory (funext fun B =>
    propext (ambientAlgebra_connectedEtale_iff k A base B))

end LocalModules
end CatLib
