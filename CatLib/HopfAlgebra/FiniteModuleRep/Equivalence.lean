module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import CatLib.HopfAlgebra.ModuleFiberExact
public import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Finite-dimensional representations and finitely generated modules

For a finite-dimensional algebra, finite generation over the algebra is
equivalent to finite dimension over the ground field. The equivalence here
keeps the vectors unchanged and identifies the two forgetful functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v

instance forget_obj_finite {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (X : FiniteModuleRep k A) : FiniteDimensional k ((forget k A).obj X) := X.finite

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- Give the vector space of a representation its left module structure. -/
def moduleOf (X : FiniteModuleRep k A) : FGModuleCat.{u} A := by
  letI := Module.compHom X.V X.ρ.toRingHom
  letI : IsScalarTower k A X.V := IsScalarTower.of_algebraMap_smul fun a x => by
    change X.ρ (algebraMap k A a) x = a • x
    rw [X.ρ.commutes]
    rfl
  letI := Module.Finite.of_restrictScalars_finite k A X.V
  exact FGModuleCat.of A X.V

/-- Regard finite-dimensional representations as finitely generated left modules. -/
def toFG : FiniteModuleRep k A ⥤ FGModuleCat.{u} A where
  obj := moduleOf k A
  map {X Y} f := FGModuleCat.ofHom (V := moduleOf k A X) (W := moduleOf k A Y)
    { toFun := fun x => f.hom.hom x
      map_add' := map_add f.hom.hom
      map_smul' := f.comm }
  map_id _ := rfl
  map_comp _ _ := rfl

instance toFG_additive : (toFG k A).Additive where
  map_add := rfl

instance toFG_linear : (toFG k A).Linear k where
  map_smul {X Y} f r := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change r • f.hom.hom x = Y.ρ (algebraMap k A r) (f.hom.hom x)
    rw [Y.ρ.commutes]
    rfl

/-- The k-linear identification of the restricted module with its original vector space. -/
def underlyingEquiv (X : FiniteModuleRep k A) :
    (moduleFiber k A).obj (moduleOf k A X) ≃ₗ[k] X.V where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change X.ρ (algebraMap k A r) x = r • (show X.V from x)
    rw [X.ρ.commutes]
    rfl

/-- The change of presentation preserves the underlying vector spaces. -/
def toFGForgetIso : toFG k A ⋙ moduleFiber k A ≅ forget k A :=
  NatIso.ofComponents (fun X => (underlyingEquiv k A X).toModuleIso) (fun _ => rfl)

variable [FiniteDimensional k A]

/-- Restrict scalars and retain the action of the algebra on the resulting vector space. -/
def ofFG : FGModuleCat.{u} A ⥤ FiniteModuleRep k A where
  obj M := { V := (moduleFiber k A).obj M
             ρ := RestrictScalars.lsmul k A M }
  map f := ⟨(moduleFiber k A).map f, fun a x => f.hom.hom.map_smul a x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance ofFG_additive : (ofFG k A).Additive where
  map_add := rfl

instance ofFG_linear : (ofFG k A).Linear k where
  map_smul _ _ := rfl

/-- Equivalence with Mathlib's category of finitely generated left modules. -/
def fgEquivalence : FiniteModuleRep k A ≌ FGModuleCat.{u} A where
  functor := toFG k A
  inverse := ofFG k A
  unitIso := NatIso.ofComponents
    (fun X => isoMk (underlyingEquiv k A X).toModuleIso.symm (fun _ _ => rfl))
    (fun _ => rfl)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := rfl

instance fgEquivalence_linear : (fgEquivalence k A).functor.Linear k :=
  toFG_linear k A

/-- Finite-dimensional representations of a finite-dimensional algebra form
an abelian category, over an arbitrary field. -/
instance abelian : Abelian (FiniteModuleRep k A) := by
  let := IsNoetherianRing.of_finite k A
  letI : HasFiniteProducts (FiniteModuleRep k A) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (fgEquivalence k A).functor⟩
  exact abelianOfEquivalence (fgEquivalence k A).functor

/-- The finiteness conditions of EGNO Definition 1.8.5. -/
instance finiteAbelian : FiniteAbelianCategory k (FiniteModuleRep k A) := by
  let := IsNoetherianRing.of_finite k A
  let := finiteAbelian_fgModuleCat k A
  exact FiniteAbelianCategory.ofLinearEquivalence k (fgEquivalence k A)

instance forget_preservesFiniteLimits : PreservesFiniteLimits (forget k A) := by
  let := IsNoetherianRing.of_finite k A
  let : (toFG k A).IsEquivalence := (fgEquivalence k A).isEquivalence_functor
  exact preservesFiniteLimits_of_natIso (toFGForgetIso k A)

instance forget_preservesFiniteColimits : PreservesFiniteColimits (forget k A) := by
  let := IsNoetherianRing.of_finite k A
  let : (toFG k A).IsEquivalence := (fgEquivalence k A).isEquivalence_functor
  exact preservesFiniteColimits_of_natIso (toFGForgetIso k A)

end CatLib.FiniteModuleRep
