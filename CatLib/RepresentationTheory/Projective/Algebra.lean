/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:30:04 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import CatLib.GroupTheory.TwistedActionAlgebraHom
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory

/-! # Projective representations and the twisted group algebra (EGNO 7.4.9)

The twisted algebra of the one-point action groupoid is the twisted
group algebra. Its basis multiplication is exactly the projective
representation law. Restricting to that basis and extending linearly
give mutually inverse descriptions of objects and intertwiners.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G] {L : Subgroup G}
    {ψ : L → L → kˣ} (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

include hψ h1 in
/-- With a trivial associator the cocycle law and normalization at `(1,1)`
imply both unit laws. -/
theorem onePointCocycle :
    IsActionGroupoidCocycle (1 : L →* Equiv.Perm Unit) (fun _ => ψ) where
  left_unit _ g := by simpa [h1] using hψ.left_unit g
  right_unit _ g := by simpa [h1] using hψ.right_unit g
  assoc _ g h l := by simpa using hψ g h l

/-- The twisted group algebra `kψ[L]`, as a concrete algebra of operators. -/
abbrev TwistedGroupAlgebra :=
  TwistedActionAlgebra.algebra _ _ (onePointCocycle hψ h1)

local notation "T" => TwistedGroupAlgebra hψ h1
local notation "b" => TwistedActionAlgebra.basis _ _ (onePointCocycle hψ h1)

/-- The basis element corresponding to a group element. -/
def basis : Module.Basis L k T :=
  (b).reindex (show Unit × L ≃ L from
    ⟨Prod.snd, fun g => ((), g), fun _ => rfl, fun _ => rfl⟩)

theorem basis_apply (g : L) : basis hψ h1 g = (b) ((), g) := by
  rw [basis, Module.Basis.reindex_apply]; rfl

@[simp] theorem basis_one : basis hψ h1 1 = 1 := by
  rw [basis_apply]
  simpa using TwistedActionAlgebra.sum_basis_one _ _ (onePointCocycle hψ h1)

theorem basis_mul (g h : L) :
    basis hψ h1 g * basis hψ h1 h = (ψ g h : k) • basis hψ h1 (g * h) := by
  simp only [basis_apply, TwistedActionAlgebra.basis_mul, Subsingleton.elim
    ((1 : L →* Equiv.Perm Unit) g⁻¹ ()) (), ite_true]

/-- Extend the projective lifts uniquely across the twisted multiplication. -/
def algebraAction (X : ProjectiveRep ψ) : T →ₐ[k] Module.End k X.V :=
  TwistedActionAlgebra.lift (onePointCocycle hψ h1) (fun i => X.ρ i.2)
    (by simp) (by
      rintro ⟨⟨⟩, g⟩ ⟨⟨⟩, h⟩
      simpa using X.ρ_mul g h)

@[simp] theorem algebraAction_basis (X : ProjectiveRep ψ) (g : L) :
    algebraAction hψ h1 X (basis hψ h1 g) = X.ρ g := by
  rw [basis_apply, algebraAction, TwistedActionAlgebra.lift_basis]

/-- Every intertwiner commutes with the full twisted group algebra. -/
theorem algebraAction_comm {X Y : ProjectiveRep ψ} (f : X ⟶ Y) (a : T) (x : X.V) :
    f.hom.hom (algebraAction hψ h1 X a x) =
      algebraAction hψ h1 Y a (f.hom.hom x) := by
  rw [← (basis hψ h1).linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    algebraAction_basis, f.comm]

/-- The equivalence functor sends each lift to the action of its basis element. -/
def toAlgebra : ProjectiveRep ψ ⥤ FiniteModuleRep k T where
  obj X := { V := X.V, ρ := algebraAction hψ h1 X }
  map f := ⟨f.hom, algebraAction_comm hψ h1 f⟩

instance toAlgebra_linear : (toAlgebra hψ h1).Linear k where map_smul _ _ := rfl
instance toAlgebra_additive : (toAlgebra hψ h1).Additive where map_add := rfl

/-- The inverse functor evaluates the algebra action on the group basis. -/
def ofAlgebra : FiniteModuleRep k T ⥤ ProjectiveRep ψ where
  obj X := {
    V := X.V
    ρ := fun g => X.ρ (basis hψ h1 g)
    ρ_one := by rw [basis_one, map_one]
    ρ_mul g h := by rw [← map_mul, basis_mul, map_smul] }
  map f := ⟨f.hom, fun g => f.comm (basis hψ h1 g)⟩

/-- Extending a restricted action returns the entire representation. -/
theorem algebraAction_ofAlgebra (X : FiniteModuleRep k T) :
    algebraAction hψ h1 ((ofAlgebra hψ h1).obj X) = X.ρ := by
  apply AlgHom.toLinearMap_injective
  apply (basis hψ h1).ext
  intro g
  exact algebraAction_basis hψ h1 _ g

/-- EGNO Example 7.4.9. The equivalence with modules over the twisted group
algebra is the identity on the underlying vector spaces and linear maps. -/
def algebraEquivalence : ProjectiveRep ψ ≌ FiniteModuleRep k T where
  functor := toAlgebra hψ h1
  inverse := ofAlgebra hψ h1
  unitIso := NatIso.ofComponents (fun X => isoMk (Iso.refl X.V) (fun g x => by
    change X.ρ g x = algebraAction hψ h1 X (basis hψ h1 g) x
    rw [algebraAction_basis])) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun X => FiniteModuleRep.isoMk (Iso.refl X.V) (fun a x => by
    change algebraAction hψ h1 ((ofAlgebra hψ h1).obj X) a x = X.ρ a x
    rw [algebraAction_ofAlgebra]; rfl)) (fun _ => rfl)
  functor_unitIso_comp _ := rfl

/-- The abelian structure uses the existing vector-space operations on Hom. -/
@[instance_reducible] def abelian : Abelian (ProjectiveRep ψ) := by
  let e := algebraEquivalence hψ h1
  let : HasFiniteProducts (ProjectiveRep ψ) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

/-- There are finitely many simples and enough projectives in every characteristic. -/
theorem finiteAbelian [Finite L] :
    letI := abelian hψ h1
    FiniteAbelianCategory k (ProjectiveRep ψ) := by
  let := abelian hψ h1
  let : FiniteDimensional k T := Module.Finite.of_basis (basis hψ h1)
  let := FiniteModuleRep.finiteAbelianOfLarge k T
  let : (algebraEquivalence hψ h1).functor.Linear k := toAlgebra_linear hψ h1
  exact FiniteAbelianCategory.ofLinearEquivalence k (algebraEquivalence hψ h1)

include hψ h1 in
/-- Forgetting the projective action is exact. -/
theorem forget_exact :
    PreservesFiniteLimits (forget ψ) ∧ PreservesFiniteColimits (forget ψ) := by
  let F := (algebraEquivalence hψ h1).functor ⋙ FiniteModuleRep.forget k T
  exact ⟨inferInstanceAs (PreservesFiniteLimits F), inferInstanceAs (PreservesFiniteColimits F)⟩

end CatLib.ProjectiveRep
