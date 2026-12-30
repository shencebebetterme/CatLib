/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:52:40 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralSquareTransport
public import CatLib.TensorCategory.Deequivariantization.RecoveryComparison
public import CatLib.TensorCategory.Equivariantization.RepSquare

/-!
# Tensor equivalence over the representation category

Equivariant tensor equivalence is detected by tensor equivalences of
equivariantizations which identify the two canonical functors into their
centers. The comparison is monoidal and includes the half-braidings.
No division by the order of the group is required.
-/

@[expose] public section
namespace CatLib.EquivariantObject
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
    [Abelian D] [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [MonoidalLinear k D]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]

local notation "E" => EquivariantObject G C
local notation "E'" => EquivariantObject G D
local notation "J" => RegularRep.functor k G C
local notation "K" => RegularRep.functor k G D

theorem equivariantly_equivalent_iff_central :
    IsEquivariantlyEquivalent k G C D ↔
      ∃ (F : E ⥤ E') (_ : F.Monoidal) (_ : F.IsEquivalence), F.Linear k ∧
        MonoidallyIsomorphic (K) ((J) ⋙ FusionCenter.mapEquivalence F) := by
  constructor
  · rintro ⟨H,m,a,l,p⟩
    let F := mapFunctor H.toModuleFunctor
    let : F.Monoidal := mapFunctorMonoidal H.toModuleFunctor p
    let : F.IsEquivalence := inferInstanceAs (mapEquivalence H).functor.IsEquivalence
    let s : CentralSquare (J) (K) F := RegularRep.centralSquare H.toModuleFunctor k p
    let t : F.Linear k := (inferInstance : (mapFunctor H.toModuleFunctor).Linear k)
    exact ⟨F,inferInstance,inferInstance,t,s.transport,inferInstance⟩
  · rintro ⟨F,m,q,l,e,me⟩
    let : F.Additive := Functor.additive_of_preserves_binary_products F
    exact (RegularRep.frame k G C).equivariantly_equivalent (RegularRep.frame k G D)
      (CentralSquare.ofEquivalence e)

end CatLib.EquivariantObject
